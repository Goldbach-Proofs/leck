//! Exercise the trusted worker protocol one record at a time. Keep the tag
//! numbers here independent of the decoder so renumbering breaks the tests.
use super::*;
use crate::ErrorKind::{Internal, Invalid, Unsupported};

#[derive(Clone, Default)]
struct Stream(Vec<u8>);

impl Stream {
    fn record(&mut self, tag: u8, fields: &[u32]) -> &mut Self {
        self.0.push(tag);
        for n in fields {
            self.0.extend(n.to_le_bytes());
        }
        self
    }

    fn blob(&mut self, tag: u8, fields: &[u32], data: &[u8]) -> &mut Self {
        self.record(tag, fields);
        self.0.extend((data.len() as u32).to_le_bytes());
        self.0.extend(data);
        self
    }

    fn symbols(names: &[&str]) -> Self {
        let mut s = Self::default();
        for name in names {
            s.blob(1, &[0], name.as_bytes());
        }
        s
    }

    fn finish(&self) -> Vec<u8> {
        let mut bytes = self.0.clone();
        bytes.push(0);
        bytes
    }

    fn replay(&self, count: usize) {
        let data = self.finish();
        for jobs in [1, 4] {
            let spans = replay_worker(&data[..], count, jobs).unwrap();
            assert_eq!(spans.iter().map(|s| s.count).sum::<usize>(), count);
            assert!(spans.iter().all(|s| s.start_ns <= s.stop_ns));
        }
    }

    fn fails(&self, count: usize, kind: crate::ErrorKind, reason: &str) {
        let bytes = self.finish();
        for jobs in [1, 4] {
            let err = replay_worker(&bytes[..], count, jobs).unwrap_err();
            assert_eq!(err.kind(), kind, "{err}");
            assert!(err.to_string().contains(reason), "{err}");
        }
    }
}

// proof : P := h, where P : Prop and h : P.
// The proof is emitted first, as happens for forward references in a module.
fn proof() -> Stream {
    let mut s = Stream::symbols(&["P", "h", "proof"]);
    s.record(21, &[0]) // 0 Prop
        .record(22, &[1, 0]) // 1 P
        .record(22, &[2, 0]) // 2 h
        .record(34, &[3, 0, 1, 2])
        .record(32, &[2, 0, 1])
        .record(32, &[1, 0, 0]);
    s
}

#[test]
fn count_only_locals_even_when_the_stream_is_reversed() {
    for count in 0..=3 {
        proof().replay(count);
    }
    Stream::default().replay(0);
}

#[test]
fn empty_or_short_stream_cannot_discharge_a_promise() {
    Stream::default().fails(1, Internal, "boundary");
    proof().fails(4, Internal, "boundary");
}

#[test]
fn all_truncations_are_incomplete() {
    let bytes = proof().finish();
    for at in 0..bytes.len() {
        let err = replay_worker(&bytes[..at], 3, 1).unwrap_err();
        assert_eq!(err.kind(), Internal, "prefix {at} bytes: {err}");
    }
}

#[test]
fn rejects_trailing_data_and_unknown_tags() {
    Stream(vec![0, 21]).fails(0, Internal, "boundary");
    for tag in [7, 15, 27, 31, 40, 255] {
        Stream(vec![tag]).fails(0, Internal, "unknown worker tag");
    }
}

#[test]
fn import_must_not_use_the_conclusion() {
    let mut s = Stream::symbols(&["P", "h"]);
    s.record(21, &[0])
        .record(22, &[1, 0])
        .record(32, &[1, 0, 0])
        .record(32, &[2, 0, 1]);
    s.replay(2);
    s.fails(1, Invalid, "import depends on a target");
}

#[test]
fn a_cycle_cannot_be_resolved_by_worker_order() {
    let mut s = Stream::symbols(&["p", "q"]);
    s.record(22, &[1, 0])
        .record(22, &[2, 0])
        .record(32, &[1, 0, 1])
        .record(32, &[2, 0, 0]);
    s.fails(2, Invalid, "cyclic local");
}

#[test]
fn self_references_in_opaque_bodies_are_checked() {
    let mut s = Stream::symbols(&["self"]);
    s.record(21, &[0])
        .record(22, &[1, 0])
        .record(35, &[1, 0, 0, 1]);
    s.fails(1, Invalid, "unavailable constant");
}

#[test]
fn missing_references_include_projection_owners_and_let_types() {
    for tag in [19, 25] {
        let mut s = Stream::symbols(&["use", "Missing"]);
        s.record(21, &[0]).record(22, &[2, 0]);
        match tag {
            19 => s.record(19, &[1, 0, 0]),
            _ => s.record(25, &[2, 0, 0]),
        };
        s.record(32, &[1, 0, 2]);
        s.fails(1, Invalid, "missing declaration Missing");
    }
}

#[test]
fn textual_aliases_do_not_create_a_second_constant() {
    let mut s = Stream::symbols(&["x", "x"]);
    s.record(21, &[0])
        .record(32, &[1, 0, 0])
        .record(32, &[2, 0, 0]);
    s.fails(2, Invalid, "duplicate declaration");
}

#[test]
fn numeric_name_components_and_universe_nodes_round_trip() {
    let mut s = Stream::symbols(&["C", "u"]);
    // 3 = C.4294967297, decl : Sort (imax (max u 1) u).
    s.record(2, &[1, 1, 1])
        .record(3, &[2])
        .record(4, &[0])
        .record(5, &[1, 2])
        .record(6, &[3, 1])
        .record(21, &[4])
        .record(32, &[3, 1, 2, 0]);
    s.replay(1);
}

#[test]
fn typecheck_lambdas_lets_and_applications() {
    // id : Prop → Prop := fun p => p
    // def r : Prop := let x : Prop := P; id x
    let mut s = Stream::symbols(&["id", "P", "r"]);
    s.record(21, &[0])
        .record(20, &[0])
        .record(17, &[0, 0])
        .record(18, &[0, 1])
        .record(22, &[1, 0])
        .record(22, &[2, 0])
        .record(16, &[4, 1])
        .record(19, &[0, 5, 6])
        .record(33, &[3, 0, 0, 7, 2])
        .record(33, &[1, 0, 2, 3, 1])
        .record(32, &[2, 0, 0]);
    s.replay(3);
    s.replay(2);
}

#[test]
fn literal_data_preserves_byte_order_and_utf8() {
    let mut s = Stream::default();
    s.record(26, &[23])
        .blob(23, &[], &[14, 0, 0, 0, 0, 1])
        .blob(23, &[], &[17, 0])
        .blob(24, &[], "π🌱".as_bytes());
    let (p, _) = decode(&s.finish()[..], 0, false).unwrap();
    assert_eq!(p.expr(0).b(), 23);
    assert_eq!(p.big[0].ready().unwrap().to_u64(), Some((1 << 40) + 14));
    assert_eq!(p.expr(2).b(), 17);
    assert_eq!(p.strings[0].as_ref(), "π🌱");
}

// Four local proofs of P n use a trusted h : P m. n is inline, m is
// referenced by ticket. Changing even its lowest byte must reject all proofs.
fn large_naturals() -> Vec<u8> {
    let mut s = Stream::symbols(&["Nat"]);
    s.blob(1, &[1], b"zero").blob(1, &[1], b"succ");
    for name in ["P", "h", "a", "b", "c", "d"] {
        s.blob(1, &[0], name.as_bytes());
    }
    let mut n = vec![0; 32768];
    n[32767] = 1;
    s.record(22, &[4, 0]) // 0 P
        .record(22, &[5, 0]) // 1 h
        .blob(23, &[], &n) // 2 n
        .record(16, &[0, 2]); // 3 P n
    for i in 6..=9 {
        s.record(34, &[i, 0, 3, 1]);
    }
    s.record(4, &[0])
        .record(21, &[1]) // 4 Type
        .record(21, &[0]) // 5 Prop
        .record(22, &[1, 0]) // 6 Nat
        .record(17, &[6, 6]) // 7 Nat → Nat
        .record(17, &[6, 5]) // 8 Nat → Prop
        .record(36, &[1, 0, 4, 1, 1, 0, 0, 2, 2, 3, 0]);
    s.0.extend([1, 0]);
    s.record(37, &[2, 0, 6, 1, 0, 0, 0])
        .record(37, &[3, 0, 7, 1, 1, 0, 1])
        .record(32, &[4, 0, 8])
        .record(27, &[32768]) // 9 not needed
        .record(27, &[32768]) // 10 m
        .record(16, &[0, 10]) // 11 P m
        .record(32, &[5, 0, 11]);
    s.finish()
}

#[test]
fn imported_numbers_are_shared_on_demand_and_never_substitute_for_locals() {
    let data = large_naturals();
    assert_eq!(replay_worker(&data[..], 4, 1).unwrap_err().kind(), Internal);
    for jobs in [1, 4] {
        for change in [false, true] {
            let mut requests = Vec::new();
            let outcome = replay_worker_with_literals(&data[..], 4, jobs, |input, id, dest| {
                assert!(input.is_empty());
                assert_eq!(dest.len(), 32768);
                requests.push(id);
                dest[0] = u8::from(change);
                dest[32767] = 1;
                Ok(())
            });
            assert_eq!(requests, [1]);
            if change {
                assert_eq!(outcome.unwrap_err().kind(), Invalid);
            } else {
                assert_eq!(outcome.unwrap().iter().map(|s| s.count).sum::<usize>(), 4);
            }
        }
    }
}

#[test]
fn broken_imported_numbers_are_infrastructure_failures() {
    for inline in [false, true] {
        for size in [0, 8, 32767, 32769, (128 << 20) + 8, u32::MAX] {
            let mut s = Stream::default();
            s.record(27, &[size]);
            let bytes = s.finish();
            let r = replay_worker_with_literals(&bytes[..], usize::from(inline), 2, |_, _, _| {
                panic!("invalid request")
            });
            assert_eq!(r.unwrap_err().kind(), Internal);
        }
    }
    let mut s = Stream::default();
    s.record(27, &[32768]);
    let local = s.finish();
    let r = replay_worker_with_literals(&local[..], 1, 1, |_, _, _| {
        panic!("local numeral was deferred")
    });
    assert!(r.unwrap_err().to_string().contains("unknown worker tag"));
    for broken in [false, true] {
        let bytes = large_naturals();
        let r = replay_worker_with_literals(&bytes[..], 4, 4, |_, _, _| {
            if broken {
                return Err(std::io::ErrorKind::UnexpectedEof.into());
            }
            Ok(())
        });
        assert_eq!(r.unwrap_err().kind(), Internal);
    }
}

#[test]
fn literals_require_their_declared_type() {
    for tag in [23, 24, 26] {
        let mut s = Stream::symbols(&["missing"]);
        s.record(tag, &[0]).record(32, &[1, 0, 0]);
        s.fails(1, Invalid, "missing literal type");
    }
}

#[test]
fn malformed_lengths_are_refused_before_allocating() {
    let mut s = Stream::symbols(&["decl"]);
    s.record(32, &[1, 1 << 22]);
    s.fails(1, Unsupported, "field count");
    for tag in [23, 24] {
        let mut s = Stream::default();
        s.record(tag, &[(128 << 20) + 1]);
        s.fails(0, Unsupported, "literal too large");
    }
}

#[test]
fn invalid_unicode_is_a_protocol_failure() {
    let mut s = Stream::default();
    s.blob(24, &[], &[0xc0, 0x80]);
    s.fails(0, Internal, "invalid text");
}

#[test]
fn local_quotient_initialization_is_never_authorized() {
    let mut s = Stream::symbols(&["Quot"]);
    s.record(21, &[0]).record(39, &[1, 0, 0]);
    s.0.push(0);
    s.replay(0);
    s.fails(1, Invalid, "trusted foundation");
    *s.0.last_mut().unwrap() = 4;
    s.fails(0, Invalid, "invalid quotient member");
}

// inductive Token : Type where | one
// Every record is sent once. No recursor or constructor is trusted just
// because the reader happened to encounter it before the inductive.
fn token(order: [u8; 3], rule: u32, flags: [u8; 2]) -> Stream {
    let mut s = Stream::symbols(&["Token"]);
    s.blob(1, &[1], b"one")
        .blob(1, &[1], b"rec")
        .blob(1, &[0], b"u")
        .record(4, &[0])
        .record(3, &[4]) // 1, u
        .record(21, &[1])
        .record(22, &[1, 0])
        .record(21, &[2])
        .record(17, &[1, 2]) // motive : Token → Sort u
        .record(20, &[0])
        .record(22, &[2, 0])
        .record(16, &[4, 5]) // minor : motive one
        .record(20, &[2])
        .record(16, &[7, 4])
        .record(17, &[1, 8])
        .record(17, &[6, 9])
        .record(17, &[3, 10])
        .record(18, &[6, 4])
        .record(18, &[3, 12]); // fun motive minor => minor
    for tag in order {
        match tag {
            36 => {
                s.record(tag, &[1, 0, 0, 1, 1, 0, 0, 1, 2, 0]);
                s.0.extend(flags);
            }
            37 => {
                s.record(tag, &[2, 0, 1, 1, 0, 0, 0]);
            }
            38 => {
                s.record(tag, &[3, 1, 4, 11, 1, 1, 0, 0, 1, 1]);
                s.record(0, &[1, 2, 0, rule]);
            }
            _ => unreachable!(),
        }
    }
    s
}

#[test]
fn inductive_blocks_are_atomic_under_reordering() {
    for order in [[36, 37, 38], [37, 38, 36], [38, 37, 36]] {
        let s = token(order, 13, [0, 0]);
        s.replay(3);
        s.replay(0);
        for n in [1, 2] {
            s.fails(n, Invalid, "inconsistent inductive family");
        }
    }
}

#[test]
fn recursor_equations_are_checked_after_reordering() {
    // Replace the rule with the closed constructor Token.one.
    token([38, 36, 37], 5, [0, 0]).fails(3, Invalid, "invalid iota rule");
}

#[test]
fn inductive_flags_are_checked_as_booleans_and_against_the_block() {
    token([36, 37, 38], 13, [2, 0]).fails(3, Internal, "invalid boolean");
    for flags in [[1, 0], [0, 1]] {
        token([36, 37, 38], 13, flags).fails(3, Invalid, "incorrect induction flags");
    }
}

#[test]
fn worker_reordering_preserves_verdicts_across_threads() {
    // Chain: P : Prop, Q : Prop, h : P, f : P -> Q := fun _ => q (where q : Q),
    // thm : Q := f h. Emit declarations in multiple permutations and check both
    // valid and ill-typed batches across 1, 2, and 4 worker threads.
    let build = |order: &[usize], bad_body: bool| -> Stream {
        let mut s = Stream::symbols(&["P", "Q", "q", "h", "f", "thm"]);
        // exprs:
        // 0: Sort 0 (Prop)
        // 1: Const P
        // 2: Const Q
        // 3: Const q
        // 4: Const h
        // 5: Pi P Q
        // 6: Lam P q
        // 7: Const f
        // 8: App f h
        s.record(21, &[0])
            .record(22, &[1, 0])
            .record(22, &[2, 0])
            .record(22, &[3, 0])
            .record(22, &[4, 0])
            .record(17, &[1, 2])
            .record(18, &[1, 3])
            .record(22, &[5, 0])
            .record(16, &[7, 4]);
        for &idx in order {
            match idx {
                0 => s.record(32, &[1, 0, 0]),       // axiom P : Prop
                1 => s.record(32, &[2, 0, 0]),       // axiom Q : Prop
                2 => s.record(32, &[3, 0, 2]),       // axiom q : Q
                3 => s.record(32, &[4, 0, 1]),       // axiom h : P
                4 => s.record(33, &[5, 0, 5, 6, 1]), // def f : P -> Q := fun _ => q
                5 => s.record(34, &[6, 0, 2, if bad_body { 4 } else { 8 }]), // thm : Q := f h (or h)
                _ => unreachable!(),
            };
        }
        s
    };

    for order in [
        [0, 1, 2, 3, 4, 5],
        [5, 4, 3, 2, 1, 0],
        [4, 2, 5, 0, 3, 1],
        [3, 5, 1, 4, 0, 2],
    ] {
        let good = build(&order, false).finish();
        let bad = build(&order, true).finish();
        for jobs in [1, 2, 4] {
            let spans = replay_worker(&good[..], 6, jobs).unwrap();
            assert_eq!(spans.iter().map(|s| s.count).sum::<usize>(), 6);
            let err = replay_worker(&bad[..], 6, jobs).unwrap_err();
            assert_eq!(err.kind(), Invalid, "{err}");
            assert!(err.to_string().contains("thm: type mismatch"), "{err}");
        }
    }
}

#[test]
fn worker_rejects_forged_primitives_in_local_declarations() {
    for (ns, item) in [("Nat", "add"), ("Nat", "gcd"), ("Char", "ofNat")] {
        let mut s = Stream::default();
        s.blob(1, &[0], ns.as_bytes())
            .blob(1, &[1], item.as_bytes())
            .record(21, &[0])
            .record(32, &[2, 0, 0]);
        s.fails(1, Invalid, &format!("incompatible primitive {ns}.{item}"));
    }
}
