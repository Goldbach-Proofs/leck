use super::*;
const META: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
fn read(s: &str) -> R<Program> {
    let lines = format!("{META}\n{s}\n");
    Program::decode(lines.as_bytes(), lines.len() as u64)
}

#[test]
fn a_universe_can_be_open_and_still_exclude_prop() {
    let mut r = Reader::new();
    for (i, l) in [
        Level::Param(1),   // u
        Level::Succ(0),    // 1
        Level::Succ(1),    // u + 1
        Level::Max(1, 2),  // max u 1
        Level::Max(3, 1),  // max (u + 1) u
        Level::IMax(3, 1), // imax (u + 1) u can be zero
        Level::IMax(1, 4), // imax u (max u 1) cannot
        Level::Max(6, 1),  // both arguments can be zero
    ]
    .into_iter()
    .enumerate()
    {
        r.add_level(i as U + 1, l).unwrap();
    }
    for (u, data) in [false, false, true, true, true, true, false, true, false]
        .into_iter()
        .enumerate()
    {
        r.add_expr(u as E, Expr::new(SORT, 0, u as U)).unwrap();
        assert_eq!(r.p.returns_type(u as E), data);
        assert_eq!(r.p.uses[u] & OPEN_LEVELS != 0, u != 0 && u != 2);
    }
}

#[test]
fn shared_universe_levels_do_not_require_tree_traversal() {
    let mut r = Reader::new();
    r.add_level(1, Level::Param(1)).unwrap();
    for i in 2..=4096 {
        r.add_level(i, Level::Max(i - 1, i - 1)).unwrap();
    }
    r.add_expr(0, Expr::new(SORT, 0, 4096)).unwrap();
    assert!(!r.p.returns_type(0));
}
#[test]
fn invalid_or_ambiguous_records() {
    for line in [
        r#"{"ie":0,"sort":0,"sort":1}"#,
        r#"{"in":1,"str":{"pre":0,"str":"x","str":"z"}}"#,
        r#"{"ie":0,"bvar":0,"sort":0}"#,
        r#"{"ie":0,"sort":-1}"#,
        r#"{"app":{"arg":1,"fn":0},"ie":0}"#,
        r#"{"in":0,"str":{"pre":0,"str":"n"}}"#,
        r#"{"il":1,"succ":1}"#,
        r#"{"ie":0,"natVal":"-12"}"#,
        r#"{"ie":0,"sort":01}"#,
        r#"{"ie":0,"sort":4294967296}"#,
    ] {
        assert!(read(line).is_err(), "{line}")
    }
}
#[test]
fn application_references_must_exist_even_after_a_gap() {
    // Only the first application is eligible for the streaming fast path.
    let base = r#"{"ie":0,"sort":0}
{"app":{"arg":0,"fn":0},"ie":1}"#;
    let gap = format!("{base}\n{{\"ie\":3,\"sort\":0}}");
    for prefix in [base, &gap] {
        let next = if prefix == base { 2 } else { 4 };
        for (f, a) in [(0, 2), (2, 0), (next, 0), (0, next)] {
            let app = format!(r#"{{"app":{{"arg":{a},"fn":{f}}},"ie":{next}}}"#);
            assert!(read(&format!("{prefix}\n{app}")).is_err());
        }
    }
    let fill = format!(
        "{gap}\n{}\n{}",
        r#"{"ie":2,"sort":0}"#, r#"{"app":{"arg":2,"fn":3},"ie":4}"#
    );
    let p = read(&fill).unwrap();
    assert_eq!(p.expr(4), Expr::new(APP, 3, 2));
    assert!(read(&format!("{fill}\n{{\"ie\":2,\"sort\":0}}")).is_err());
}

#[test]
fn crlf_keeps_compact_records_on_the_fast_paths() {
    const APP_LINE: &str = r#"{"app":{"arg":0,"fn":0},"ie":1}"#;
    for ending in ["\n", "\r\n"] {
        let mut reader = Reader::new();
        reader.line(META.as_bytes()).unwrap();
        reader.line(br#"{"ie":0,"sort":0}"#).unwrap();
        let stream = format!("{APP_LINE}{ending}next");
        let consumed = reader.application(stream.as_bytes()).unwrap();
        assert_eq!(&stream[consumed..], "next");
        assert_eq!(reader.p.expr(1), Expr::new(APP, 0, 0));
    }

    // The line splitter consumes LF. Compare fallback counts for the same
    // names, expressions and declarations, including split applications.
    let fallbacks = |source: &str| {
        let mut reader = Reader::new();
        for line in source.split_terminator('\n') {
            reader.line(line.as_bytes()).unwrap();
        }
        reader.slow_lines
    };
    let lf = include_str!("fixtures/pair-eta.ndjson");
    assert_eq!(fallbacks(&lf.replace('\n', "\r\n")), fallbacks(lf));
}

#[test]
fn empty_crlf_lines_count_like_empty_lf_lines() {
    let lf = include_str!("fixtures/pair-eta.ndjson");
    let mixed = format!("\r\n{}\r\n", lf.replace('\n', "\n\r\n"));
    let (a, b) = mixed.as_bytes().split_at(1);
    let p = Program::decode(a.chain(b), 0).unwrap();
    assert_eq!(p.exprs, example(lf.as_bytes()).exprs);
    accepts(&p);

    // An empty record still advances the physical line in diagnostics.
    let invalid = format!("{META}\n\n{{\"ie\":0,\"sort\":7}}\n");
    let error = |s: &str| Program::decode(s.as_bytes(), 0).err().unwrap();
    assert_eq!(error(&invalid.replace('\n', "\r\n")), error(&invalid));
}

#[test]
fn crlf_across_reads_preserves_validation() {
    let lf = include_str!("fixtures/pair-eta.ndjson").trim_end();
    let app = r#"{"app":{"arg":9,"fn":8},"ie":10}"#;
    // Only this application uses CRLF. End the first read at CR and
    // leave the final theorem without a newline.
    let mixed = lf.replace(&format!("{app}\n"), &format!("{app}\r\n"));
    let (a, b) = mixed.as_bytes().split_at(mixed.find('\r').unwrap() + 1);
    let p = Program::decode(a.chain(b), mixed.len() as u64).unwrap();
    let reference = example(lf.as_bytes());
    assert_eq!(p.exprs, reference.exprs);
    assert_eq!(p.uses, reference.uses);
    accepts(&p);

    for bad in [
        format!("{app}\rx"),
        format!("{app}\r{app}"),
        app.replace("\"fn\":8", "\"fn\":10"),
        app.replace("\"ie\":10", "\"ie\":10,\"ie\":10"),
    ] {
        let input = lf.replace(app, &bad);
        let error = |s: &str| Program::decode(s.as_bytes(), 0).err().unwrap();
        let err = error(&input);
        assert_eq!(err.kind(), crate::ErrorKind::Invalid);
        assert_eq!(error(&input.replace('\n', "\r\n")), err);
    }
}

#[test]
fn decimal_fast_path() {
    let mut state = 1u32;
    for n in (0..10000)
        .chain([0, 1, 99, 10_000_000, 99_999_999, 100_000_000, MAX - 1])
        .chain((0..10000).map(|_| {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            state % MAX
        }))
    {
        let s = format!("{n},\"fn\":12345");
        let mut bytes = s.as_bytes();
        assert_eq!(dec(&mut bytes), Some(n));
        assert_eq!(bytes, b",\"fn\":12345")
    }
}
#[test]
fn no_primitive_by_spelling() {
    let p = read(
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":1,"str":"add"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}"#,
    )
    .unwrap();
    assert!(
        p.check(1)
            .unwrap_err()
            .to_string()
            .contains("incompatible primitive Nat.add")
    )
}
#[test]
fn no_out_of_scope_reference_even_in_a_later_worker() {
    let mut lines = String::new();
    for i in 1..=256 {
        lines.push_str(&format!("{{\"in\":{i},\"num\":{{\"i\":{i},\"pre\":0}}}}\n"))
    }
    lines.push_str("{\"ie\":0,\"sort\":0}\n{\"const\":{\"name\":256,\"us\":[]},\"ie\":1}\n");
    for i in 1..=256 {
        let ty = u32::from(i == 21);
        lines.push_str(&format!(
            "{{\"axiom\":{{\"name\":{i},\"type\":{ty},\"levelParams\":[],\"isUnsafe\":false}}}}\n"
        ))
    }
    let p = read(&lines).unwrap();
    for jobs in [1, 2, 4] {
        assert!(p.check(jobs).is_err())
    }
}

#[test]
fn all_claimed_chunks_finish_even_after_the_queue_is_empty() {
    use std::fmt::Write;
    use std::time::Instant;
    let n = 4121;
    let mut lines = String::from("{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"bvar\":0}\n");
    for i in 1..=n {
        writeln!(lines, r#"{{"in":{i},"num":{{"i":{i},"pre":0}}}}"#).unwrap();
        writeln!(
            lines,
            r#"{{"axiom":{{"name":{i},"type":0,"levelParams":[],"isUnsafe":false}}}}"#
        )
        .unwrap();
    }
    let mut p = read(&lines).unwrap();
    for (jobs, first) in [(1, 0), (4, 0), (8, 17)] {
        let spans = p.check_from(jobs, first, Instant::now()).unwrap();
        assert_eq!(spans.iter().map(|s| s.count).sum::<usize>(), n - first);
    }
    p.decls[n - 1].ty = 1;
    for jobs in [1, 4, 8] {
        assert_eq!(p.check(jobs).unwrap_err().kind(), crate::ErrorKind::Invalid);
    }
}

#[test]
fn open_congruence_does_not_evaluate_the_shared_operand() {
    const SOURCE: &str = include_str!("fixtures/open-arithmetic.ndjson");
    accepts(&example(SOURCE.as_bytes()));
    // A small common offset lets the mismatch finish by ordinary reduction.
    let wrong = SOURCE
        .replace(r#""natVal":"1000000000000""#, r#""natVal":"5""#)
        .replace(r#""natVal":"1""#, r#""natVal":"2""#);
    rejects(&example(wrong.as_bytes()), "s: type mismatch");
}

#[test]
fn large_elimination_does_not_license_prop_eta() {
    // Lean 4.36, leanexport Eta -- stuck reduced valid
    // inductive BoxP (a : Prop) : Prop where | mk (p : a)
    // axiom P : Prop
    // axiom h : BoxP P
    // axiom F : Prop → Prop
    // axiom x : F P
    // axiom stuck : F (BoxP.rec (motive := fun _ => Prop) (fun _ => P) h)
    // axiom p : P
    // theorem witness : BoxP P := ⟨p⟩
    // axiom reduced : F (BoxP.rec (motive := fun _ => Prop) (fun _ => P) witness)
    // theorem valid : F P := x
    let bytes = include_bytes!("fixtures/box-prop.ndjson");
    let mut p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
    p.check(1).unwrap();
    let valid = p.names.lookup("valid").unwrap();
    let valid = p.by_name[valid as usize] as usize;
    let witness = p.names.lookup("witness").unwrap();
    let witness = p.by_name[witness as usize] as usize;
    let Kind::Thm(body) = p.decls[witness].kind else {
        panic!("expected theorem")
    };
    let check_rejected = |p: &Program| {
        for jobs in [1, 4] {
            let err = p.check(jobs).unwrap_err();
            assert_eq!(err.kind(), crate::ErrorKind::Invalid);
            assert!(err.to_string().contains("valid: type mismatch"), "{err}");
        }
    };
    // Reuse proof x. Unfolding a theorem exposes the constructor. A free
    // premise or an opaque declaration with the same type must stay stuck.
    p.decls[valid].ty = p.get(p.names.lookup("reduced").unwrap()).unwrap().ty;
    p.check(1).unwrap();
    p.decls[witness].kind = Kind::Opaque(body);
    check_rejected(&p);
    p.decls[valid].ty = p.get(p.names.lookup("stuck").unwrap()).unwrap().ty;
    check_rejected(&p);
}

fn example(bytes: &[u8]) -> Program {
    Program::decode(bytes, bytes.len() as u64).unwrap()
}

fn rejects(p: &Program, reason: &str) {
    for jobs in [1, 4] {
        let err = p.check(jobs).unwrap_err();
        assert_eq!(err.kind(), crate::ErrorKind::Invalid);
        assert!(err.to_string().contains(reason), "{err}");
    }
}

#[test]
fn quotient_names_are_reserved_even_when_unused() {
    // A single axiom must not stand in for any of the four primitives.
    let declarations = r#"{"in":1,"str":{"pre":0,"str":"Quot"}}
{"in":2,"str":{"pre":1,"str":"mk"}}
{"in":3,"str":{"pre":1,"str":"lift"}}
{"in":4,"str":{"pre":1,"str":"ind"}}
{"in":5,"str":{"pre":1,"str":"other"}}
{"ie":0,"sort":0}"#;
    for id in 1..=5 {
        let p = read(&format!("{declarations}\n{{\"axiom\":{{\"name\":{id},\"type\":0,\"levelParams\":[],\"isUnsafe\":false}}}}")).unwrap();
        if id == 5 {
            p.check(1).unwrap();
        } else {
            rejects(&p, "wrong Quot");
        }
    }
}

#[test]
fn explicit_parameters_and_fresh_elimination_universe() {
    const BOX: &str = include_str!("fixtures/box-prop.ndjson");
    example(BOX.as_bytes()).check(1).unwrap();
    // Changing only the generated universe name keeps every occurrence
    // consistent, but the recursor is no longer Lean's generated declaration.
    let renamed = BOX.replace(r#""str":"u""#, r#""str":"v""#);
    rejects(&example(renamed.as_bytes()), "wrong recursor universe name");

    // Wrap BoxP.mk's complete type in (fun p : Prop => p). This converts
    // to the original type but hides the one required parameter binder.
    let wrapped = BOX
        .replacen(
            r#"{"inductive":"#,
            r#"{"ie":200,"lam":{"binderInfo":"default","body":2,"name":9,"type":0}}
{"app":{"arg":7,"fn":200},"ie":201}
{"inductive":"#,
            1,
        )
        .replacen(
            r#""numParams":1,"type":7"#,
            r#""numParams":1,"type":201"#,
            1,
        );
    rejects(&example(wrapped.as_bytes()), "explicit parameter binder");
}

#[test]
fn elimination_uses_the_normalized_sort() {
    // Ticket α stores data. A universe that computes to zero still
    // requires a Prop-only recursor, even with two nested imax nodes.
    let src = include_str!("fixtures/ticket.ndjson");
    let normalized = src.replace(
        r#"{"ie":1,"sort":0}"#,
        r#"{"il":2,"succ":1}
{"il":3,"imax":[2,0]}
{"il":4,"imax":[1,3]}
{"ie":1,"sort":4}"#,
    );
    for s in [src, &normalized] {
        example(s.as_bytes()).check(1).unwrap();
        // Keep the same recursor but change its motive from Prop to Sort u.
        let large = s
            .replace(
                r#"{"forallE":{"binderInfo":"default","body":1,"name":7,"type":9}"#,
                r#"{"in":9,"str":{"pre":0,"str":"u"}}
{"il":5,"param":9}
{"ie":28,"sort":5}
{"forallE":{"binderInfo":"default","body":28,"name":7,"type":9}"#,
            )
            .replace(
                r#""levelParams":[],"name":5"#,
                r#""levelParams":[9],"name":5"#,
            );
        rejects(
            &example(large.as_bytes()),
            "wrong recursor universe parameters",
        );
    }
}

#[test]
fn only_erase_transparent_annotations() {
    // Ticket.issue now has a field of type outParam α. The annotation
    // must preserve the type of α even when its name is familiar.
    let annotated = include_str!("fixtures/ticket.ndjson").replace(
        r#"{"forallE":{"binderInfo":"default","body":6,"name":4,"type":3}"#,
        r#"{"in":9,"str":{"pre":0,"str":"outParam"}}
{"forallE":{"binderInfo":"default","body":0,"name":2,"type":0},"ie":28}
{"ie":29,"lam":{"binderInfo":"default","body":3,"name":2,"type":0}}
{"def":{"all":[9],"hints":"abbrev","levelParams":[],"name":9,"safety":"safe","type":28,"value":29}}
{"const":{"name":9,"us":[]},"ie":30}
{"app":{"arg":3,"fn":30},"ie":31}
{"forallE":{"binderInfo":"default","body":6,"name":4,"type":31}"#,
    );
    example(annotated.as_bytes()).check(1).unwrap();
    // fun α : Type => Prop instead of fun α => α
    let altered = annotated.replace(r#""body":3,"name":2"#, r#""body":1,"name":2"#);
    rejects(&example(altered.as_bytes()), "invalid type annotation");
}

#[test]
fn structural_names_and_metadata_cannot_hide_duplicates() {
    let prefix = r#"{"in":1,"str":{"pre":0,"str":"Top"}}
{"in":2,"str":{"pre":0,"str":"Top"}}
{"in":3,"str":{"pre":1,"str":"P"}}
{"in":4,"str":{"pre":2,"str":"P"}}
{"in":5,"str":{"pre":1,"str":"t"}}
{"ie":0,"sort":0}
{"axiom":{"name":3,"type":0,"levelParams":[],"isUnsafe":false}}
{"const":{"name":4,"us":[]},"ie":1}
{"ie":2,"mdata":{"data":{},"expr":1}}"#;
    let end = r#"{"axiom":{"name":5,"type":2,"levelParams":[],"isUnsafe":false}}"#;
    let accepted = format!("{prefix}\n{end}");
    read(&accepted).unwrap().check(1).unwrap();
    // Both the compact and fallback decoders canonicalize name references.
    read(&accepted.replace(':', ": "))
        .unwrap()
        .check(1)
        .unwrap();
    for bad in [
        end.replace("\"name\":5", "\"name\":4"),
        end.replace("[]", "[1,2]"),
        r#"{"in":4,"str":{"pre":0,"str":"Y"}}"#.to_owned(),
        r#"{"ie":3,"mdata":{"expr":1}}"#.to_owned(),
        r#"{"ie":3,"mdata":{"data":{},"expr":3}}"#.to_owned(),
    ] {
        assert!(read(&format!("{prefix}\n{bad}")).is_err(), "{bad}");
    }
}

#[test]
fn nested_inductives_are_introduced_before_reduction() {
    // 2 = Layer, 3 = #0, 4 = Layer #0, 39 = fun X => Layer X,
    // 40 = Tree. The single shared node 41 occurs in both the constructor
    // and the accompanying eliminators. All variants reduce to Layer Tree.
    const SOURCE: &str = include_str!("fixtures/nested.ndjson");
    const SLOT: &str = r#"{"app":{"arg":40,"fn":2},"ie":41}"#;
    let with = |new: &str| {
        // Maintain a separate literal occurrence for the auxiliary family's
        // motive and major premise. Only the constructor field is rewritten.
        let data = SOURCE
            .replace(SLOT, &format!("{new}\n{}", SLOT.replace(":41", ":204")))
            .replace(r#""name":13,"type":41"#, r#""name":13,"type":204"#);
        example(data.as_bytes())
    };
    with(SLOT).check(1).unwrap();
    // (fun X => X) (Layer Tree)
    let beta = r#"{"app":{"arg":40,"fn":2},"ie":200}
{"ie":201,"lam":{"binderInfo":"default","body":3,"name":2,"type":0}}
{"app":{"arg":200,"fn":201},"ie":41}"#;
    with(beta).check(1).unwrap();
    for redex in [
        // wrap Tree
        r#"{"const":{"name":16,"us":[]},"ie":200}
{"app":{"arg":40,"fn":200},"ie":41}"#,
        // (fun X => Layer X) Tree
        r#"{"app":{"arg":40,"fn":39},"ie":41}"#,
        // let X := Tree; Layer X
        r#"{"ie":41,"letE":{"body":4,"name":2,"nondep":false,"type":0,"value":40}}"#,
        // (fun _ => wrap Tree) (Layer Tree). A discarded literal occurrence
        // must not be used to legitimize the result of unfolding wrap.
        r#"{"const":{"name":16,"us":[]},"ie":200}
{"app":{"arg":40,"fn":200},"ie":201}
{"app":{"arg":40,"fn":2},"ie":202}
{"ie":203,"lam":{"binderInfo":"default","body":201,"name":2,"type":0}}
{"app":{"arg":202,"fn":203},"ie":41}"#,
    ] {
        rejects(&with(redex), "nested family introduced by reduction");
    }
}
#[test]
fn reduce_eliminators_before_skipping_proof_arguments() {
    // Lean 4.36 rejects this theorem even though h and witness both prove
    // BoxP P. The RHS's recursor unfolds on witness. The LHS is stuck on h.
    // theorem bad : F (BoxP.rec (motive := fun _ => Prop) (fun _ => P) h) := reduced
    let source = include_str!("fixtures/box-prop.ndjson")
        .replace(
            r#""name":18,"us":[]},"ie":47"#,
            r#""name":27,"us":[]},"ie":47"#,
        )
        .replace(r#""type":46,"value":47"#, r#""type":39,"value":47"#);
    let mut p = example(source.as_bytes());
    rejects(&p, "valid: type mismatch");
    // With two opaque proofs the two eliminators both stay stuck.
    let n = p.names.lookup("witness").unwrap();
    p.decls[p.by_name[n as usize] as usize].kind = Kind::Axiom;
    p.check(1).unwrap();
}
#[test]
fn a_copied_constructor_can_use_a_dependent_family() {
    // After substituting PairF's parameter F, the index p is local but
    // the nested prefix Fiber Node is closed. This is legal in Lean 4.36.
    let p = example(include_bytes!("fixtures/nested-index.ndjson"));
    for j in [1, 4] {
        p.check(j).unwrap();
    }
}
#[test]
fn validate_binder_names_before_erasure() {
    // A binder name is erased after decoding, but still has to exist.
    for binder in [
        r#"{"forallE":{"binderInfo":"default","body":0,"name":2,"type":0},"ie":1}"#,
        r#"{"ie":1,"lam":{"binderInfo":"default","body":0,"name":2,"type":0}}"#,
        r#"{"ie":1,"letE":{"body":0,"name":2,"nondep":false,"type":0,"value":0}}"#,
    ] {
        let stream = format!("{{\"ie\":0,\"sort\":0}}\n{binder}");
        for s in [stream.clone(), stream.replace(':', ": ")] {
            assert!(read(&s).is_err());
        }
        read(&stream.replace("\"name\":2", "\"name\":0")).unwrap();
    }
}
#[test]
fn declaration_group_members_are_real_names() {
    const SOURCE: &str = r#"{"in":1,"str":{"pre":0,"str":"D"}}
{"in":2,"str":{"pre":0,"str":"E"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}"#;
    read(SOURCE).unwrap().check(1).unwrap();
    for group in ["[]", "[2]", "[1,1]", "[1,3]", "[3]"] {
        assert!(read(&SOURCE.replace("[1]", group)).is_err());
    }
}
#[test]
fn recover_costly_conversions_without_masking_a_difference() {
    for (bytes, original, other) in [
        (
            &include_bytes!("fixtures/successor-chain.ndjson")[..],
            "keep",
            "hi",
        ),
        (
            &include_bytes!("fixtures/pair-eta.ndjson")[..],
            "same",
            "swap",
        ),
    ] {
        let mut p = example(bytes);
        p.check(1).unwrap();
        let name = p.names.lookup(original).unwrap();
        let wrong = p.get(p.names.lookup(other).unwrap()).unwrap().ty;
        p.decls[p.by_name[name as usize] as usize].ty = wrong;
        rejects(&p, &format!("{original}: type mismatch"));
    }
}

fn accepts(p: &Program) {
    for jobs in [1, 4] {
        p.check(jobs).unwrap();
    }
}

#[test]
fn quotient_declarations_and_reductions() {
    const QUOT: &str = include_str!("fixtures/quotient.ndjson");
    let mut p = example(QUOT.as_bytes());
    accepts(&p);

    let lift_reduces = p.names.lookup("liftReduces").unwrap();
    let Kind::Thm(got) = p.decls[p.by_name[lift_reduces as usize] as usize].kind else {
        panic!("expected theorem")
    };
    let ind_target = p.by_name[p.names.lookup("indTarget").unwrap() as usize] as usize;
    let lift_stuck = p.by_name[p.names.lookup("liftStuck").unwrap() as usize] as usize;
    let ind_stuck = p.by_name[p.names.lookup("indStuck").unwrap() as usize] as usize;

    // Quot.ind reduces on Quot.mk, exposing BoxQ.mk so BoxQ.rec computes result.
    p.decls[ind_target].kind = Kind::Thm(got);
    accepts(&p);

    // Abstract quotient values stay stuck under both Quot.lift and Quot.ind.
    p.decls[lift_stuck].kind = Kind::Thm(got);
    rejects(&p, "liftStuck: type mismatch");
    p.decls[lift_stuck].kind = Kind::Axiom;

    p.decls[ind_stuck].kind = Kind::Thm(got);
    rejects(&p, "indStuck: type mismatch");
}

#[test]
fn quotient_validation_rejects_malformed_shapes() {
    // The mutations below remove whole declarations, including their newline.
    let quot = include_str!("fixtures/quotient.ndjson").replace("\r\n", "\n");
    // Prefix up to and including each of the four Quot declarations so parallel
    // workers check the mutated declaration itself instead of racing on a later one.
    let prefix = quot
        .split_once(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":28"#)
        .unwrap()
        .0;
    accepts(&example(prefix.as_bytes()));
    let up_to = |marker: &str| {
        let pos = prefix.find(marker).unwrap() + marker.len();
        let end = prefix[pos..]
            .find('\n')
            .map_or(prefix.len(), |i| pos + i + 1);
        &prefix[..end]
    };
    let quot_only = up_to(r#"{"quot":{"kind":"type","levelParams":[13],"name":17,"type":46}}"#);
    let upto_mk = up_to(r#"{"quot":{"kind":"ctor","levelParams":[13],"name":19,"type":52}}"#);
    let upto_lift = up_to(r#"{"quot":{"kind":"lift","levelParams":[13,21],"name":20,"type":72}}"#);

    // Wrong number of universe parameters for each of the four primitives.
    for (base, from, to) in [
        (
            quot_only,
            r#"{"quot":{"kind":"type","levelParams":[13],"name":17,"type":46}}"#,
            r#"{"quot":{"kind":"type","levelParams":[],"name":17,"type":2}}"#,
        ),
        (
            upto_mk,
            r#"{"quot":{"kind":"ctor","levelParams":[13],"name":19,"type":52}}"#,
            r#"{"quot":{"kind":"ctor","levelParams":[],"name":19,"type":2}}"#,
        ),
        (
            upto_lift,
            r#"{"quot":{"kind":"lift","levelParams":[13,21],"name":20,"type":72}}"#,
            r#"{"quot":{"kind":"lift","levelParams":[13],"name":20,"type":46}}"#,
        ),
        (
            prefix,
            r#"{"quot":{"kind":"ind","levelParams":[13],"name":25,"type":89}}"#,
            r#"{"quot":{"kind":"ind","levelParams":[13,21],"name":25,"type":89}}"#,
        ),
    ] {
        rejects(
            &example(base.replace(from, to).as_bytes()),
            "wrong number of quotient universes",
        );
    }

    // Wrong type for each of the four primitives (e.g. relation/return type mismatch).
    for (base, from, to, reason) in [
        (
            quot_only,
            r#""name":17,"type":46}"#,
            r#""name":17,"type":2}"#,
            "wrong type of Quot",
        ),
        (
            upto_mk,
            r#""name":19,"type":52}"#,
            r#""name":19,"type":46}"#,
            "wrong type of Quot.mk",
        ),
        (
            upto_lift,
            r#""name":20,"type":72}"#,
            r#""name":20,"type":46}"#,
            "wrong type of Quot.lift",
        ),
        (
            prefix,
            r#""name":25,"type":89}"#,
            r#""name":25,"type":52}"#,
            "wrong type of Quot.ind",
        ),
    ] {
        rejects(&example(base.replace(from, to).as_bytes()), reason);
    }

    // Wrong quotient kind / unexpected primitive name.
    let bad_kind = quot_only.replace(
        r#"{"quot":{"kind":"type","levelParams":[13],"name":17,"type":46}}"#,
        r#"{"quot":{"kind":"ctor","levelParams":[13],"name":17,"type":46}}"#,
    );
    rejects(&example(bad_kind.as_bytes()), "wrong Quot declaration");

    // Quot.mk declared before Quot (move the Quot type declaration after Quot.mk).
    let quot_type = r#"{"quot":{"kind":"type","levelParams":[13],"name":17,"type":46}}"#;
    let quot_ctor = r#"{"quot":{"kind":"ctor","levelParams":[13],"name":19,"type":52}}"#;
    let reordered_mk = upto_mk
        .replace(&format!("{quot_type}\n"), "")
        .replace(quot_ctor, &format!("{quot_ctor}\n{quot_type}"));
    assert_ne!(reordered_mk, upto_mk);
    rejects(
        &example(reordered_mk.as_bytes()),
        "unavailable constant Quot",
    );

    // Quot.ind without Quot.mk (drop Quot.mk declaration, keep Quot.lift).
    let no_mk = prefix.replace(
        concat!(
            r#"{"quot":{"kind":"ctor","levelParams":[13],"name":19,"type":52}}"#,
            "\n"
        ),
        "",
    );
    assert_ne!(no_mk, prefix);
    rejects(&example(no_mk.as_bytes()), "unavailable constant Quot.mk");

    // Missing Eq before Quot.lift.
    let eq_line = upto_lift
        .lines()
        .find(|l| l.starts_with(r#"{"inductive":"#))
        .unwrap();
    let eq_before_quot = format!("{eq_line}\n");
    let no_eq = upto_lift.replace(&eq_before_quot, "");
    assert_ne!(no_eq, upto_lift);
    rejects(&example(no_eq.as_bytes()), "unavailable constant Eq");

    // Non-inductive Eq axiom.
    let axiom_eq = upto_lift.replace(
        eq_line,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[9],"name":8,"type":9}}"#,
    );
    assert_ne!(axiom_eq, upto_lift);
    rejects(&example(axiom_eq.as_bytes()), "Eq is not inductive");

    // Wrong Eq shape: two constructors on Eq.
    let mut p = example(prefix.as_bytes());
    let eq_idx = p.by_name[p.names.lookup("Eq").unwrap() as usize] as usize;
    let quot_lift_idx = p.by_name[p.names.lookup("Quot.lift").unwrap() as usize] as usize;
    let lift_group = p.decls[quot_lift_idx].group as usize;
    let Kind::Ind(eq_ind) = p.decls[eq_idx].kind else {
        panic!("expected inductive Eq")
    };
    let ctor0 = p.inds[eq_ind as usize].ctors[0];
    p.inds[eq_ind as usize].ctors.push(ctor0);
    let err = p
        .check_from(1, lift_group, std::time::Instant::now())
        .unwrap_err();
    assert_eq!(err.kind(), crate::ErrorKind::Invalid);
    assert!(err.to_string().contains("wrong Eq shape"), "{err}");
    p.inds[eq_ind as usize].ctors.pop();

    // Wrong Eq type (returns Type instead of Prop, so Quot.lift's signature still
    // typechecks as a Sort before quotient_eq rejects Eq's type).
    let saved_e7 = p.exprs[7];
    p.exprs[7] = Expr::new(PI, saved_e7.a(), 0);
    let err = p
        .check_from(1, lift_group, std::time::Instant::now())
        .unwrap_err();
    assert_eq!(err.kind(), crate::ErrorKind::Invalid);
    assert!(err.to_string().contains("wrong Eq type"), "{err}");
    p.exprs[7] = saved_e7;

    // Wrong Eq.refl constructor type.
    let refl_idx = p.by_name[p.names.lookup("Eq.refl").unwrap() as usize] as usize;
    p.decls[refl_idx].ty = 2;
    let err = p
        .check_from(1, lift_group, std::time::Instant::now())
        .unwrap_err();
    assert_eq!(err.kind(), crate::ErrorKind::Invalid);
    assert!(err.to_string().contains("wrong Eq constructor"), "{err}");
}

#[test]
fn k_eliminator_checks_indices_before_forcing_proof() {
    const KELIM: &str = include_str!("fixtures/k-elim.ndjson");
    let mut p = example(KELIM.as_bytes());
    // `chain` nests 20 doublings of `Eq.trans` (2^20 steps if reduced).
    // K-elimination checks `a == a` first and succeeds immediately.
    accepts(&p);

    // Replacing `chain` by an opaque/abstract axiom `same : Eq a a` still reduces.
    let chain = p.names.lookup("chain").unwrap();
    let chain_idx = p.by_name[chain as usize] as usize;
    let saved_kind = p.decls[chain_idx].kind;
    p.decls[chain_idx].kind = Kind::Axiom;
    accepts(&p);
    p.decls[chain_idx].kind = saved_kind;

    // Different indices (`Eq a b`) must NOT skip checking and must be rejected.
    let k_same = p.names.lookup("kSame").unwrap();
    let Kind::Thm(tag_a) = p.decls[p.by_name[k_same as usize] as usize].kind else {
        panic!("expected theorem")
    };
    let k_diff_idx = p.by_name[p.names.lookup("kDiff").unwrap() as usize] as usize;
    p.decls[k_diff_idx].kind = Kind::Thm(tag_a);
    rejects(&p, "kDiff: type mismatch");
}

#[test]
fn projections_enforce_structure_and_prop_boundaries() {
    const PROJ: &str = include_str!("fixtures/projections.ndjson");
    accepts(&example(PROJ.as_bytes()));

    // Lean 4.36 infer_proj checks for parameters plus indices. In particular
    // (fun x : Idx Tag.tt => Expr.proj Idx 0 x) is a valid kernel term, even
    // though structure notation does not generate it.
    let idx_proj = PROJ.replace(
        r#"{"ie":156,"lam":{"binderInfo":"default","body":35,"name":43,"type":136}}"#,
        r#"{"ie":500,"proj":{"idx":0,"struct":2,"typeName":38}}
{"ie":156,"lam":{"binderInfo":"default","body":500,"name":43,"type":136}}"#,
    );
    assert_ne!(idx_proj, PROJ);
    accepts(&example(idx_proj.as_bytes()));
    let idx_oob = idx_proj.replace(
        r#""idx":0,"struct":2,"typeName":38"#,
        r#""idx":1,"struct":2,"typeName":38"#,
    );
    rejects(&example(idx_oob.as_bytes()), "field 1 does not exist");

    // 2. Wrong structure name in projection (lean-0001): project Pair with Tag's name.
    let wrong_name = PROJ.replace(
        r#"{"ie":52,"proj":{"idx":0,"struct":2,"typeName":1}}"#,
        r#"{"ie":52,"proj":{"idx":0,"struct":2,"typeName":11}}"#,
    );
    rejects(
        &example(wrong_name.as_bytes()),
        "projection type name mismatch",
    );

    // 3. Out-of-bounds field index on Pair (only 2 fields: 0 and 1).
    let oob = PROJ.replace(
        r#"{"ie":52,"proj":{"idx":0,"struct":2,"typeName":1}}"#,
        r#"{"ie":52,"proj":{"idx":2,"struct":2,"typeName":1}}"#,
    );
    rejects(&example(oob.as_bytes()), "field 2 does not exist");

    // 4. Multi-constructor inductive Tag cannot be projected.
    let multi_ctor = PROJ.replace(
        r#"{"ie":156,"lam":{"binderInfo":"default","body":35,"name":43,"type":136}}"#,
        r#"{"ie":500,"proj":{"idx":0,"struct":35,"typeName":11}}
{"ie":156,"lam":{"binderInfo":"default","body":500,"name":43,"type":136}}"#,
    );
    rejects(
        &example(multi_ctor.as_bytes()),
        "projection requires exactly one constructor",
    );

    // 5. Data projection from Prop (`Hide.0 : Tag` out of `Hide Tag Q : Prop`).
    let prop_data = PROJ.replace(
        r#"{"ie":90,"proj":{"idx":1,"struct":2,"typeName":19}}"#,
        r#"{"ie":90,"proj":{"idx":0,"struct":2,"typeName":19}}"#,
    );
    rejects(&example(prop_data.as_bytes()), "data projection from Prop");

    // 6. Dependent data projection from Prop (`ExistsP.1 : P h.0` out of `ExistsP`, lean-0016).
    let dep_prop = PROJ.replace(
        r#"{"ie":131,"lam":{"binderInfo":"default","body":2,"name":26,"type":105}}"#,
        r#"{"ie":500,"proj":{"idx":1,"struct":2,"typeName":27}}
{"ie":131,"lam":{"binderInfo":"default","body":500,"name":26,"type":105}}"#,
    );
    rejects(
        &example(dep_prop.as_bytes()),
        "dependent data projection from Prop",
    );

    // 7. Data projection from a Prop whose sort is `Sort (imax 1 0)` (lean-0006).
    let imax_prop = PROJ
        .replace(
            r#"{"ie":54,"sort":0}"#,
            r#"{"il":99,"imax":[1,0]}
{"ie":54,"sort":99}"#,
        )
        .replace(
            r#"{"ie":90,"proj":{"idx":1,"struct":2,"typeName":19}}"#,
            r#"{"ie":90,"proj":{"idx":0,"struct":2,"typeName":19}}"#,
        );
    rejects(&example(imax_prop.as_bytes()), "data projection from Prop");

    // 8. Projection of a non-inductive term (Sort).
    let non_ind = PROJ.replace(
        r#"{"ie":52,"proj":{"idx":0,"struct":2,"typeName":1}}"#,
        r#"{"ie":52,"proj":{"idx":0,"struct":0,"typeName":1}}"#,
    );
    rejects(
        &example(non_ind.as_bytes()),
        "projection of a non-inductive type",
    );
}

#[test]
fn mutual_inductives_and_positivity_boundaries() {
    const MUT: &str = include_str!("fixtures/mutual-ind.ndjson");
    accepts(&example(MUT.as_bytes()));
    // Keep only the mutual inductive block so worker threads check the block
    // itself rather than racing with downstream declarations using it.
    let ind_end = MUT.find("\n{\"in\":26,").unwrap();
    let ind_only = &MUT[..ind_end + 1];
    accepts(&example(ind_only.as_bytes()));

    // 1. Negative recursive occurrence: replace Odd.succ's field `Even α` (ie:4)
    // with `Even α → α`.
    let neg = ind_only.replace(
        r#"{"forallE":{"binderInfo":"default","body":12,"name":12,"type":4},"ie":13}"#,
        concat!(
            r#"{"forallE":{"binderInfo":"default","body":8,"name":12,"type":4},"ie":200}"#,
            "\n",
            r#"{"forallE":{"binderInfo":"default","body":12,"name":12,"type":200},"ie":13}"#
        ),
    );
    rejects(&example(neg.as_bytes()), "negative recursive occurrence");

    // 2. Mutual types in different universes: change Odd's type to Sort (succ (succ u)).
    let diff_univ = ind_only
        .replace(
            r#"{"all":[1,4],"ctors":[7],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":4,"numIndices":0,"numNested":0,"numParams":1,"type":1}"#,
            r#"{"all":[1,4],"ctors":[7],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":4,"numIndices":0,"numNested":0,"numParams":1,"type":201}"#,
        )
        .replace(
            r#"{"inductive":"#,
            concat!(
                r#"{"il":99,"succ":2}"#,
                "\n",
                r#"{"ie":200,"sort":99}"#,
                "\n",
                r#"{"forallE":{"binderInfo":"default","body":200,"name":3,"type":0},"ie":201}"#,
                "\n",
                r#"{"inductive":"#
            ),
        );
    rejects(
        &example(diff_univ.as_bytes()),
        "mutual types in different universes",
    );

    // 3. Inconsistent universe parameters between mutual types.
    let bad_uparams = ind_only.replace(
        r#""levelParams":[2],"name":4"#,
        r#""levelParams":[],"name":4"#,
    );
    rejects(
        &example(bad_uparams.as_bytes()),
        "inconsistent universe parameters",
    );

    // 4. Constructor field in too high a universe (Sort (u + 2) field in a Sort (u + 1) inductive).
    let high_field = ind_only.replace(
        r#"{"forallE":{"binderInfo":"default","body":12,"name":12,"type":4},"ie":13}"#,
        concat!(
            r#"{"il":99,"succ":2}"#,
            "\n",
            r#"{"ie":200,"sort":99}"#,
            "\n",
            r#"{"forallE":{"binderInfo":"default","body":12,"name":12,"type":200},"ie":13}"#
        ),
    );
    rejects(
        &example(high_field.as_bytes()),
        "constructor field in too high a universe",
    );

    // 5. Constructor field count mismatch.
    let bad_fields = ind_only.replace(
        r#""name":7,"numFields":1,"numParams":1"#,
        r#""name":7,"numFields":2,"numParams":1"#,
    );
    rejects(
        &example(bad_fields.as_bytes()),
        "constructor field count mismatch",
    );

    // 6. Constructor returns wrong family (Odd.succ returning Even α instead of Odd α).
    let wrong_fam = ind_only.replace(
        r#"{"forallE":{"binderInfo":"default","body":12,"name":12,"type":4},"ie":13}"#,
        r#"{"forallE":{"binderInfo":"default","body":9,"name":12,"type":4},"ie":13}"#,
    );
    rejects(
        &example(wrong_fam.as_bytes()),
        "constructor returns the wrong family",
    );

    // 7. Inconsistent recursor metadata (claim k=true on Type mutual inductive).
    let bad_k = ind_only.replace(
        r#""k":false,"levelParams":[14,2],"name":13"#,
        r#""k":true,"levelParams":[14,2],"name":13"#,
    );
    rejects(&example(bad_k.as_bytes()), "inconsistent recursor metadata");

    // 8. Invalid iota rule (swap rule rhs for Even.zero and Even.succ).
    let bad_rule = ind_only.replace(
        r#""ctor":5,"nfields":0,"rhs":81"#,
        r#""ctor":5,"nfields":0,"rhs":97"#,
    );
    rejects(&example(bad_rule.as_bytes()), "invalid iota rule");

    // 9. Invalid recursor type (give Odd.rec the type of Even.rec).
    let bad_rec_ty = ind_only.replace(r#""rhs":67}],"type":49}"#, r#""rhs":67}],"type":75}"#);
    rejects(&example(bad_rec_ty.as_bytes()), "invalid recursor type");

    // 10. Self-referential inductive header (lean-0020): header cannot mention unfinished inductive.
    let self_ref = read(
        r#"{"in":1,"str":{"pre":0,"str":"Bad"}}
{"in":2,"str":{"pre":1,"str":"rec"}}
{"in":3,"str":{"pre":0,"str":"u"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"const":{"name":1,"us":[]},"ie":1}
{"forallE":{"binderInfo":"default","body":0,"name":0,"type":1},"ie":2}
{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":1,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":0}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":1,"numNested":0,"numParams":0,"type":2}]}}"#,
    )
    .unwrap();
    rejects(&self_ref, "unavailable constant Bad");
}

#[test]
fn safety_scopes_let_dependencies_and_forged_primitives() {
    // 1. Unsafe / partial declarations must be rejected (lean-0019).
    for decl in [
        r#"{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":true}}"#,
        r#"{"opaque":{"all":[1],"name":1,"type":0,"value":0,"levelParams":[],"isUnsafe":true}}"#,
        r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"unsafe","type":1,"value":0}}"#,
        r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"partial","type":1,"value":0}}"#,
    ] {
        let Err(err) = read(&format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
             {{\"il\":1,\"succ\":0}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"ie\":1,\"sort\":1}}\n{decl}"
        )) else {
            panic!("expected invalid: {decl}")
        };
        assert_eq!(err.kind(), crate::ErrorKind::Invalid, "{decl}: {err}");
    }

    // 2. Loose bound variables in axiom, def, thm, and opaque must be rejected (lean-0011, lean-0025).
    for decl in [
        r#"{"axiom":{"name":2,"type":3,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":1,"value":3}}"#,
        r#"{"opaque":{"all":[2],"name":2,"type":1,"value":3,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":2,"value":3}}"#,
    ] {
        let p = read(&format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"P\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"Bad\"}}}}\n\
             {{\"il\":1,\"succ\":0}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"ie\":1,\"sort\":1}}\n\
             {{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":2}}\n\
             {{\"ie\":3,\"bvar\":0}}\n\
             {{\"axiom\":{{\"name\":1,\"type\":0,\"levelParams\":[],\"isUnsafe\":false}}}}\n{decl}"
        ))
        .unwrap();
        rejects(&p, "loose bound variable");
    }

    // 3. Dependent let-binding chain (lean-0004): let y : Type := Prop; let x : y := P; x.
    let dep_let = r#"{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"depLet"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"const":{"name":1,"us":[]},"ie":2}
{"bvar":0,"ie":3}
{"ie":4,"letE":{"body":3,"name":0,"nondep":false,"type":3,"value":2}}
{"ie":5,"letE":{"body":4,"name":0,"nondep":false,"type":1,"value":0}}
{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}
{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":5}}"#;
    accepts(&read(dep_let).unwrap());
    // Even an unused binding must check. Here y reduces to Prop, and Prop has type Type.
    let unused = dep_let.replace(r#""body":3"#, r#""body":2"#);
    accepts(&read(&unused).unwrap());
    let invalid = unused.replace(r#""value":2"#, r#""value":0"#);
    rejects(&read(&invalid).unwrap(), "type mismatch");

    // 4. Theorem whose type is not a proposition must be rejected.
    let non_prop_thm = read(
        r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":1,"value":0}}"#,
    )
    .unwrap();
    rejects(&non_prop_thm, "theorem type is not a proposition");

    // 5. Undeclared universe parameter in a declaration must be rejected (lean-0012).
    let undecl_u = read(
        r#"{"in":1,"str":{"pre":0,"str":"u"}}
{"in":2,"str":{"pre":0,"str":"A"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}"#,
    )
    .unwrap();
    rejects(&undecl_u, "undeclared universe u");

    // 6. Forged prelude primitives (Nat.gcd, Char.ofNat, String, String.ofList) must be rejected.
    for (ns, item) in [("Nat", "gcd"), ("Char", "ofNat"), ("String", "ofList")] {
        let p = read(&format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{ns}\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"{item}\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"axiom\":{{\"name\":2,\"type\":0,\"levelParams\":[],\"isUnsafe\":false}}}}"
        ))
        .unwrap();
        rejects(&p, &format!("incompatible primitive {ns}.{item}"));
    }

    // 7. Unsupported export format version returns Unsupported, not Invalid.
    let newer = b"{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n";
    let Err(err) = Program::decode(&newer[..], newer.len() as u64) else {
        panic!("expected unsupported version")
    };
    assert_eq!(err.kind(), crate::ErrorKind::Unsupported);
    assert!(
        err.to_string().contains("expected lean4export 3.1.0"),
        "{err}"
    );

    // 8. New inductive flag (`isK`) returns Unsupported.
    let with_isk = include_str!("fixtures/ticket.ndjson").replace(
        r#""isReflexive":false"#,
        r#""isK":false,"isReflexive":false"#,
    );
    let Err(err) = Program::decode(with_isk.as_bytes(), with_isk.len() as u64) else {
        panic!("expected unsupported flag")
    };
    assert_eq!(err.kind(), crate::ErrorKind::Unsupported);
    assert!(err.to_string().contains("new inductive flags"), "{err}");
}
