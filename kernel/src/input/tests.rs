use super::*;
const META: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
fn read(s: &str) -> R<Program> {
    let lines = format!("{META}\n{s}\n");
    Program::decode(lines.as_bytes(), lines.len() as u64)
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
