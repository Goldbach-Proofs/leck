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
