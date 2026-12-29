//! Protocol checks are independent of rustc and Lean. Semantic validity is
//! established by the Lean reader when the linked artifact is replayed.
use serde_json::{Value, from_value, json, to_value};
use svr_ir::{
    cfg::{Body, Terminator},
    program::{Function, Linked, Program},
    wire::{FORMAT, Report},
};

#[test]
fn round_trip_compiler_locations_and_bindings() {
    let value = json!({
        "blocks": [
            {"statements": [
                ["borrow", 7, 2, ["deref", 1, 0], 1],
                ["marker", 0, [0, ["deref", 2, 0]]]],
             "terminator": ["call", "def", [["mut", 2, 1]], ["ref", 3], 1]},
            {"statements": [], "terminator": ["return"]}
        ],
        "loans": [{"id": 7, "region": 9, "issued": [0, 0], "activation": null,
                   "ends": [[1, 0]]}],
        "roots": [[1, 0, 1]],
        "returns_ref": true
    });
    let body: Body = from_value(value.clone()).unwrap();
    assert_eq!(to_value(body).unwrap(), value);
    let mut malformed = value;
    malformed["loans"][0]["issued"] = json!([0]);
    assert!(from_value::<Body>(malformed).is_err());
    for malformed in [
        json!(["return", null]),
        json!(["goto"]),
        json!(["call", -1, [], 1, 0]),
        json!(["unknown"]),
    ] {
        assert!(from_value::<Terminator>(malformed).is_err());
    }
}

fn signature() -> Value {
    json!({"inputs": [], "outputs": [], "roots": [], "returns_ref": false,
           "requires": [], "ensures": []})
}

fn linked(name: &str, imports: Vec<String>) -> Linked {
    let mut data = json!({
        "name": name, "inputs": [], "outputs": [], "locals": [],
        "requires": [], "ensures": [], "using": [], "proofs": [],
        "body": {"blocks": [{"statements": [], "terminator": ["return"]}],
                 "loans": [], "roots": [], "returns_ref": false}
    });
    if !imports.is_empty() {
        data["using"] = json!([["logic", "law", [], null]]);
    }
    Linked {
        identity: format!("{name}-id"),
        function: from_value::<Function>(data).unwrap(),
        imports,
        evidence: None,
    }
}

fn pair() -> (Program, Report) {
    let program = Program::new(
        vec![("private".into(), json!({})), ("logic".into(), json!({}))],
        vec![linked("p", vec![]), linked("c", vec!["p-id".into()])],
    );
    let report = from_value(json!({
        "ok": true, "checked": ["p", "c"],
        "evidence": [
            {"identity": "p-id", "imports": [], "slots": [],
             "public": signature(), "plan": [[0,0,0,[]]]},
            {"identity": "c-id", "imports": ["p-id"], "slots": [signature()],
             "public": signature(), "plan": [[0,0,0,[]]]}
        ]
    }))
    .unwrap();
    (program, report)
}

#[test]
fn a_compiler_binding_cannot_decode_as_an_elaborated_law() {
    let mut data = to_value(linked("c", vec!["p-id".into()]).function).unwrap();
    data["using"] = json!([
        ["math", "plain", [], null],
        ["trait", "bound", [], "instance"]
    ]);
    assert!(from_value::<Function>(data.clone()).is_err());
    let extracted = || Linked {
        function: from_value::<Function<String>>(data.clone()).unwrap(),
        identity: "c-id".into(),
        imports: vec!["p-id".into()],
        evidence: None,
    };
    assert!(
        extracted()
            .resolve_laws(|_, _| Err("unknown law".into()))
            .is_err()
    );
    let resolved = extracted()
        .resolve_laws(|instance, name| {
            assert_eq!((instance.as_str(), name), ("instance", "bound"));
            Ok(alaya_ir::program::Law {
                id: name.into(),
                params: 0,
                args: vec![],
                requires: vec![],
                result: None,
                ensures: alaya_ir::Term::symbol("True"),
                decreases: None,
            })
        })
        .unwrap();
    assert!(resolved.using[0].3.is_none());
    assert_eq!(resolved.using[1].3.as_ref().unwrap().id, "bound");
    let encoded = to_value(&resolved.function).unwrap();
    assert!(from_value::<Function<String>>(encoded.clone()).is_err());
    assert_eq!(from_value::<Function>(encoded).unwrap(), resolved.function);
}

#[test]
fn attachment_rejects_incomplete_or_stale_results_atomically() {
    for mutate in [
        (|r: &mut Report| r.ok = false) as fn(&mut Report),
        |r| r.checked.reverse(),
        |r| r.evidence.truncate(1),
        |r| r.evidence[1].identity.push('x'),
        |r| r.evidence[1].imports[0].push('x'),
        |r| r.evidence[1].slots.clear(),
        |r| r.evidence[1].plan.clear(),
    ] {
        let (mut program, mut report) = pair();
        mutate(&mut report);
        let before = report.evidence.clone();
        assert!(program.attach(&mut report).is_err());
        assert_eq!(report.evidence, before);
        assert!(program.functions.iter().all(|f| f.evidence.is_none()));
    }
}

#[test]
fn projected_clients_retain_only_public_bindings_and_referenced_libraries() {
    let (mut program, mut report) = pair();
    assert!(program.clients().is_err());
    program.attach(&mut report).unwrap();
    assert!(report.evidence.is_empty());
    let projected = to_value(program.clients().unwrap()).unwrap();
    assert_eq!(projected["format"], FORMAT);
    assert_eq!(projected["libraries"], json!([["logic", {}]]));
    let mut client = to_value(&program.functions[1].function).unwrap();
    client["slots"] = json!([signature()]);
    assert_eq!(projected["clients"], json!([client]));
}
