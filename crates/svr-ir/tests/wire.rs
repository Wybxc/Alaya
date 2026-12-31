//! Test the transport boundary without rustc or Lean. Logical validity is
//! checked independently during replay, including every cached proof node.
use alaya_ir::{Term, archive::Archive, program::Law};
use serde_json::{Value, from_value, json, to_value};
use svr_ir::{
    annotation::{Loan, ProofSite, ProofTerm},
    certificate::{ProofNode, VerificationReceipt},
    cfg::{ExtractedBody, ImportSlot, LinkedBody, Operand, Statement, Terminator},
    contract::{Clause, ExtractedClause, Predicate, Scalar},
    extraction::DefinitionId,
    linking::{ExtractedProcedure, Library, LinkedFunction, LinkedProcedure, LinkedProgram},
    wire::FORMAT,
};

fn id(local: u64) -> DefinitionId {
    DefinitionId::new(0x1234, local)
}

fn place(local: usize) -> Value {
    json!({"local":local,"projection":[]})
}

fn indirect(local: usize) -> Value {
    json!({"local":local,"projection":["deref",{"field":0}]})
}

fn unit() -> Value {
    json!({"kind":["tuple",[]],"layout":{"size":0,"align":1}})
}

fn abi() -> Value {
    json!({"parameters":[],"result":unit(),"may_unwind":false})
}

#[test]
fn locations_round_trip_but_calls_cannot_cross_phases() {
    let mut value = json!({
        "blocks": [
            {"statements": [
                ["borrow", 2, indirect(1)],
                ["marker"]],
             "terminator": ["call", id(1), [["mut", 2]], ["ref", 3], 1]},
            {"statements": [], "terminator": ["return"]}
        ],
        "signature":abi(), "locals":[]
    });
    let body: ExtractedBody = from_value(value.clone()).unwrap();
    assert_eq!(to_value(&body).unwrap(), value);
    assert!(from_value::<LinkedBody>(value.clone()).is_err());
    let linked = body
        .try_map_calls(|callee| {
            assert_eq!(callee, svr_ir::cfg::Callee::Direct(id(1)));
            Ok::<_, ()>(ImportSlot(0))
        })
        .unwrap();
    value["blocks"][0]["terminator"][1] = json!(0);
    assert_eq!(to_value(&linked).unwrap(), value);
    assert!(from_value::<ExtractedBody>(value.clone()).is_err());
    assert_eq!(from_value::<LinkedBody>(value.clone()).unwrap(), linked);
    // Compiler facts and proofs are joined by MIR position, never by an
    // index stored in the executable instruction.
    for legacy in [
        json!(["borrow", 7, 2, ["deref", 1, 0], 1]),
        json!(["marker", 0]),
    ] {
        assert!(from_value::<Statement>(legacy).is_err());
    }
    let mut fact = json!({"id": 7, "region": 9, "issued": [0, 0], "activation": null,
                           "ends": [[1, 0]]});
    assert!(from_value::<Loan>(fact.clone()).is_ok());
    value["loans"] = json!([fact]);
    assert!(from_value::<LinkedBody>(value).is_err());
    fact["issued"] = json!([0]);
    assert!(from_value::<Loan>(fact).is_err());
    for malformed in [
        json!(["return", null]),
        json!(["goto"]),
        json!(["call", -1, [], 1, 0]),
        json!(["unknown"]),
    ] {
        assert!(from_value::<Terminator<ImportSlot>>(malformed).is_err());
    }
    for bad in [
        json!(123),
        json!(""),
        json!("x".repeat(32)),
        json!("A".repeat(32)),
        json!("0".repeat(33)),
    ] {
        assert!(from_value::<DefinitionId>(bad).is_err());
    }
}

#[test]
fn arithmetic_preserves_the_mir_overflow_mode() {
    for op in ["add", "sub", "mul"] {
        for flag in [true, false] {
            let stmt = json!([
                "arithmetic",
                place(2),
                op,
                ["read", place(1)],
                ["int", "1"],
                flag
            ]);
            let parsed = from_value::<Statement>(stmt.clone()).unwrap();
            assert_eq!(to_value(parsed).unwrap(), stmt);
        }
    }
    for bad in [
        json!([
            "arithmetic",
            place(2),
            "eq",
            ["read", place(1)],
            ["int", "1"],
            true
        ]),
        json!([
            "arithmetic",
            place(2),
            "add",
            ["read", place(1)],
            ["int", "1"],
            0
        ]),
        json!([
            "arithmetic",
            place(2),
            "mul",
            ["read", place(1)],
            ["int", "1"]
        ]),
    ] {
        assert!(from_value::<Statement>(bad).is_err());
    }
}

#[test]
fn annotations_and_predicates_are_not_executable() {
    for stmt in [json!(["live", 2]), json!(["dead", 4])] {
        assert_eq!(
            to_value(from_value::<Statement>(stmt.clone()).unwrap()).unwrap(),
            stmt
        );
    }
    for bad in [
        json!(["live", ["slots", 2]]),
        json!(["dead", ["deref", 1, 0]]),
    ] {
        assert!(from_value::<Statement>(bad).is_err());
    }
    let sum = json!(["add", ["read", indirect(2)], ["int", "1"]]);
    assert!(from_value::<ProofTerm>(sum.clone()).is_ok());
    assert!(from_value::<Operand>(sum.clone()).is_err());
    assert!(from_value::<Statement>(json!(["assign", place(3), [sum]])).is_err());
    let marker = json!(["marker", 1, [0, ["deref", 2, 0]]]);
    assert!(from_value::<Statement>(marker).is_err());
    let proof = json!(["proof", [1, 2], [place(0), indirect(2)], [[null, "auto"]]]);
    assert!(from_value::<ProofSite>(proof.clone()).is_ok());
    assert!(from_value::<Statement>(proof).is_err());
    let call = json!([
        "apply_spec",
        [1, 2],
        [place(0), indirect(2)],
        [],
        3,
        [indirect(2), place(0)],
        [1],
        [2, 0]
    ]);
    assert_eq!(
        to_value(from_value::<ProofSite>(call.clone()).unwrap()).unwrap(),
        call
    );
    assert!(from_value::<Statement>(call.clone()).is_err());
    let mut truncated = call.clone();
    truncated.as_array_mut().unwrap().pop();
    assert!(from_value::<ProofSite>(truncated).is_err());
    let mut extra = call.clone();
    extra.as_array_mut().unwrap().push(json!("trusted"));
    assert!(from_value::<ProofSite>(extra).is_err());
    let mut named = call;
    named[4] = json!("f");
    assert!(from_value::<ProofSite>(named).is_err());
    let pred = json!(["predicate", {"item":{"identity":id(7),"path":"m::test"}}, [["slot",0]]]);
    let clause = json!(["and", ["not", pred], ["eq", ["slot", 0], ["int", "0"]]]);
    assert!(from_value::<ExtractedClause>(clause.clone()).is_ok());
    assert!(from_value::<Clause>(clause.clone()).is_err());
    assert!(from_value::<Operand>(clause).is_err());
    assert!(from_value::<Operand>(pred).is_err());
    let indirect = json!(["read", indirect(2)]);
    assert!(from_value::<Operand>(indirect.clone()).is_ok());
    assert!(from_value::<Clause>(indirect.clone()).is_err());
    assert!(from_value::<Scalar>(indirect).is_err());
    let inferred = json!(["eq", ["slot", 0], ["and", ["slot", 1], ["slot", 2]]]);
    assert_eq!(
        to_value(from_value::<Clause>(inferred.clone()).unwrap()).unwrap(),
        inferred
    );
}

fn library(name: &str) -> Library {
    (
        name.into(),
        Archive {
            format: Archive::FORMAT.into(),
            modules: vec![],
        },
    )
}

fn procedure(name: &str, owner: &str, calls: &[u64]) -> ExtractedProcedure {
    let mut blocks: Vec<_> = calls
        .iter()
        .enumerate()
        .map(|(i, n)| json!({"statements": [], "terminator": ["call", id(*n), [], place(0), i+1]}))
        .collect();
    blocks.push(json!({"statements": [], "terminator": ["return"]}));
    from_value(json!({
        "name":name,
        "correctness":"partial", "requires":[], "ensures":[], "using":[[owner,"law",[],null]], "proofs":[],
        "loans":[], "decreases":null, "body":{"blocks":blocks,"signature":abi(),"locals":[]}
    }))
    .unwrap()
}

fn linked(local: u64, name: &str, owner: &str, calls: &[u64]) -> LinkedFunction {
    procedure(name, owner, calls)
        .link(id(local), |_, _| unreachable!(), |_, _| unreachable!())
        .unwrap()
}

#[test]
fn compiler_bindings_require_elaboration_before_linking() {
    let mut data = to_value(procedure("client", "logic", &[1])).unwrap();
    data["using"] = json!([
        ["math", "plain", [], null],
        ["trait", "bound", [], {"signatures":[],"value":"Int","members":[]}]
    ]);
    data["requires"] =
        json!([["predicate",{"item":{"identity":id(8),"path":"test"}},[["int","1"]]]]);
    let extracted: ExtractedProcedure = from_value(data).unwrap();
    assert!(
        extracted
            .clone()
            .link(
                id(2),
                |_, _| Err("unknown predicate".into()),
                |_, _| unreachable!()
            )
            .is_err()
    );
    let predicate = |_, arity| {
        assert_eq!(arity, 1);
        Ok(Predicate(vec![]))
    };
    assert!(
        extracted
            .clone()
            .link(id(2), predicate, |_, _| Err("unknown law".into()))
            .is_err()
    );
    let resolved = extracted
        .link(id(2), predicate, |instance, name| {
            assert_eq!((instance.value.as_str(), name), ("Int", "bound"));
            Ok(Law {
                id: name.into(),
                params: 0,
                args: vec![],
                requires: vec![],
                result: None,
                ensures: Term::symbol("True"),
                decreases: None,
            })
        })
        .unwrap();
    let f = resolved.function;
    assert!(f.annotations.using[0].3.is_none());
    assert_eq!(f.annotations.using[1].3.as_ref().unwrap().id, "bound");
    let mut encoded = to_value(&f).unwrap();
    assert_eq!(from_value::<LinkedProcedure>(encoded.clone()).unwrap(), f);
    encoded["blocks"] = json!([]);
    assert!(from_value::<LinkedProcedure>(encoded).is_err());
    let mut open = to_value(procedure("c", "logic", &[])).unwrap();
    open["using"] = to_value(&f.annotations.using).unwrap();
    assert!(from_value::<ExtractedProcedure>(open).is_err());
}

#[test]
fn graphs_are_closed_and_first_use_determines_slots() {
    let p = linked(1, "p", "private", &[]);
    let q = linked(2, "q", "logic", &[]);
    let c = linked(3, "c", "logic", &[2, 1, 2]);
    assert_eq!(c.imports, [id(2), id(1)].map(svr_ir::cfg::Callee::Direct));
    assert_eq!(
        c.function.body.calls().map(|i| i.0).collect::<Vec<_>>(),
        [0, 1, 0]
    );
    let libs = || vec![library("private"), library("logic")];
    assert!(LinkedProgram::new(libs(), vec![p.clone(), c.clone(), q.clone()]).is_err());
    assert!(LinkedProgram::new(libs(), vec![p.clone(), p.clone()]).is_err());
    assert!(LinkedProgram::new(libs(), vec![p.clone()]).is_err());
    assert!(LinkedProgram::new(vec![], vec![p.clone()]).is_err());
    let close = |c| LinkedProgram::new(libs(), vec![p.clone(), q.clone(), c]);
    let mut invalid = c.clone();
    invalid.imports.pop();
    assert!(close(invalid).is_err());
    let mut invalid = c.clone();
    invalid.imports.push(svr_ir::cfg::Callee::Direct(id(1)));
    assert!(close(invalid).is_err());
    let mut invalid = c.clone();
    invalid.imports[1] = svr_ir::cfg::Callee::Direct(id(2));
    assert!(close(invalid).is_err());
    let mut program = close(c).unwrap();
    assert_eq!(program.without_provider("p").unwrap(), ["c"]);
    assert_eq!(program.functions(), &[q]);
    assert_eq!(
        to_value(program.input()).unwrap()["libraries"],
        json!([library("logic")])
    );
}

#[test]
fn components_are_closed_and_fail_as_a_unit() {
    // DFS may finish half the cycle before visiting its external dependency.
    let items = vec![
        linked(2, "odd", "logic", &[1]),
        linked(3, "base", "logic", &[]),
        linked(1, "even", "logic", &[2, 3]),
        linked(4, "caller", "logic", &[1]),
        linked(5, "self", "logic", &[5]),
    ];
    let mut program = LinkedProgram::new(vec![library("logic")], items).unwrap();
    let names = |p: &LinkedProgram| {
        p.functions()
            .iter()
            .map(|f| f.function.name.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&program), ["base", "odd", "even", "caller", "self"]);
    assert_eq!(program.without_provider("even").unwrap(), ["odd", "caller"]);
    assert_eq!(names(&program), ["base", "self"]);
    assert!(
        LinkedProgram::new(
            vec![library("logic")],
            vec![linked(1, "bad", "logic", &[1, 9])]
        )
        .is_err()
    );
}

fn signature() -> Value {
    json!({"signature":abi(),
           "correctness":"partial", "requires": [], "ensures": []})
}

fn pair() -> (LinkedProgram, VerificationReceipt) {
    let p = linked(1, "p", "private", &[]);
    let c = linked(2, "c", "logic", &[1]);
    let receipt = from_value(json!({
        "ok":true, "checked":["p","c"], "reused":["c"],
        "evidence":[
            {"requested":"partial","decreases":null,"identity":id(1),"imports":[],"slots":[],"public":signature(),"plan":[[0,0,0,[]]]},
            {"requested":"partial","decreases":null,"identity":id(2),"imports":[id(1)],"slots":[signature()],"public":signature(),
             "plan":[[0,0,1,[1]],[1,0,0,[]]]}
        ],
        "proofs":{"c":{
            "key":{
                "source":{"body":c.function.body,"loans":[],"proofs":[],"decreases":null},
                "signature":{"format":FORMAT,"contract":signature(),"using":c.function.annotations.using,
                             "libraries":[library("logic")],"slots":[signature()]}
            },
            "proof":[["n","340282366920938463463374607431768211456"]]
        }}
    }))
    .unwrap();
    let program =
        LinkedProgram::new(vec![library("private"), library("logic")], vec![p, c]).unwrap();
    (program, receipt)
}

#[test]
fn attachment_rejects_incomplete_or_stale_results_atomically() {
    for mutate in [
        (|r: &mut VerificationReceipt| r.ok = false) as fn(&mut VerificationReceipt),
        |r| r.checked.reverse(),
        |r| r.evidence.truncate(1),
        |r| r.evidence[1].identity = id(9),
        |r| r.evidence[1].imports[0] = svr_ir::cfg::Callee::Direct(id(9)),
        |r| r.evidence[1].requested = svr_ir::contract::Correctness::Total,
        |r| r.evidence[1].slots[0].contract.correctness = svr_ir::contract::Correctness::Total,
        |r| r.evidence[0].public.contract.correctness = svr_ir::contract::Correctness::Total,
        |r| r.evidence[1].slots.clear(),
        |r| r.evidence[1].slots[0].signature.result.layout.align = 2,
        |r| r.evidence[1].public.signature.result.layout.align = 2,
        |r| r.evidence[1].public.signature.may_unwind = true,
        |r| r.evidence[1].slots[0].signature.may_unwind = true,
        |r| r.evidence[1].plan.clear(),
        |r| r.evidence[1].decreases = Some(Scalar::Int("1".into())),
        |r| {
            let key = &mut r.proofs.as_mut().unwrap().get_mut("c").unwrap().key;
            key.source.decreases = Some(Scalar::Int("1".into()));
        },
        |r| {
            r.proofs
                .as_mut()
                .unwrap()
                .get_mut("c")
                .unwrap()
                .key
                .signature
                .format
                .clear()
        },
        |r| r.reused.push("c".into()),
        |r| r.reused[0] = "p".into(),
        |r| {
            r.proofs
                .as_mut()
                .unwrap()
                .get_mut("c")
                .unwrap()
                .key
                .source
                .body
                .blocks
                .clear()
        },
        |r| {
            r.proofs
                .as_mut()
                .unwrap()
                .get_mut("c")
                .unwrap()
                .key
                .signature
                .libraries
                .clear()
        },
        |r| {
            r.proofs
                .as_mut()
                .unwrap()
                .get_mut("c")
                .unwrap()
                .key
                .source
                .loans
                .push(Loan {
                    id: 0,
                    region: Some(0),
                    issued: [0, 0],
                    activation: None,
                    ends: vec![],
                })
        },
        |r| {
            r.proofs
                .as_mut()
                .unwrap()
                .get_mut("c")
                .unwrap()
                .proof
                .clear()
        },
    ] {
        let (program, mut receipt) = pair();
        mutate(&mut receipt);
        let before = to_value(&receipt.evidence).unwrap();
        assert!(program.input().bind(&receipt).is_err());
        assert_eq!(to_value(&receipt.evidence).unwrap(), before);
        assert!(to_value(program.input()).unwrap()["functions"][0]["evidence"].is_null());
    }
    assert!(from_value::<ProofNode>(json!(["n", 1])).is_err());
}

#[test]
fn projected_clients_retain_only_public_bindings_and_referenced_libraries() {
    let (program, receipt) = pair();
    let certified = program.input().bind(&receipt).unwrap();
    assert_eq!(
        to_value(&certified).unwrap()["functions"][1]["evidence"],
        json!(receipt.evidence[1])
    );
    let projected = to_value(certified.clients()).unwrap();
    assert_eq!(projected["format"], FORMAT);
    assert_eq!(projected["libraries"], json!([library("logic")]));
    let mut client = to_value(&program.functions()[1].function).unwrap();
    client["slots"] = json!([signature()]);
    assert_eq!(projected["clients"], json!([client]));
}

#[test]
fn harness_comparison_preserves_call_targets_and_external_references() {
    let report = |first, second, caller, callee, test| {
        from_value::<svr_ir::extraction::ExtractionReport>(json!({
            "crate":"local","test":test,"manifest_path":"Cargo.toml","books":[],"math":[],
            "declarations":[],"obligations":[],"proof_sites":{},"function_sites":{},
            "external_functions":{id(9).to_string():"dependency::helper"},
            "functions":[
                {"identity": id(first), "function": procedure("a","logic",&[])},
                {"identity": id(second), "function": procedure("b","logic",&[])},
                {"identity": id(caller), "function": procedure("c","logic",&[callee,9])}
            ]
        }))
        .unwrap()
    };
    let library = report(1, 2, 3, 1, false);
    assert!(library.same_inputs(&report(4, 5, 6, 4, true)));
    assert!(!library.same_inputs(&report(4, 5, 6, 5, true)));
    assert!(!library.same_inputs(&report(4, 4, 6, 4, true)));
    assert!(!library.same_inputs(&report(4, 5, 6, 9, true)));
    assert!(!library.same_inputs(&report(4, 5, 9, 4, true)));
    let mut different = report(4, 5, 6, 4, true);
    different.external_functions.clear();
    assert!(!library.same_inputs(&different));
}
