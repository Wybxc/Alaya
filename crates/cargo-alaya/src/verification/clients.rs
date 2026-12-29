//! Project checked bodies onto their public import slots. The full program
//! separately retains all compiler identities and link evidence.
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) fn project(program: &Value) -> Value {
    let mut clients = Vec::new();
    let mut used = BTreeSet::new();
    for item in program["functions"].as_array().unwrap() {
        if item["imports"].as_array().unwrap().is_empty() {
            continue;
        }
        for application in item["using"].as_array().unwrap() {
            used.insert(application[0].as_str().unwrap());
        }
        let mut client = item.as_object().unwrap().clone();
        let proof = client.remove("evidence").unwrap();
        client.remove("identity");
        client.remove("imports");
        client.insert("slots".into(), proof["slots"].clone());
        clients.push(client);
    }
    clients.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
    let libraries: Vec<_> = program["libraries"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| used.contains(entry[0].as_str().unwrap()))
        .collect();
    json!({"format":program["format"], "libraries":libraries, "clients":clients})
}
