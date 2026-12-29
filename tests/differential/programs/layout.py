"""Generate ordinary Cargo libraries and compare Rust layout and execution.

The native driver observes safe field offsets and values. Padding is never
read from a Rust pointer. Its poison pattern is checked inside the CFG.
"""
from copy import deepcopy
from itertools import permutations
import json
from pathlib import Path
import tempfile

from tests.differential.programs.verify import build_program, project, run_release
from tests.support.replay import CHECK, ROOT, require, run

# The product contains a nested tuple. Choose distinct declaration orders,
# including a naturally padded C layout and a reordered Rust layout.
TYPES = {"tag": "u8", "mid": "u64", "end": "u16", "inner": "(i32, bool)"}
LEAVES = {"tag": ("tag",), "mid": ("mid",), "end": ("end",), "inner": ("inner.0", "inner.1")}
WIDTH = {"tag": 1, "mid": 8, "end": 2, "inner.0": 4, "inner.1": 1}
CASES = [
    ("#[repr(C)]", 0), ("", 0), ("#[repr(C, align(32))]", 13), ("", 22),
]
LIBRARY = """
pub enum Small { A, B }
#[repr(u64)]
pub enum Wide { A, B }

#[alaya::ensures(*a == y && *b == x && result == old(*b))]
pub fn scatter(a: &mut u16, x: u64, b: &mut u64, y: u16) -> u64 {
    let saved = *b;
    *b = x;
    *a = y;
    saved
}
"""


def generate(index, representation, order):
    fields = ", ".join(f"pub {key}: {TYPES[key]}" for key in order)
    leaves = [name for key in order for name in LEAVES[key]]
    library = f"""
{representation}
pub struct Packet{index} {{ {fields} }}

#[alaya::ensures(p.end == y && p.mid == x && result == old(p.mid))]
pub fn relay{index}(p: &mut Packet{index}, x: u64, y: u16) -> u64 {{
    let before = scatter(&mut p.end, x, &mut p.mid, y);
    alaya::proof!(p.end == y && p.mid == x, {{ auto() }});
    before
}}

pub fn project{index}(p: &mut Packet{index}) -> &mut u64 {{ &mut p.mid }}

#[alaya::ensures(p.mid == x)]
pub fn set{index}(p: &mut Packet{index}, x: u64) {{
    *project{index}(p) = x;
}}

pub fn nested{index}(p: &mut Packet{index}, x: i32) -> i32 {{
    let r = &mut p.inner.0;
    let saved = *r;
    *r = x;
    alaya::proof!(p.inner.0 == x, {{ auto() }});
    saved
}}

pub fn choose{index}(p: Packet{index}, x: Small, y: Wide) -> i32 {{
    match x {{
        Small::A => p.inner.0,
        Small::B => match y {{ Wide::A => 1, Wide::B => -1 }}
    }}
}}
"""
    offsets = ", ".join(f"offset_of!(Packet{index}, {name})" for name in leaves)
    values = ", ".join(f"p.{name} as i128" for name in leaves)
    driver = f"""
    println!("layout {index} {{}} {{}} {{:?}}", size_of::<Packet{index}>(),
        align_of::<Packet{index}>(), [{offsets}]);
    for (tag, mid, end, inner, x, y, z) in [
        (0, 0, u16::MAX, (i32::MIN, true), u64::MAX, 0, i32::MAX),
        (255, u64::MAX, 0, (i32::MAX, false), 0, u16::MAX, i32::MIN),
        (3, 0x0123456789abcdef, 11, (-707, true), 0xfedcba9876543210, 40000, 17),
    ] {{
        let mut p = Packet{index} {{ tag, mid, end, inner }};
        let input = [{values}, x as i128, y as i128];
        let r = relay{index}(&mut p, x, y);
        println!("relay {index} {{:?}}|{{:?}}", input, [r as i128, {values}]);
        let input = [{values}];
        let base = std::ptr::addr_of!(p).addr();
        let ptr = std::ptr::from_mut(project{index}(&mut p));
        let ordinal = [{offsets}].iter().position(|&o| o == ptr.addr() - base).unwrap();
        println!("project {index} {{:?}}|{{:?}}", input, [ordinal as i128, {values}]);
        let input = [{values}, z as i128];
        let r = nested{index}(&mut p, z);
        println!("nested {index} {{:?}}|{{:?}}", input, [r as i128, {values}]);
        for i in 0..2 {{
            for j in 0..2 {{
                let p = Packet{index} {{ tag, mid, end, inner }};
                let input = [{values}, i, j];
                let r = choose{index}(p, if i == 0 {{ Small::A }} else {{ Small::B }},
                    if j == 0 {{ Wide::A }} else {{ Wide::B }});
                println!("choose {index} {{:?}}|[{{}}]", input, r);
            }}
        }}
    }}
"""
    return library, driver, leaves


def little(value, width):
    return list(value.to_bytes(width, "little", signed=value < 0))


def packed(values, widths):
    return [b for z, width in zip(values, widths, strict=True) for b in little(z, width)]


def native(size, offsets, widths, values):
    data = [-1] * size
    for offset, width, z in zip(offsets, widths, values, strict=True):
        require(offset + width <= size and data[offset:offset+width] == [-1] * width, offsets)
        data[offset:offset+width] = little(z, width)
    return data


def example(functions, name):
    return next(f for f in functions if f["name"] == f"downstream::{name}")


def layout(functions, index, leaves, result):
    size, align, offsets = result.split(" ", 2)
    offsets = json.loads(offsets)
    sg = example(functions, f"choose{index}")["body"]["signature"]
    packet, small, wide = sg["parameters"]
    require(small["layout"]["size"] == 1 and wide["layout"]["size"] == 8, (small, wide))
    require(small["kind"][2:] == wide["kind"][2:] == [2, False], "ordinal tag mismatch")
    require(packet["layout"] == {"size": int(size), "align": int(align)}, packet)
    extracted = []
    for field in packet["kind"][2]:
        kind = field["ty"]["kind"]
        if kind[0] == "tuple":
            extracted.extend(field["offset"] + f["offset"] for f in kind[1])
        else:
            extracted.append(field["offset"])
    require(extracted == offsets, (leaves, extracted, offsets))
    for label in ("relay", "nested"):
        item = example(functions, f"{label}{index}")
        require(item["body"]["signature"]["parameters"][0]["kind"] == ["mut", packet], item["name"])
        require(item["proofs"] and item["loans"], item["name"])
    return int(size), offsets


def samples(program, rust, shapes):
    functions = program["functions"]
    cases = []
    layouts = {}
    for line in rust.splitlines():
        kind, index, result = line.split(" ", 2)
        leaves = shapes[int(index)]
        widths = [WIDTH[k] for k in leaves]
        if kind == "layout":
            layouts[index] = layout(functions, index, leaves, result)
            continue
        size, offsets = layouts[index]
        args, output = map(json.loads, result.split("|"))
        extra = {"relay": [8, 2], "nested": [4], "choose": [1, 8], "project": []}[kind]
        out_widths = [8 if kind in ("relay", "project") else 4] + (widths if kind != "choose" else [])
        # The callee borrows two nonadjacent fields of the same packet.
        lent = [offsets[leaves.index(k)] for k in ("end", "mid")] if kind == "relay" else []
        cases.append({
            "label": f"downstream::{kind}{index}", "args": args, "result": output,
            "inputBytes": packed(args, widths + extra), "outputBytes": packed(output, out_widths),
            "before": native(size, offsets, widths, args[:len(leaves)]),
            "after": native(size, offsets, widths, output[1:]) if kind != "choose" else [],
            "lent": lent,
        })
    require(len(cases) == len(CASES) * 21 and len(layouts) == len(CASES), layouts)
    require(any(offsets != sorted(offsets) for _, offsets in layouts.values()), "no field reordering")
    require(any(-1 in c["before"] for c in cases), "no padding")
    return cases


def reject_layouts(root, program):
    # Isolate one provider and omit receipts. Test kernel-side decoding
    # and planning without relying on a stale certificate to reject it.
    one = deepcopy(example(program["functions"], "choose0"))
    one["evidence"] = None
    path = root / "bad.json"

    def reject(mutator, reason="invalid Rust layout"):
        item = deepcopy(one)
        packet, small, wide = item["body"]["signature"]["parameters"]
        mutator(packet, packet["kind"][2], small, wide)
        path.write_text(json.dumps({**program, "functions": [item]}))
        run("lake", "env", CHECK, "check-program", path, reject=reason)

    reject(lambda p, fs, s, w: p["layout"].update(align=3))
    reject(lambda p, fs, s, w: fs[1].update(offset=0))
    reject(lambda p, fs, s, w: fs[1].update(offset=1))
    reject(lambda p, fs, s, w: fs[-1].update(offset=p["layout"]["size"]))
    reject(lambda p, fs, s, w: fs[2]["ty"]["layout"].update(size=4))
    reject(lambda p, fs, s, w: w["kind"].__setitem__(2, 0))


def exercise(root):
    out, env = project(root, "layout-controls")
    orders = list(permutations(TYPES))
    parts = [generate(i, rep, orders[j]) for i, (rep, j) in enumerate(CASES)]
    (root / "src/lib.rs").write_text(LIBRARY + "".join(src for src, _, _ in parts))
    driver = "use downstream::*;\nuse std::mem::{size_of, align_of, offset_of};\nfn main() {\n"
    (root / "src/main.rs").write_text(driver + "".join(code for _, code, _ in parts) + "}\n")
    program = build_program(root, out, env, release=True)
    rust = run_release(root, env).read_text()
    data = json.loads(program.read_bytes())
    require(len(data["functions"]) == 1 + 5 * len(parts), "incomplete cargo alaya coverage")
    inputs = root / "cases.json"
    inputs.write_text(json.dumps(samples(data, rust, [ls for _, _, ls in parts])))
    print(run("lake", "-d", "tests", "exe", "compare-layout", program, inputs).strip())
    reject_layouts(root, data)
    print("Rejected malformed alignments, overlap, sizes, bounds and tag counts")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="svr-layout-") as temp:
        exercise(Path(temp))
