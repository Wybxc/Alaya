# Alaya · Logic IR

Alaya 是一套用 Lean 4 实现的独立逻辑中间语言。给定一份原始项和声明环境，检查器恢复带类型与上下文索引的项。可以对它做替换、归约和匹配，也可以生成 Lean 原生定义，再把生成结果与原输入逐一核对。

本仓库是 M0 语言设计初稿。Lean 4.34.1，使用随 Lean 分发的库，无外部包。构建和测试均不需要 Rust。

## 运行

安装 Elan 后在仓库根目录运行以下命令。

```sh
lake build
lake exe alaya demo
lake test
bash scripts/check.sh
```

最后一条会依次构建、运行 Lean 验收、重新生成并比较八份固定输入，检查失败退出码和具体错误，再核对归约结果。首轮编译的多态列表与树示例会花更多时间。构建时出现的 `sorry` 警告是公开的证明缺口。

## 从一个谓词开始

下面这段可放在仓库根目录的 Lean 文件中，用 `lake env lean 文件名.lean` 检查。先执行 `lake test` 以构建示例。

```lean
import Alaya.Examples.Arithmetic
open Alaya Alaya.Prelude

def candidate : Nat → Prop := native% Inputs.even

example : closed I Examples.evenTerm = candidate := rfl
example : (reify% (fun n : Nat => ∃ k : Nat, n = 2 * k)) = Inputs.even := rfl
example : closed I Examples.evenTerm ≠ Examples.byThree := Examples.reject_three
```

[固定输入](Alaya/Examples/Inputs.lean) 中的 `even` 表示 `λn. ∃k. n = 2*k`。原始输入只包含变量、常量、应用和抽象。最内层的 `k` 是索引 0，外层的 `n` 是索引 1。将候选定义改为 `3*k` 仍能通过 Lean 类型检查，但在 `n = 2` 时两者不同。这个反证与 [原生目标重化和对应证明](Alaya/Examples/Arithmetic.lean) 一起编译。

## 验收结果

| 范围 | 可以复查的行为 | 入口 |
| --- | --- | --- |
| M0a · 核心 | 类型参数和绑定按索引检查。每次成功都附带擦除恢复输入的等式。任意环境下的重命名、弱化、替换与 β 语义引理已证明 | [类型](Alaya/Types.lean) · [项](Alaya/Term.lean) · [检查](Alaya/Check.lean) · [语义定理](Alaya/MetaTheory.lean) |
| M0a · 反例 | 在 z = 7、y = 9 时，(λx. λy. x) z 返回 7。越界变量、非函数应用和未登记符号分别失败 | [核心测试](AlayaTest/Core.lean) |
| M0b · 多态 | map[Nat,Bool] 得到 [true,false,true]。同一条结合律实例化到两种类型，另有独立归纳证明 | [列表](Alaya/Examples/Lists.lean) · [错误参数和原生绑定](AlayaTest/Registry.lean) |
| M0b · 组合 | 算术和列表模块双向合并。旧目标字节不变，两个兼容性证明可复用同一算术定理。冲突 ID 会失败 | [注册表](Alaya/Registry.lean) · [语义提升](Alaya/Link.lean) · [两种顺序](Alaya/Examples/Modules.lean) |
| M0c · 反射 | 生成原生 even，重化原生目标，证明所有 2n 都是偶数。检查乘数、绑定、零元和目标篡改 | [翻译器](Alaya/Reflection.lean) · [反例](AlayaTest/Reflection.lean) · [按 ID 重放](AlayaTest/Fact.lean) |
| M0c · 扩展 | 在外部注册 Tree、两个构造器与 fold，并登记两条计算方程及归纳原理。size 统计所有节点 | [树与 size](Alaya/Examples/Tree.lean) · [多态定理表](Alaya/Examples/TreeFacts.lean) |
| 设计实验 | 支持变量降级、带预算的正规化、带重复洞和作用域检查的单向匹配。匹配成功时有精确重建等式 | [归约](Alaya/Transform.lean) · [匹配](Alaya/Pattern.lean) · [测试](AlayaTest/Transform.lean) |

## 可信范围

[公理审计](AlayaTest/Audit.lean) 对 31 个指定声明逐个检查传递依赖，仅允许 Lean 的 `propext`、`Quot.sound` 和 `Classical.choice`。加入未列明的公理或引入 `sorryAx` 会使该组测试失败。`#guard` 执行测试只说明样本行为，不能代替全称定理。

13 个证明洞直接留在各自模块中。类型检查的完备性、一般签名扩展、正规化和模式求解还有未证性质。例如 `step_sound` 的洞会传播到 `normalize_sound`，`denote_lift` 的洞会传播到 `Fact.lift`。共享类型表的 `denote_promote` 与两种具体链接顺序已经通过独立审计。

`native%` 与 `reify%` 用于生成候选。对每次输出仍需明确的对应证明。当前实现只处理限定的闭合片段，原生对象由库作者登记。若同时改错输入和候选，单靠对应等式无法发现。这里没有 rustc 前端、Rust 程序语义或自验证结论。

## 延伸阅读

- [设计、链接与可选传输工具](docs/design.md)
- [与 MirrorCore 的逐项对照、相关文献和后续研究问题](docs/related-work.md)
- [五个长期场景](scenarios/) 仅用于记录需求和失败样例。它们不参与 Lean 构建。
