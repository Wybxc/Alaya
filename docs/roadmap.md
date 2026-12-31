# Alaya 下一阶段开发计划

**实施中。** 基线为 `main` 的 `3d31019`。第 9 节记录进度，未标明完成的内容仍是目标设计。已实现的能力见[当前架构](architecture.md)和[验证保证](guarantees.md)。

SVR 已默认验证部分正确性（WP），用 `#[total]` 显式要求完全正确性（TWP）。第 7 节六组目标均有可运行实例。下面按实例说明已验证的保证和当前边界。

| 目标 | 已通过的检查 | 当前边界 |
| --- | --- | --- |
| A 正确性模式 | [模式与调用](../tests/differential/programs/Correctness.lean)、[递归](../tests/differential/programs/Recursion.lean)、[拒绝与缓存测试](../tests/regression/verification.py) | 递归组使用一阶字段契约和独立的栈预算 |
| B 所有权链表 | [反转](../tests/differential/programs/Owned.lean)和[跨包双次反转](../tests/differential/programs/Roundtrip.lean) | 使用已有节点，布局已知的链接字段 |
| C 借用与恢复 | [首元素可变借用](../tests/differential/programs/FirstMut.lean)和[数组元素](../tests/differential/programs/Arrays.lean) | 返回引用需要单一输入所有者 |
| D 动态数组 | [分配、扩容、读写、归还借用和析构](../tests/differential/programs/MiniVec.lean) | `MiniVec<T>` 按 `u16` 实例验证 |
| E 高阶操作 | [两次调用](../tests/differential/programs/Map.lean)、[单切片](../tests/differential/programs/Scan.lean)和[双切片](../tests/differential/programs/MapInto.lean) | 选定具体标量签名和捕获布局 |
| F 长期服务 | [无限循环](../tests/differential/programs/Serve.lean)和[共享原子状态下的交错执行](../tests/differential/programs/Atomics.lean) | 由 Lean 组合已编译的线程入口 |

## 1. 架构与职责

程序验证需要分别回答三个问题。空间规约描述程序需要和产生哪些资源，语义类型说明 Rust 操作如何维护这些资源，正确性模式决定是否还需要证明终止。三者应当可以独立选择、组合和检查。

| 组件 | 职责 |
| --- | --- |
| [Alaya](../Alaya/) | 数学定义、证明语言、逻辑规则、证据构造与检查。数学、BI、内联证明和良基性论证共享语言基础设施 |
| Noel | BI、资源代数、逻辑更新、WP、TWP 及其与执行语义的联系 |
| [LifetimeLogic](../LifetimeLogic/) | 权限、借用、挂起、恢复、生命周期关系和最终观察 |
| [SVR](../Svr/) | Rust 执行语义、规约、语义类型、程序逻辑、终止性、验证及模块化链接 |
| [Rust 工具链](../crates/) | 读取 Rust 源码、MIR 和借用事实，展开证明、搜索证据、调用检查器并发布结果 |

```mermaid
flowchart TD
    Rust["Rust 程序与借用事实"] --> CFG["SVR 执行语义"]
    CFG --> Plan["共享程序图与验证计划"]
    Contract["契约、循环不变量、局部断言"] --> Plan
    Types["语义类型与位置类型"] --> Rules["类型规则与资源推导"]
    Lifetime["LifetimeLogic"] --> Rules
    Plan --> Rules
    Plan --> Termination["终止性分析与证据"]
    Rules --> Obligations["程序证明义务"]
    Termination --> Obligations
    Proof["Alaya 数学证明、BI 证明与 proof!"] --> Obligations
    Obligations --> Logic["SVR 程序逻辑"]
    CFG --> Logic
    Logic --> WP["Noel WP"]
    Logic --> TWP["Noel TWP"]
    WP --> Lean["Lean 内核"]
    TWP --> Lean
    Proof --> Lean
```

保持一套执行语义、一套用户证明语言和一套共享验证计划。借鉴 RefinedRust 的语义类型、位置类型、固定恢复目标的借用和规则驱动的自动化。保留 Alaya 独立的证明语言、Noel 逻辑基础、可执行语义、证明重放和独立客户端验证。

## 2. 优先重构正确性模式

### 2.1 用户语义

基线的 [Satisfies](../Svr/Logic/Program/Spec.lean) 直接使用 `twp`，[空间循环切点](../Svr/VC/Cuts.lean) 强制携带自然数度量，[循环宏](../crates/alaya-macros/src/spec/loops.rs) 也要求空间循环同时提供不变量和度量。需要一起调整前端、程序逻辑、证据协议、公开接口和报告。

| 用户写法 | 必须建立的保证 |
| --- | --- |
| 普通 Rust 函数 | 默认 WP。即使没有显式契约，也要证明支持范围内的执行安全性 |
| `#[requires(...)]`、`#[ensures(...)]` | 在前置条件下安全执行，正常返回时满足数学和空间后置条件 |
| `#[total]` | 在相同前提下额外保证终止，可与上述契约任意组合 |
| `#[invariant(...)]` | 证明进入、保持与退出条件。默认不要求递减度量 |
| `#[decreases(...)]` | 显式提出度量。即使只要求 WP，也必须检查用户写出的递减证明 |

外层宏可使用 `#[alaya::total]`，也可以引入 `alaya::total` 后简写为 `#[total]`。

```rust
fn spin() {
    loop {}
}

#[total]
fn count(n: usize) -> usize {
    let mut i = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}
```

安全地持续执行的 `spin` 应通过 WP，添加 `#[total]` 后应被拒绝。若能推导 `n - i` 严格递减，`count` 可省略 `#[decreases]`。无法推导时，报告具体循环、缺失的度量或未证明的回边。

WP 仍要求每个可达的非终态都能合法前进，并覆盖所有实际后继。无限循环中的越界访问、非法借用或错误释放都必须被拒绝。解释器耗尽执行步数预算只表示本次运行未得到结果，不能据此判定程序错误、终止或发散。

**适用范围限于执行程序。** 数学递归定义、定理和证明函数仍须具备可靠的逻辑解释。禁止用无限递归构造 `proof!(False)`，也不能直接把只证明了 WP 的程序当成全定义数学函数。

### 2.2 共享程序逻辑

Noel 的 `wp` 与 `twp` 分别是同一单步算子 `stepWP` 的最大和最小不动点。已有 `twp_implies_wp`、`adequacy` 和 `total_adequacy`。SVR 应复用这些基础，并保留 [FunctionSpec](../Svr/Logic/Program/Spec.lean) 的签名、前置和后置条件。

[程序逻辑](../Svr/Logic/Program/Correctness.lean)已按正确性模式选择 Noel 的两个判断。
[满足关系](../Svr/Logic/Program/Spec.lean)把模式作为独立参数。以下为判断示意。

```text
Correctness = partial | total

programWP partial = Noel.wp
programWP total   = Noel.twp

Satisfies image spec mode
    要求 image 的签名与 spec 一致
    并且对所有参数 args 和掩码 E
    spec.pre args ⊢ programWP mode world E (.call image args) (spec.post args)
```

将模式贯穿指令、调用、循环、递归、链接及最终定理。共享读取、写入、frame、后果规则、资源恢复、checkpoint 和局部证明。分别导出安全性与完全正确性结论。审查当前依赖返回值、完整调用轨迹或执行结果存在性的接口，避免从 WP 导出必然返回的结论。保留已有 TWP 定理以及从 TWP 弱化到 WP 的规则。

### 2.3 循环与递归

共享循环头识别、程序点、存储与权限状态、ghost 参数、不变量以及循环体推导。将切点断言和终止性证据拆开。

| 证明义务 | WP | TWP |
| --- | --- | --- |
| 入口 | 建立不变量 | 相同 |
| 循环体 | 安全执行，回到循环头时恢复不变量 | 还需证明本轮执行终止 |
| 回边 | 用最大不动点的余归纳规则封闭，必须经过实际程序步骤 | 用良基归纳封闭，证明每条可达回边严格递减 |
| 出口 | 从不变量与退出条件推出后续义务 | 相同 |

递归调用按相同原则处理。先支持单函数，再处理相互递归的调用图强连通分量。明确区分逻辑递减度量、实际栈空间和解释器步数预算。基线的 Cargo 路径要求调用图无环，开放递归前必须解决栈容量、递归假设的合法使用和链接检查。WP 也不能忽略执行模型中的栈耗尽错误。

### 2.4 自动建立更强的保证

不能无条件从 `WP(e, Q)` 推出 `TWP(e, Q)`。优先复用已经检查的局部执行推导，为循环或递归补充良基证据，重新组合出完整 TWP 证明。若要直接使用提升定理，需先精确定义终止性假设，并证明它对相应的状态、资源、掩码、所有后继和空间后置条件成立。

| 场景 | 可尝试的证据 |
| --- | --- |
| 无环控制流 | 拓扑顺序、有限路径及所有可达调用的终止保证 |
| 单调计数循环 | 上界与计数器之差，检查溢出和所有回边 |
| 有界迭代 | 序列长度或剩余迭代次数 |
| 结构递归 | 严格子结构、长度或字典序度量 |
| 用户声明 | 检查 `decreases`、良基关系或已证明的终止性定理 |
| 已有 TWP | 直接复用，可弱化为 WP |

默认模式下，自动增强失败不影响已成立的 WP。显式要求 TWP 时，任何未解决的终止性义务都必须导致验证失败。用户显式提供的错误证明不能被自动搜索绕过。

### 2.5 调用、发布和独立编译

分别记录用户请求的保证（requested correctness）和已经证明的保证（established correctness）。未标注函数也能发布自动证明的 TWP。报告应明确展示实际保证和未满足的显式要求。

| 调用者要求 | 被调方公开保证 | 处理 |
| --- | --- | --- |
| WP | WP | 直接应用 |
| WP | TWP | 自动弱化 |
| TWP | TWP | 直接使用完全正确性调用规则 |
| TWP | WP | 对可达调用补充适用的终止性证据，否则拒绝 |

将保证写入公开槽位、证明收据、客户端依赖和缓存匹配条件。独立客户端只能依赖公开证据。若替换实现将 TWP 降为 WP，依赖 TWP 的旧证明必须失效。高阶函数对操作参数的要求也遵循同一规则。

## 3. 建立 Rust 语义类型和位置类型

从当前 [Typing](../Svr/Logic/Typing/) 的布局、放置、参数、所有权和返回规则提炼公共解释，先覆盖整数、字段和切片，再推广到递归数据结构。

| 抽象 | 需要表达的内容 |
| --- | --- |
| Semantic Type | 数学精化对象、物理布局、值所有权、共享解释、生命周期依赖和析构义务 |
| Location Type | 某一位置完整初始化、部分移动、未初始化、已借出、临时打开或等待恢复的状态 |
| Typing Context | 局部变量、位置、数学事实、活动借用、恢复义务和用户空间断言的组合 |
| Typing Judgment | 一个真实程序操作如何改变上下文，以及相应的程序逻辑证明 |

每个语义类型应给出 `Refinement`、`own`、`shared` 等解释和相应定律。复制、丢弃、共享必须有逻辑依据。移动 `pair.left` 后仍应允许访问 `pair.right`，并阻止直接使用整个 `pair`，直到缺失字段重新初始化。

首批类型依次覆盖布尔与整数、元组与结构体、数组与切片、`Option<T>`、`Box<T>`、可变引用和共享引用。泛型参数需要携带类型解释及其证明义务。

逐步建立 `TypedValue`、`TypedPlace`、`TypedOperand`、`TypedRvalue`、`TypedStatement`、`TypedBlock` 和 `TypedFunction`。每项规则都要从现有程序逻辑推出可靠性。单步操作尽量共用规则，循环、递归和可能发散的调用显式区分正确性模式。

## 4. 发展 LifetimeLogic

保留权限协议、具体内存实现、最终观察和 Noel 借用规则的独立职责。重点检验生命周期包含、共享借用、可变精化、嵌套 reborrow、最终观察和内部可变性。

借鉴 RefinedRust 的 pinned borrow，区分借用者当前持有的断言 P 与出借者最终要求的断言 Q。先验证现有 ticket 和恢复 continuation 能否表达所需规则，再决定是否增加一般借用模态。

部分正确性下，不能要求每一条无限执行最终释放所有借用。需要证明每个有限前缀都维护权限，父借用挂起期间不能被非法访问，实际释放时必须履行恢复义务，实际返回时必须满足函数契约。例如 `fn hold_forever(x: &mut i32) { loop { *x = 0; } }` 可以持续合法持有借用。

rustc 提供的 loan 和 region 事实用于指导推导。SVR 负责把实际执行事件映射到权限操作，由 LifetimeLogic 检查转换。生命周期结束本身不能充当资源恢复证明。

## 5. 组合一般规约与类型自动化

现有 [PublicSpec](../Svr/Spec/Public.lean) 和 `SpatialFormula` 描述纯数学条件与固定字段视图，[Conditions](../Svr/Logic/Program/General.lean) 和 [Procedure](../Svr/VC/Procedure.lean) 表达用户空间谓词及其数学索引。两条路径已经共享 `FunctionSpec` 和执行语义，但[认证入口](../Svr/Verification/Check.lean)仍区分字段与一般规约。

[Conditions.ofFields](../Svr/Logic/Program/Fields.lean) 已将固定字段保证带入一般空间调用。
[混合循环](../examples/proof-mode/examples/mixed_loop.rs)在同一推导中处理纯条件、引用字段与用户谓词。
仍需扩大可组合的类型和借用形式，尤其是同一调用内的重叠共享字段、递归结构的析构和异常时的引用恢复。

| 自动化任务 | 输出及约束 |
| --- | --- |
| 数学参数推导 | 实例化类型、精化和 ghost 参数，不能凭空产生资源 |
| 类型规则应用 | 根据真实 Rust 操作更新资源上下文，保留未使用的 frame |
| 逻辑证明搜索 | 为剩余数学和空间目标构造证据，检查显式规则的每个参数 |
| 终止性分析 | 产生可重放的良基证据，失败时按请求模式处理 |

用户应能为队列等数据结构定义数学模型、所有权和共享解释，并证明 `push`、`pop`、`len`、`drop` 的规约。客户端通过公开规约使用这些操作，无需验证器识别具体容器。

## 6. 扩展执行语义和证明语言

由实际验证案例决定实现顺序。继续让所有验证路径解释同一套 Rust CFG 和物理执行语义。

| 优先级 | 执行语义 |
| --- | --- |
| P0 | 结构体、元组、字段投影、枚举判别、部分移动和重新初始化、Box 分配与释放 |
| P1 | Drop、泛型数据结构与函数、递归与相互递归、一般数组和切片操作 |
| P2 | Trait、关联类型、捕获环境的闭包、裸指针、Unsafe Rust、panic 与 unwind |
| P3 | 原子操作、并发执行与共享不变量 |

Alaya 继续完善结构归纳、良基归纳、字典序、互递归定义和用户数学关系。允许在 `proof!` 中局部证明度量递减、精化等式或资源恢复。沿用 BI 证明设施，使用有序逻辑、结果逻辑、ghost state、逻辑更新和并发不变量检验扩展机制。只有出现共同且明确的推理需求后，才提炼新的抽象。

## 7. 目标案例与验收

继续维护[目标证明集](target-proofs/README.md)。设计材料可以使用伪代码，实际示例统一通过 `cargo alaya` 验证，独立 Lean 测试负责复述定理、核查依赖和拒绝篡改的证据。

### A. 正确性模式

| 案例 | 默认 WP | 显式 TWP |
| --- | --- | --- |
| 安全直线程序 | 通过 | 自动通过 |
| 有界计数循环 | 通过 | 推导或检查度量后通过 |
| 安全无限循环 | 通过 | 拒绝 |
| 无限循环中有可达非法访问 | 拒绝 | 拒绝 |
| 具有可靠递减证明的递归 | 通过 | 通过 |
| 执行安全但缺少终止依据的递归 | 满足栈与安全义务后可通过 | 拒绝 |
| 错误的显式递减证明 | 拒绝 | 拒绝 |
| 可达调用仅保证 WP 的操作 | 满足前置条件后通过 | 缺少额外依据时拒绝 |

额外检查跨包替换实现、过期缓存、非法循环假设、伪造度量和错误的强保证。验证用户未要求 TWP 时仍有机会自动获得它。

### B. 真实所有权链表

[切片 arena 反转](../examples/proof-mode/examples/reverse.rs)和[所有权链表反转](../examples/proof-mode/examples/owned.rs)
共用[同一组证明](../examples/proof-mode/src/chain.rs)。下例省略了契约与循环属性。

```rust
#[repr(C)]
struct Node<T> {
    next: Option<Box<Node<T>>>,
    value: T,
}

type Link<T> = Option<Box<Node<T>>>;

#[total]
fn reverse<T>(mut head: Link<T>) -> Link<T> {
    let mut prev = None;
    while let Some(mut node) = head {
        head = node.next.take();
        node.next = prev;
        prev = Some(node);
    }
    prev
}
```

证明结果序列等于输入序列的反转，保留原节点所有权和无关资源，验证部分移动、重新初始化及循环终止。再由独立客户端仅依赖公开规约和列表定理，证明两次反转恢复原序列。拒绝丢失节点、重复拥有、错误链接和不递减的度量。

### C. 可变借用与恢复

验证 `first_mut<T>(&mut List<T>) -> Option<&mut T>`。调用者能更新首元素，借用期间原对象受到正确限制，借用结束后数学模型反映最终写入，其他节点保持不变。拒绝提前恢复和使用旧值恢复。

### D. 动态数组

以具有裸指针、长度和容量的 `MiniVec<T>` 检验分配、扩容、已初始化前缀、`push`、`pop`、`get_mut` 和 `drop`。拒绝越界、未初始化读取和重复释放。

### E. 高阶操作

验证接受 `FnMut(T) -> U` 的 `map`。跟踪闭包捕获资源、多次调用、依赖返回值的规约及调用者 frame。仅有回调 WP 时一般只能保证 WP。回调提供 TWP、迭代有限且其他操作也终止时，应能推导整个函数的 TWP。

### F. 长期运行的程序

以 `serve` 事件循环验证各轮请求处理保持系统不变量、所有访问合法且资源使用正确。无需假设整个服务终止。后续再加入并发与共享状态。

## 8. 目标代码归属

以下是职责建议，允许直接重构或合并现有模块。优先消除重复语义，避免仅为目录整齐增加 crate 或长期保留平行实现。

```text
Alaya/                    数学语言、逻辑库、证明证据与检查
LifetimeLogic/            权限协议、借用、实现、观察及 Noel 解释
Svr/
  Rust/                   类型化 CFG 与程序位置
  Semantics/              Radium 风格内存、执行、调用、ABI
  Spec/                   契约、断言、精化、正确性保证与公开接口
  Logic/
    Memory/               堆与所有权
    Borrow/               Rust 操作与生命周期协议的联系
    Program/              模式化判断、调用、循环、递归、终止与 adequacy
    Types/                语义类型、精化、共享、析构
    Places/               位置类型、投影、初始化与恢复
    Typing/               类型上下文、判断与可靠性规则
  VC/                     程序图、符号执行、切点、终止义务、重放与可靠性
  Verification/           规则应用、证据搜索、终止性推导、认证和导出
  Link/                   公开规约、实现匹配与客户端复用
  Protocol/               传输格式与收据
crates/                   通用 Rust 工具链
examples/                 下游示例
tests/                    正反例、差分验证与独立证明检查
benchmarks/               性能测试
docs/target-proofs/       目标证明与语言设计材料
```

## 9. 开发顺序

阶段 1 至 3 已接通正确性模式、循环、直接递归调用和调用保证。默认 WP、
显式 TWP、自动证明更强保证以及调用方重放均沿用同一 CFG。
[服务循环](../examples/proof-mode/examples/serve.rs) 使用无度量的空间不变量。
`serve` 显式返回 `!`，调用者 `read_or_serve` 只有在模式为零时才能返回。
两种规约都检查调用点的前置条件、借用与保证，并排除 `!` 的正常返回。
[自递归与互递归](../examples/getting-started/examples/recursion.rs) 使用有界输入度量和独立的栈预算证明，当前支持一阶字段契约。
[度量推导](../Svr/VC/Rank.lean)覆盖计数器、到边界的距离、双计数器字典序和互递归阶段。
函数级 `#[decreases(expr)]` 允许为每个递归成员指定入口度量，其余成员可继续推导。
例如 `fusions` 的两个计数器都可能增加，但总和严格递减。显式度量在 WP 和 TWP 下都必须通过检查。
所有可达的递归调用都必须严格递减。同组函数可以分别导出 WP 和 TWP。
某个成员的保证变弱时，验证器重新检查全组，再检查依赖它的调用者。详见[用法](programs/pure.md#recursive-functions)。

阶段 4 和 5 已接通[语义类型](../Svr/Logic/Types/Basic.lean)、
[位置所有权](../Svr/Logic/Places/Ownership.lean)和[切片](../Svr/Logic/Places/Slice.lean)。
[部分移动](../examples/getting-started/examples/partial_move.rs)覆盖字段移动、传参、读取兄弟字段和补齐整个对象。
[固定数组](../examples/getting-started/examples/arrays.rs)按元素布局映射到位置类型，支持整数、布尔、运行时索引、长度和元素借用。
[独立重放](../tests/differential/programs/Arrays.lean)验证等值元素仍有不同位置。契约可以写 `xs[i]`、
`old(xs[i])` 和 `refers_to(result, xs[i])`。前端按元素展开，限制为 1024 项，借用要求位置非空。

阶段 6 已接通[共享引用](../examples/getting-started/examples/shared.rs)、重借用、
[生命周期包含](../LifetimeLogic/Inclusion.lean)与[带恢复条件的字段投影](../Svr/Logic/Places/Borrow.lean)。
固定字段规约为没有内部可变性的 `&T` 自动证明原值保持，实际发生释放时才读取最终值。
[只读切片](../examples/proof-mode/examples/shared_slices.rs)支持复制、从可变切片重借用、
长度查询和索引读取。同一调用可多次传入同一只读切片，两个形参映射到同一组真实单元。
[独立重放](../tests/differential/programs/SharedSlices.lean)验证共享读取、借用结束后写回和旁侧单元保持。
固定字段引用在同一调用内仍需互不重叠。

阶段 7 的[混合契约](../examples/proof-mode/examples/mixed.rs)支持在同一函数中组合切片谓词、
整数条件和引用字段。局部 `proof!` 可以交错使用字段断言、用户谓词检查点、
BI 引理和数学证明。[循环头](../examples/proof-mode/examples/mixed_loop.rs)可组合这三类不变量，
显式或自动推导的整数度量与谓词度量共享良基归纳规则。函数指针参数支持同样的混合契约。
混合契约的调用者也能直接复用普通字段契约和已验证的递归函数。
字段与空间规约都允许证明直接调用或回调不可达。对可达调用仍按其实际保证检查。
调用时暂停未借出的私有字段，返回时在原位置核对每个借出字段并更新其观察。[独立检查](../tests/differential/programs/Mixed.lean)重建完整规约并核对内存执行。

阶段 8 已接通薄指针 `Box<T>`、`Option<Box<T>>`、`while let`、`Some` 模式、
`None`、已知布局的字段投影和对可选指针字段的 `take`。编译器在函数的泛型环境中查询布局。
反转例子把 `next` 放在 `#[repr(C)]` 的第一个字段，移动链接时无需知道 `T` 的布局。
[独立检验](../tests/differential/programs/Owned.lean)把分配凭据和每个元素的类型资源
与节点身份配对，证明反转后的完整序列保留这些资源。
[跨包客户端](../tests/differential/programs/roundtrip.rs)调用两次反转，并使用另一个包中的列表定理。
[动态分配](../examples/proof-mode/examples/boxes.rs)覆盖整数与布尔值的 `Box::new`、
读取、覆盖、跨函数转移、隐式析构和显式 `drop`。未写空间契约时，
根据类型传递凭据和字节，返回值中的载荷由存在量词封装。元组和结构体允许部分移动，
析构只处理未移走的字段。可选标量堆指针在 `None` 分支不持有也不释放资源。公开规约分别限制堆增长和新分配编号的消耗，
后者覆盖已被释放的临时栈对象，可用于验证连续调用分配函数。分配需要足够的地址和编号，
释放必须同时交回凭据和完整字节。[独立重放](../tests/differential/programs/Boxes.lean)
还检查释放后再次读取失败及旁侧分配保持原值。泛型链表仍使用已存在的堆节点，
递归链表自身的析构尚未接通。

案例 C 的 [first_mut](../examples/proof-mode/examples/first_mut.rs) 已接通。
泛型函数返回 `Option<&mut T>`，出借者在投影存活期间继续受权限检查。
调用者在非空分支写入新值，使用含有原链接和尾部的 wand 恢复序列。
[独立重放](../tests/differential/programs/FirstMut.lean)检查空表、首元素为零、
多个节点及无关分配。反例覆盖提前结束借用、跨包调用后用旧值恢复和实例类型不符。
当前投影保守地借用整个根，要求 `#[repr(C)]` 首字段位于偏移零。
薄指针的具体类型实例各自经过 Lean 检查，暂不支持需要重新计算析构布局的替换。

阶段 9 已接通[直接调用闭包](../examples/getting-started/examples/captures.rs)。
`Fn` 共享捕获环境，`FnMut` 独占借用并传回更新后的字段，`FnOnce` 可以消耗捕获的堆对象。
每个实际闭包体都有独立的 MIR、借用事实、规约与正确性保证。
`until_stop` 在输入为零时无限循环，验证器仍能证明它返回时的结果和捕获字段。
[结果推导](../Svr/VC/Infer.lean)只从能到达返回的路径提取候选等式，完整证明仍覆盖所有可达分支。[独立重放](../tests/differential/programs/Captures.lean)
检查连续调用和释放。当前支持非空、按值捕获的环境。
[泛型 map_pair](../examples/getting-started/examples/map.rs) 用 `#[operation]` 声明
`FnMut(T) -> U` 的捕获布局和调用签名。操作契约选定具体的标量参数，此例为
`T = u16, U = u32`。报告明确列出证明覆盖的实例，跨包链接时同时核对类型实参、
闭包字段布局和行为。客户端只依赖操作契约。
[同一份客户端证明](../tests/differential/programs/Map.lean) 可用于两个不同实现，保留调用者的独立借用。
仅承诺 WP 时，客户端也只得到 WP。回调承诺 TWP 时能自动证明两次调用都终止。
[切片 map](../examples/proof-mode/examples/scan.rs) 把这一做法用于任意长度的 `u16` 切片。
循环不变量同时跟踪未处理和已写回的序列，以及闭包当前的捕获值。`final_value(f.0)`
将归还的捕获字段用于空间后置条件，纯等式可以帮助恢复空间断言。闭包每次保存当前元素并返回前值。
[独立检查](../tests/differential/programs/Scan.lean) 复述了整个序列关系。
[双切片 map](../examples/proof-mode/examples/map_into.rs) 从左到右遍历 `&[u16]` 只读输入，
将上一次的值放入 `&mut [u32]` 输出，完整保留输入和输出多余部分。已处理的前缀保存在
wand 中，每轮必须归还源单元和更新后的目标单元。[独立检查](../tests/differential/programs/MapInto.lean)
复述两个递归谓词，分开检查循环和闭包实现。

阶段 10 已接通[原始缓冲区](../examples/proof-mode/examples/buffer.rs)的已初始化单元访问。
`*mut T` 与 `*const T` 保留分配身份，可以复制地址。通过局部 `wrapping_add` 索引、
直接解引用、`read` 和 `write` 访问标量单元时仍需空间权限。
[独立检查](../tests/differential/programs/Buffer.lean)覆盖未初始化读取、跨越分配边界和错误来源。
[MiniVec](../examples/proof-mode/examples/mini_vec.rs) 在给定分配上验证了 `push`、`pop`、
末元素替换和组合调用。`buffer(p)` 描述整块内存、分配凭据和已初始化前缀。
[内存证明](../Svr/Logic/Memory/Buffer.lean)允许追加和覆盖，弹出后仍持有空闲后缀的字节。
[独立检查](../tests/differential/programs/MiniVec.lean)验证调用只依赖公开契约，并核对物理堆。
`with_capacity` 通过 `Layout::array` 和全局分配器建立空前缀。`MiniVec<T: Copy>` 实现
`Drop`，`destroy` 通过 `drop(b)` 使用同一个析构契约。`#[alaya::specialize(T = u16)]`
明确当前验证的标量实例，跨包调用也需要匹配这一类型。
`round_trip` 从运行时容量开始验证分配、追加、弹出与释放。和 Box 一样，证明需要
足够的分配额度，不覆盖分配失败。`grow` 借助构造函数获得新分配，
通过 `copy_nonoverlapping` 复制已初始化前缀，回收旧分配并保留元素序列。
[复制规则](../Svr/Logic/Program/Copy.lean)使用两份分配凭据证明互不重叠。
`get_mut` 在形成引用时检查元素位于已初始化前缀内。返回的 `Option<&mut u16>`
携带实际元素地址，借用期内保留整个容器的独占借用。`replace_at` 只依赖其公开契约，
证明旧值、目标写入、其余元素与容器字段的恢复。带 `Drop` 的结构体支持作用域结束、
显式销毁和原位替换。自定义析构返回后，按声明顺序递归清理字段，完成后才可安装替代值。
对 `panic=unwind` 下返回 `()`、整数、布尔值及其无析构元组、数组和结构体的函数，
`#[alaya::may_unwind]` 允许显式验证断言失败、`panic!()`、固定消息与跨函数清理路径。
`unwound()` 在后置条件中区分两种退出方式，`#[total]` 要求两条路径都终止。
`discard_checked` 在正常与异常路径上都要通过析构契约交还分配，正常路径还返回实际长度。
普通契约中读取 `result` 时验证对应路径正常返回，允许用 `&&`、`||` 短路。
空间谓词使用 `unwound()` 和 `result_or_zero()` 区分正常值和异常填充值。
`result_or_zero(result.1)` 选择一个标量字段。[独立检查](../tests/differential/programs/Correctness.lean)
对同一个窗口执行更新，正常时两个字段一起替换，异常时原值保持。
异常退出保留调用者的原目标值。程序、客户端和缓存均已升级，旧版退出标记与引用最终值可能混淆。
普通结构体和元组可嵌套多个带 `Drop` 的字段，按声明顺序销毁仍在原位的对象。
`discard_batch` 覆盖提前移动与异常退出的四种组合，并检查第三份分配保持原值。
`disconnect` 先运行 `Channel::drop` 再释放两个 `MiniVec`，正常返回和异常退出都保留无关内存。
含析构义务的返回值、引用返回时的异常路径和一般 panic 载荷仍需推进。

阶段 11 已有[并发原子规则](../Svr/Logic/Program/Concurrent.lean)。
在共享的物理堆上，Noel 的不变量封装顺序一致的单步读、写、交换和回绕加减。
[计数器](../tests/lean/SvrTest/Concurrent.lean)证明父子线程在所有调度下满足 TWP，
并保持偶数不变量。当前共享协议将唯一的栈空间凭据放入不变量。
[Rust 原子读写](../examples/getting-started/examples/atomics.rs)已接通共享重借用、
`Ordering::SeqCst` 与 `.model()` 数学观察。交换、回绕加减与并发规则共用同一个
物理更新。[独立检查](../tests/differential/programs/Atomics.lean)从公开规约导出模运算定理，
并检查有符号和无符号边界。固定字段规约在调用期间持有该单元，
不提供跨线程干扰下的值保持保证。每个调用只释放进入时分配的栈对象，
已回放两个 Rust 调用的交错返回。[双线程组合规则](../Svr/Logic/Program/Interleaving.lean)
允许任意调度，按物理指令证明不变量保持，TWP 额外要求各自的度量递减。
[读写测试](../tests/lean/SvrTest/Interleaving.lean)在两种模式下允许两次读取之间发生写入。
[并发验证条件](../Svr/VC/Interference.lean)已接入实际 Rust 函数的指令检查和借用权限回放。
`Atomics.lean` 中的 `initialized` 从空堆建立共享原子字节和两份栈预算，在所有调度下
证明两次 `increment` 执行的 TWP。每步都允许其他线程改变共享值，要求保留私有栈和共享不变量。
`withService` 在后台运行无限循环 `tick_forever`，在前台调用 `increment`。
两个线程共享同一字节，WP 允许后台持续运行。`incompatible` 证明减一会破坏偶数不变量。
循环入口、控制状态、权限和片段长度均取自实际控制流图，Lean 独立检查每条证明。
当前由 Lean 显式组合线程。每个线程支持一个共享原子参数和按值参数，尚未覆盖嵌套调用和动态分配。

| 阶段 | 工作 | 验收里程碑 |
| --- | --- | --- |
| 1 | 统一 WP/TWP 判断、接口和导出 | 默认 WP，显式 total，既有 TWP 证明可弱化 |
| 2 | 循环和递归封闭规则 | 安全发散循环无需度量，完全正确性使用良基证据 |
| 3 | 自动终止性与独立编译 | 简单函数自动获得 TWP，正确传播和撤销调用保证 |
| 4 | 语义类型 | 整数、结构体和切片具有统一的资源解释 |
| 5 | 位置类型 | 部分移动、初始化和字段恢复 |
| 6 | 生命周期扩展 | 一般类型的借用、共享和恢复 |
| 7 | 规约和规则自动化 | 同一函数混合字段、用户谓词和纯 VC |
| 8 | Box、Option、动态分配 | 真实所有权链表反转及跨包双次反转 |
| 9 | 泛型、Trait、Closure | 参数化高阶程序验证 |
| 10 | Drop、Unsafe、Unwind | MiniVec 等复杂数据结构 |
| 11 | 并发与一般程序逻辑 | 长期运行服务、共享资源和并发不变量 |

阶段 4 至 8 围绕链表案例交叉推进，提前实现案例必需的泛型支持。允许破坏性重构，同一阶段修复受影响的定理、协议、测试和文档。所有自动化都必须生成可由 Lean 独立检查的证据。工具链不得依赖具体示例名称或测试输入。

**第一项交付**是让同一份安全无限循环在默认模式下获得 WP，在 `#[total]` 下因缺少终止性证明被拒绝，同时确保含可达非法操作的循环在两种模式下都被拒绝。
