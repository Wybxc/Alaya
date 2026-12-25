# Alaya 与 MirrorCore

## 最接近的研究路线

Alaya 的对象语言是开放签名上的简单类型 λ 演算，声明使用前束多态。可用 **rank-1 polymorphic higher-order logic** 检索语言层的工作。TH1 给出了这类逻辑的一种交换语法。Alaya 的 Prop 直接解释为 Lean Prop，未实现 TH1 兼容性，也没有预设经典 HOL 的全部公理。[TH1 原论文](https://ceur-ws.org/Vol-1635/paper-05.pdf)

把上下文与结果类型放入项的索引，通常称为 **intrinsically typed and scoped syntax**。绑定下的重命名、替换和语义证明是已被系统研究过的设计。[Allais 等人的通用框架](https://arxiv.org/abs/2001.11001)

把 AST 作为可操作数据称为深嵌入，直接使用宿主函数与命题属于浅嵌入。Myreen 研究了两种嵌入之间的带证明转换。Alaya 以指称语义为基准，逐个检查生成结果，方法上也接近 translation validation。[Myreen](https://www.cl.cam.ac.uk/~mom22/itp12-embeddings.pdf) · [Pnueli 等](https://weizmann.elsevierpure.com/en/publications/translation-validation-2/)

## 从 MirrorCore 学什么

[MirrorCore 仓库](https://github.com/gmalecha/mirror-core) 有 Lambda 和 Rtac 两个主要组件。下表是按依赖拆出的阅读顺序，比较依据为公开源码和 [Malecha 与 Bengtson，ESOP 2016，§4–6](https://researcher.itu.dk/ws/files/81631209/rtac_esop16.pdf)。

| 职责 | MirrorCore 的选择 | Alaya 的对应选择 |
| --- | --- | --- |
| 领域接口 | [RSym、RSymOk](https://github.com/gmalecha/mirror-core/blob/master/theories/SymI.v) 区分操作、解释和比较正确性 | 语法签名与 Interpretation 分离。Entry 绑定实现，Fact 单独保存定理。稳定 ID 与显示名分开 |
| 对象语言 | [ExprCore](https://github.com/gmalecha/mirror-core/blob/master/theories/Lambda/ExprCore.v) 区分普通变量与合一变量。病项允许存在，解释可能失败 | Raw 允许病项，检查后 Term 按类型和作用域索引，denote 全定义。求解洞留给 Pattern |
| 绑定 | [ExprLift](https://github.com/gmalecha/mirror-core/blob/master/theories/Lambda/ExprLift.v) 的降级可能失败，[ExprSubst](https://github.com/gmalecha/mirror-core/blob/master/theories/Lambda/ExprSubst.v) 跟踪绑定深度 | 部分重命名可删除未使用的变量。匹配时拒绝逃逸的局部变量，重新填入解必须重建原项 |
| 多态 | 论文在后续工作中讨论一等类型构造器与多态 | 显式类型实参和声明层类型变量。map 有两个参数，结合律只登记一次。没有一般依赖类型 |
| 证明状态 | [Core](https://github.com/gmalecha/mirror-core/blob/master/theories/RTac/Core.v) 表示全称、存在、假设、合取、原子和已解目标 | [Strategy](../Alaya/Strategy.lean) 仅有原子与并列义务。每个叶子必须提供针对固定目标的证据 |
| 组合 | [FIRST](https://github.com/gmalecha/mirror-core/blob/master/theories/RTac/First.v) 和 [THEN](https://github.com/gmalecha/mirror-core/blob/master/theories/RTac/Then.v) 有组合可靠性定理 | first 选择首个候选，allGoals 遍历并列目标，检查器独立重放。没有通用合一、连续变换或完整 Rtac |

### 为什么 Rtac 需要 Goal

设 APPLY 用一个引理把主目标变成两个共享未知量的前提。第一支确定的解必须传给第二支，局部变量不能逃出它们的绑定。仅用一列无上下文的命题，无法直接表达这组约束。Rtac 用 goalD 解释剩余任务，策略返回失败、已解或带新代换的剩余目标。THEN 只在最后一种情况下继续。于是先后两步的可靠性可以组合，整个过程都留在反射语言里。

这种需求来自策略组合。独立的 Logic IR 可以只用 Term 和 denote。Alaya 把策略作为可选模块，当前的 both 表示两份检查义务，未假定任意名为 And 的对象符号都具有逻辑合取语义。

## 长期定位

可验证策略已有强先例。Meta-F* 也讨论了验证语言内的元编程与元程序验证。Candle 处理的是证明器实现的端到端保证，覆盖面又不同。[Meta-F*](https://arxiv.org/abs/1803.06547) · [Candle](https://cakeml.org/candle/)

值得验证的研究问题是，同一个常规程序能否先为个案生成证据，再用自身的程序正确性定理减少后续证明工作。建议固定工具实现、输入、输出和目标，比较逐次重写证书与运行证据加通用定理两条路径。撤掉通用定理、替换实现或输出、修改合约后重放旧证书，应逐项观察拒绝点。测量证书大小、检查时间、增量重建量及新增假设。M0 提供独立逻辑端点。跨语言的实现身份、运行联系和性能优劣仍需实验。
