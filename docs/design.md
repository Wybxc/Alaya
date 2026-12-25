# 从输入到证据

1. 使用者选择 Signature 与 Interpretation。签名登记类型构造器元数和常量类型模式。解释决定数学对象。类型正确本身无法区分同型的加法与乘法。
2. Raw 只记录 de Bruijn 索引、稳定 ID、显式类型实参和绑定类型。let 降为应用与抽象。check 恢复上下文索引，并检查一次擦除往返。这个额外遍历换来成功结果直接携带忠实性证据。
3. denote 以类型参数环境 η 和局部环境 ρ 为参数。常量实例化通过 Ty.interp_inst 对齐类型。tabulate 统一有限向量的表示，让具体例子的转换可以在内核中归约。
4. native% 通过已登记的原生名字生成候选项。reify% 处理受限的 Lean 闭项。两者都不能为自己新增证明规则。replay 只接受库中唯一匹配的闭定理 ID，逐项核对目标。参数化定理由 Fact.proof 显式实例化。
5. 共享类型表时，restrict 让旧模块只看到原来的声明。promote 保留原始语法与指称。扩充类型表时，Embedding 还需迁移类型构造器，Compatible 要求解释相容。后一条路径的一般保持定理仍有洞。

## 可选文件工具

核心入口不导入 Tools.Wire。JSON 是本次实验的适配器。文档为三元数组，依次保存版本、类型参数数目和原始项。文件不能指定任意 Lean 实现，也不能增加公理。

```sh
lake exe alaya emit even
lake exe alaya check fixtures/assoc.json
lake exe alaya normalize fixtures/binders.json
lake exe alaya check fixtures/bad-map.json
```

最后一项应返回退出码 1，报告期望 List Nat、得到 List Bool。check 只做类型检查。normalize 仅做 β 归约，最多 256 步，不展开库常量。输入深度上限为项 512 层、类型 256 层。版本标识和文件格式均未冻结。

示例恒等函数的编码为 `["alaya/1",0,["lam",["con","Nat",[]],["var",0]]]`。完整样本见 [fixtures](../fixtures/)。
