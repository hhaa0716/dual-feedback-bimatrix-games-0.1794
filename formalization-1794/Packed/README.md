# 逐盒整数证明的打包计算

本目录给出两条从整数计算到 [`Kernel.Accepted`](../Kernel/Accepted.lean) 的充分性证明。每个叶盒共用一份 44 项质量向量。对于该盒的**每个**活跃斜率控制，允许分别提供 33 个时间控制上的对偶乘子。每个斜率控制都必须通过 [`calcControl`](../Numeric/Formula.lean) 的严格阈值检验。叶盒覆盖及拼接由 [Kernel](../Kernel/README.md) 处理。

## 一个整数表示 33 个时间控制

取 $B=2^{128}$，$H=2^{127}$。对 11 个区间上的三个时间控制，按下式编码有符号整数向量。

$$
E(x)=\sum_{i=0}^{10}\sum_{k=0}^{2} x_{ik} B^{3i+k}.
$$

- [Read.lean](Read.lean) 证明掩码检查通过后，每个乘子的每一位段都是 $[0,2^{45})$ 中的整数，且解码后重编可恢复原整数。
- [Bounds.lean](Bounds.lean) 证明以上乘子满足原有对偶约束。原目标的八个残差均在 $[-H,H)$，每个时间控制给出的上界至多为 $2^{120}$。
- [Positive.lean](Positive.lean) 证明对每个残差加 $H$ 后，其最高位能判别原残差的符号。位运算同时取出 33 个正部，结果恰为 $E(\max(0,x))$。
- [Linear.lean](Linear.lean) 证明线性运算与编码相容。求和时用 $E(x)\bmod(B-1)$，因 $B\equiv 1\pmod{B-1}$ 且 $33\cdot 2^{120}<B-1$，这个余数总能上界各项之和。和为负数时只需单向不等式。原阈值严格小于的条件因此仍然成立。
- [Check.lean](Check.lean) 中的 `accepted` 将上述证明与 [Weave.lean](Weave.lean) 的时间顺序对应关系合并，得到验收命题。

## 快速路径

[`Fast.sound`](FastCheck.lean) 把 [`Fast.Checked`](FastTest.lean) 推到同一验收命题。逐叶计算只需要轻量模块，Mathlib 用于一次性建立这些公式的正确性。

| 模块 | 由 Lean 核对的事实 |
| --- | --- |
| [FastBlossom](FastBlossom.lean) | 合并相同的端点选择后，参数仍等于原 12 项计算的结果。 |
| [FastCost](FastCost.lean) | [FastWeights](FastWeights.lean) 中的固定矩阵给出正确的时间系数。 |
| [FastBounds](FastBounds.lean) | 质量约束推出全部时间系数的界。 |
| [FastFormula](FastFormula.lean) | 在经过检查的非负性条件下，自然数公式与有符号打包公式相等。 |
| [FastGroup](FastGroup.lean) | 直接读取 44 个自然数字段的公式对应原始整数数组。 |
| [FastTable](FastTable.lean) | 当两个斜率区间相同、仅 $z$ 区间变化时，可以共用斜率参数表。依赖 $z$ 的量仍在每盒重新计算。 |

[`tablegen.py`](tablegen.py) 为同一分片内相同的四个斜率端点只生成一份候选参数表。参数表与 `make` 的相等性由 `decide +kernel` 证明。乘子按六个整数流编码，`wideSix%` 将 UTF-8 文本展开为普通自然数。字符 `}` 表示零，`~` 结束一个打包整数，非零值由三个 15 位数码给出。

生成器和展开器只提出见证。Lean 对展开所得的整数重新检查掩码、质量、全部活跃控制及阈值。证明的结论是有一组满足数学约束的见证，不涉及原始文件编码的唯一性或生成器实现的正确性。
