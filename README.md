# 一般双矩阵博弈的 0.1794 近似纳什均衡

*Computing a 0.1794-Approximate Nash Equilibrium in General Bimatrix Games in Polynomial Time*

[证明与复现](formalization-1794/README.md) · [终局定理](formalization-1794/Kernel/Conclusion.lean.in) · [图灵机证明](formalization-1794/Tape/README.md) · [公理与重放记录](formalization-1794/logs/conclusion.txt) · [English summary](#english-summary)

## 主结果

存在一台**固定的确定性多带图灵机**，对任意两张大小为 $m\times n$ 的有理收益矩阵 $A,B$，只要 $m,n\ge 1$ 且所有条目属于 $[0,1]$，就能在多项式时间内输出有理混合策略 $p,q$。即使允许任意实混合策略 $u,v$ 作为单方偏离，也有

$$
u^\mathsf{T}Aq-p^\mathsf{T}Aq\le \frac{897}{5000},
\qquad
p^\mathsf{T}Bv-p^\mathsf{T}Bq\le \frac{897}{5000}.
$$

这里 $897/5000=0.1794$，比 $0.18$ 低 $0.0006$。这个界控制双方各自的加性遗憾。它不要求策略支撑中的每个纯动作都满足同样的误差界。

[`tape_solver_1794`](formalization-1794/Kernel/Conclusion.lean.in) 将输入位串、程序生成、求值、策略输出和遗憾保证连成一个 Lean 定理。[`tape_dense_1794`](formalization-1794/Tape/Main.lean) 进一步用维数及各条目实际二进制位长之和控制机器的转移步数。两个终局声明都没有外部证书、求解器或运行时间假设。

| 核查内容 | 证明入口 |
|---|---|
| 双层对偶反馈、插值和跨区间历史 | [数学推导](formalization-1794/README.md) · [动态归约](formalization-1794/certificate/dynamic.md) |
| 连续参数域 | [静态不等式](formalization-1794/certificate/static.md) · [全部 78,188 个叶盒](formalization-1794/logs/shards.txt) · [内核汇总](formalization-1794/logs/kernel.txt) |
| 一致生成和实际执行 | [按维数生成电路](formalization-1794/Uniform/Direct.lean) · [有理电路求值器](formalization-1794/Tape/Main.lean) · [有限控制与纸带语义](formalization-1794/Uniform/TapeMachine.lean) |
| 机器输出与用户可核查的定理 | [解码与两项遗憾界](formalization-1794/Uniform/Output.lean) · [声明重放](formalization-1794/logs/modules.txt) · [终局公理检查](formalization-1794/logs/conclusion.txt) |

**验证范围**　机器读取明确规定的按行编码。阈值固定，证明给出一台机器及多项式上界的存在性。网格、时域和精度常数极大，未提取或运行完整求解机。仓库中的数值核验程序用于复核证明。完整重建请从 [Lean 工程说明](formalization-1794/README.md) 开始。

## English summary

One fixed deterministic multitape Turing machine computes a pair of rational mixed strategies for every finite, nonempty bimatrix game with rational payoffs in $[0,1]$. Each player's additive regret against arbitrary real mixed deviations is at most $897/5000=0.1794$. The transition count is polynomial in the binary input size. The machine uses the [specified row-major encoding](formalization-1794/Uniform/Input.lean).

The [Lean proof](formalization-1794/Kernel/Conclusion.lean.in) links a kernel-checked cover of 78,188 leaves to the feedback algorithm, a uniform circuit generator and a bit-level evaluator. The [final audit](formalization-1794/logs/conclusion.txt) reports only `propext`, `Classical.choice` and `Quot.sound`. The theorem establishes existence at a fixed approximation threshold. The construction has extremely large constants, and the full machine has not been extracted or benchmarked.

## 早期论文与归属 · Earlier papers and attribution

[0.19835 版介绍与实验](RESULT-0.19835.md) · [中文论文 PDF](paper.pdf) · [English paper PDF](paper-en.pdf) · [早期版本复现](REPRODUCING.md) · [来源与归属](SOURCES.md)

两份 PDF 记录早期的 0.19835 结果。0.1794 的主结果以 [`formalization-1794/`](formalization-1794/) 中的证明和记录为准。项目使用 AI 辅助研究、编程和形式化验证，早期论文的贡献声明保留在[原版介绍](RESULT-0.19835.md)中。
