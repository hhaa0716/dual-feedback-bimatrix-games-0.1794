# 双矩阵博弈的 0.1794 近似纳什均衡

*Computing a 0.1794-Approximate Nash Equilibrium in Bimatrix Games*

## 最新进展 · Research update

**0.17765 的计算机辅助证明工作稿**已完成四维参数域的整数核验。对反馈列再检验一次，得到一个由所有历史来源共享的斜率。核验器覆盖了 2,641,323 个叶盒，最紧的叶盒也通过了有理数复算。新版尚未用 Lean 形式化，主论文和 Lean 定理仍对应 **0.1794**。

**0.17765** is the bound in a new computer-assisted proof draft. Retesting the feedback column gives a single slope shared across all histories. The integer checker covered all 2,641,323 leaves of the four-dimensional domain. The main paper and Lean theorem remain at **0.1794**.

[研究概览 · Overview](research/0.17765/README.md) · [中文证明 · Proof in Chinese](research/0.17765/proof.md) · [全域核验记录 · Full run](research/0.17765/general/result.log) · [复现 · Reproduce](REPRODUCING.md#research-17765)

**本项目尚未突破 0.17。** [0.16999 的部分覆盖](research/0.17765/frontier/README.md)和 [a 接近 1 的核心区域分析](research/0.17765/corejoint/FOCUS.md)记录了现有约束的局限。The partial results at 0.16999 do not establish a general guarantee below 0.17.

## 主论文 0.1794 · Main paper

| 版本 · Edition | 阅读 · Read | 源码 · Source |
|---|---|---|
| 中文 · 两次对偶反馈与共享历史 | **[中文 PDF](paper-0.1794/Bimatrix-0.1794-ZH.pdf)** | [中文 LaTeX](paper-0.1794/Bimatrix-0.1794-ZH.tex) |
| English · Two rounds of dual feedback on a shared history | **[English PDF](paper-0.1794/Bimatrix-0.1794-EN.pdf)** | [English LaTeX](paper-0.1794/Bimatrix-0.1794-EN.tex) |

两版各 13 页。第 1–8 页给出算法与主定理证明，第 9–13 页说明数值证书、位复杂度和 Lean 验证。两版的公式编号和页码一致。

[编译论文 · Build the papers](REPRODUCING.md#main-paper) · [证明与复现](formalization-1794/README.md) · [终局定理](formalization-1794/Kernel/Conclusion.lean.in) · [图灵机证明](formalization-1794/Tape/README.md) · [公理与重放记录](formalization-1794/logs/conclusion.txt) · [English summary](#english-summary)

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

The [main paper](paper-0.1794/Bimatrix-0.1794-EN.pdf) develops the shared-history argument on pages 1–8. Appendices A–E cover the numerical certificate, bit complexity and Lean proof. The [English source](paper-0.1794/Bimatrix-0.1794-EN.tex) is a standalone XeLaTeX file.

One fixed deterministic multitape Turing machine computes a pair of rational mixed strategies for every finite, nonempty bimatrix game with rational payoffs in $[0,1]$. Each player's additive regret against arbitrary real mixed deviations is at most $897/5000=0.1794$. The transition count is polynomial in the binary input size. The machine uses the [specified row-major encoding](formalization-1794/Uniform/Input.lean).

The [Lean proof](formalization-1794/Kernel/Conclusion.lean.in) links a kernel-checked cover of 78,188 leaves to the feedback algorithm, a uniform circuit generator and a bit-level evaluator. The [final audit](formalization-1794/logs/conclusion.txt) reports only `propext`, `Classical.choice` and `Quot.sound`. The theorem establishes existence at a fixed approximation threshold. The construction has extremely large constants, and the full machine has not been extracted or benchmarked.

## 历史版本 0.19835 · Previous paper

[0.19835 论文介绍与实验](RESULT-0.19835.md) · [历史版本复现 · Reproduction](REPRODUCING.md#paper-19835)

| 版本 · Edition | 阅读 · Read | 源码 · Source |
|---|---|---|
| 中文 0.19835 | [历史版 PDF](paper.pdf) | [中文 LaTeX 源码目录](paper/) |
| English 0.19835 | [Archived PDF](paper-en.pdf) | [English LaTeX sources](paper-en/) |

为保留既有引用，根目录的 `paper.pdf` 和 `paper-en.pdf` 仍对应 0.19835。The original paths are preserved for citations to the 0.19835 paper.

## 来源与归属 · Attribution

项目使用 AI 辅助研究、编程和形式化验证。详见[来源与归属](SOURCES.md)、主论文附录 E 和[历史版贡献说明](RESULT-0.19835.md)。
