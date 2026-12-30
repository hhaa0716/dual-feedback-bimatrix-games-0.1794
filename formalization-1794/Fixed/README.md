# 0.1794 的程序、位长和执行费用

## 定理如何读

[`LengthBound`](Bundle.lean) 是本目录按长度合并程序的结论。更强的[一致生成定理](../Uniform/README.md)使用固定行主序。令 $g$ 表示两张 $m\times n$ 有理矩阵。令 $s$ 为按 [`Bit.encode`](../Bit/Input.lean) 写出的输入。先固定一个自然数系数多项式 $P$。对任意长度上限 $L$，存在一份位串 $b_L$，满足以下三点。

1. $|b_L|\le P(L)$。它在 $m,n$ 和 $g$ 之前选定。同一份位串服务于全部满足 $m,n>0$ 和 $|s|\le L$ 的博弈。
2. `Bundle.charge b_L s ≤ P(L)`。即使收益超出 $[0,1]$，费用界也成立。
3. 若两张矩阵的收益均在 $[0,1]$，从 `Bundle.execute b_L s` 的输出位串可读出有理策略 $p,y$。它们的实嵌入是概率分布。任取实混合偏离 $u,v$，有

$$
u^\mathsf{T} A y - p^\mathsf{T} A y \le 897/5000,\qquad
p^\mathsf{T} B v - p^\mathsf{T} B y \le 897/5000 .
$$

[`Solves`](Execute.lean) 显式要求两个读出器返回的每一项都等于上述策略的对应权重。`Bit.encode` 固定两个维数、公共位宽和两张表的字段顺序。符号、分子绝对值和分母均写入位串。维度和位宽用一元头部表示。给定有限类型时，输入和输出索引的枚举顺序由 `Fintype.equivFin` 固定。长度定理使用 `Fin m` 和 `Fin n`。编码单射、实际长度和[解码](../Bit/Decode.lean)均有证明。

**复杂度边界**　`LengthBound` 本身是非一致程序族结论。后续的 [`LengthUniform`](../Uniform/Bounded.lean) 改用按行排列的两个矩阵，证明一台固定图灵机能从 $1^L$ 在多项式时间内生成适用于整个长度上限的程序位串。它沿用 `Bundle.execute` 和 `Bundle.charge`。后者对下列运算计费。[完整求解机](../Tape/README.md) 采用直接生成路径，另行证明读取单个电路、求值和输出所需的实际图灵机步数界。理论时域和网格为与输入无关的巨大常量，没有运行完整理论时域。

## 整数求解如何保留原阈值

[矩阵门](MW.lean) 使用本仓库已有的[整数遗憾匹配迭代](../Feedback/ApproximateLP.lean)。每轮用正分数决定行分布，选择最小支付列，用加法更新整数分数。`MW` 是文件和定义的历史前缀。精度参数固定为 $N=10^{25}$。实际[编码求解](../OracleCost/ApproximateEncodedOracle.lean)的上下界 $U,D$ 满足 $U-D\le1/N$。令 $r=897/5000$。

- $U\le r$ 时，列策略满足成功所需的全部原始不等式。
- $U>r$ 时，行策略保证 $D>r-10^{-24}$。[`Reliable`](Reliable.lean) 只在这条失败分支放宽阈值。因而最终遗憾无需另加精度误差。

[`Bounds`](Bounds.lean) 验证了实际查询矩阵落在 $[-1,1]$。[`Weak.input`](Weak.lean) 把放宽后的对偶结论传递给共享历史、转置比较和两级反馈。[`Robust`](Robust.lean) 对每个原始列保留两个副本，用 $\lambda=10^{-19}$ 将行收益移向 $3/10$，列收益分别移向 0 和 1。两个副本共享同一条历史，评分和比较使用不同副本。Lean 验证扰动足以吸收误差并回到同一份静态证书。

[`MW`](MW.lean) 为实数上的中间引理保留了精确极小极大扩展。[`Raw`](Raw.lean) 对计费推导作归纳，在每个门上消去该扩展。[`RationalGate`](RationalGate.lean) 和 [`Compiler`](Compiler.lean) 将实际求值和费用转成有理运算与整数求解。最终的 `Code.eval` 没有实数输入或外部 LP 接口。

## 固定点与反馈历史

三角形上的两个仿射等式拆成四条线性不等式。再加三个非负约束和归一化的两条不等式，共九条约束。[`Tri`](Tri.lean) 和 [`TriCalc`](TriCalc.lean) 检查 $9^3=729$ 个有序基，用三阶行列式给出候选，再逐条核对可行性。奇异基的除法采用 Lean 的全定义约定，输出仍须满足所有约束。顶点定理保证可行时至少有一个候选通过。

[`Plan`](Plan.lean) 和 [`Trace`](Trace.lean) 在同一前缀历史上构造两层顶点查询。[`Algorithm`](Algorithm.lean) 将两个方向的安全检查、纯行、第一层和第二层顶点全部纳入固定日程。成功的固定行查询允许向全部最佳响应的均匀分布作修复。最后按确定次序选取两个遗憾都通过检验的候选。费用按完整展开的日程计算，无需为提前退出估算期望运行时间。

## 费用逐项核对

| 层次 | Lean 入口 | 计费范围 |
|---|---|---|
| 位宽 | [`Canonical`](../Bit/Canonical.lean) · [`Width`](../Bit/Width.lean) | $w$ 是分子绝对值和正分母都不超过 $2^w$ 的最小指数。约分不会增大这两个数。 |
| 有理运算 | [`School`](../Bit/School.lean) · [`Scan`](Scan.lean) | 二元运算按 $100(w_1+w_2+4)^3$ 计费。求和和最大值按固定顺序累加，每一步使用实际前缀结果的宽度。 |
| 矩阵门 | [`MWCost`](MWCost.lean) · [`OracleWidth`](OracleWidth.lean) | 所有输入、规范化、限幅、实际整数执行、未约分的策略与端点、阈值比较、标志以及输出。整数原语和复用源见[来源说明](../OracleCost/PROVENANCE.md)。 |
| 公式族 | [`Budget`](../Bit/Budget.lean) · [`Contract`](../Bit/Contract.lean) | 每个输出坐标独立求值，重复出现的子树重复计费，比较的两个分支都计费。递推多项式 `P` 由固定深度与求解器费用多项式确定。 |
| 程序 | [`Code`](Code.lean) · [`CodeTicks`](CodeTicks.lean) · [`Compiler`](Compiler.lean) | 同一程序在指定输入族上同时满足求值相等、计费相等和语法树长度界。`Code.ticks` 计算规定的费用，计算计量器自身的耗时不在其中。 |
| 读写 | [`Decode`](../Bit/Decode.lean) · [`Writer`](../Bit/Writer.lean) · [`Stream`](../Bit/Stream.lean) | 一次解码恰好读取每一个输入位。两个策略输出均有符号位、幅值和分母，逐位附加续接标志，可唯一回读。 |
| 程序表 | [`Advice`](Advice.lean) · [`Bundle`](Bundle.lean) | 计入整个表、按维度选程序时的一次额外输入解码、所选程序长度和执行费用。表有 $(L+1)^2$ 个槽位，单个程序的长度上界 $P_0(L)$ 给出表长上界 $L+1+(L+1)^2(2P_0(L)+1)$。 |

## 可复核的两条路径

[`Bit.Main`](../Bit/Main.lean) 也保留了精确 LP 的归约。`small_minimax` 使用清分母、行列式与顶点界，证明原问题和严格对偶的回答有多项式位长。[`Interface`](../Bit/Interface.lean) 的 `ioContract` 只计入通信费用。单靠该归约无法控制求解器的内部时间。

最终 [`Conclusion.lean.in`](../Kernel/Conclusion.lean.in) 使用定精度求解器。`bit_cost_1794` 给出同一算法的计费推导。`circuits_1794` 给出可执行的有理公式。`advice_1794` 给出按维度和输入长度选择的程序位串。`length_1794` 合并不同维度，位串只依赖长度上限。所有定理都从同一份 `static_1794` 出发。

## 共用位宽对长度的影响

[`dense_1794` 的长度换算](Encoding.lean) 先按两个维数的二进制长度、每个条目的符号以及既约分子和分母各自的实际二进制长度计数。若该总数至多为 $l$，则两个维数、字段总数和最大的字段位宽各自都至多为 $l$。因此原输入位串长度不超过

$$
Q(l)=3l+3+l(1+2l).
$$

使用长度上限 $Q(l)$ 对应的程序表，并把原费用多项式复合为 $P(Q(l))$，即可用无填充的输入规模控制费用。解释器仍使用原先的固定字段格式。
