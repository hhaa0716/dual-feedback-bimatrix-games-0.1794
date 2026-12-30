# 0.1794 双矩阵博弈保证的 Lean 验证

对任意非空有限双矩阵博弈，若两张收益矩阵的条目都是 $[0,1]$ 内的有理数，输出的两组有理混合策略使任一方改用任意实混合策略后的收益增量至多为 $897/5000=0.1794$。这比 $0.18$ 低 $0.0006$。结论是普通加性近似纳什均衡，未涉及良支撑近似均衡。

**数值证书已由内核验完。** [最终定理](Kernel/Conclusion.lean.in) 通过 [`Forest.Final`](Kernel/Final.lean.in) 引入 78,188 个叶盒的闭合证明。2,243 个分片覆盖全部 952 组。旧版的 39 批 `native_decide` 已从当前源码移除。对 [17 条终局声明](logs/conclusion.txt) 的检查只允许 `propext`、`Classical.choice` 和 `Quot.sound`。最终定理无需假设 `StaticHyp`、数值判定结果或外部精确 LP 求解器的时间界。

**程序生成的一致性已经证明。** [`uniform_1794`](Kernel/Conclusion.lean.in) 给出一台固定的确定性多带图灵机，对任意一元长度 $1^L$ 在多项式时间内打印程序表。另一台机器可以直接数出原始位串的长度再打印。同一份表适用于编码长度不超过 $L$ 的所有非空博弈。还有一台机器能保留输入，直接在另一条带上生成对应维数的电路。见[机器模型与量词](Uniform/README.md)。

**端到端图灵机定理已闭合。** [`tape_solver_1794`](Kernel/Conclusion.lean.in) 证明一台固定的确定性多带图灵机从规范输入位串出发，在多项式步数内输出两组策略的位串。[`tape_dense_1794`](Tape/Main.lean) 将转移次数界写成各条目实际二进制位长总规模的多项式。[定深度求值器](Tape/README.md) 覆盖变长电路的读取、精确有理数运算、整数遗憾匹配和分帧输出。最终求解机按维数直接生成并运行对应电路。证明给出机器存在性，尚未提取或实际运行理论规模的完整机器。

**English summary.** A fixed deterministic multitape Turing machine computes rational strategies with additive regret at most 897/5000 for each player against all real mixed deviations. The transition count is polynomial in the binary input size. The proof covers all 78,188 numerical leaves, circuit generation, exact evaluation and output decoding. Both [final machine theorems](Kernel/Conclusion.lean.in) are closed. The [axiom report](logs/conclusion.txt) lists only the standard Lean axioms.

| 核查目的 | 入口 |
|---|---|
| 数学推导 | [动态归约](certificate/dynamic.md) · [静态证书](certificate/static.md) · [独立交叉推导](certificate/cross.md) |
| 验证全域与算术 | [覆盖树](Stitch/CoverList.lean) · [闭盒覆盖](Stitch/Cover.lean) · [分段节点](Stitch/CoverKnots.lean) · [打包算术](Packed/README.md) · [验收条件](Kernel/Accepted.lean) |
| 核对执行与量词 | [精确查询轨迹](Stitch/GridExecution.lean) · [有理执行](Stitch/QRun.lean) · [定精度反馈](Fixed/Trace.lean) · [策略选择](Fixed/Algorithm.lean) |
| 核对位复杂度 | [证明说明](Fixed/README.md) · [解释器与费用](Fixed/Execute.lean) · [长度上限定理](Fixed/Bundle.lean) · [非填充位长](Fixed/Encoding.lean) |
| 核对一致性和机器步数 | [证明导引](Uniform/README.md) · [尺寸模板](Uniform/Generate.lean) · [确定性纸带机](Uniform/TapeMachine.lean) · [长度定理](Uniform/Bounded.lean) · [直接生成](Uniform/Main.lean) |
| 核对完整求值器与求解机 | [求值器导引](Tape/README.md) · [逐步执行](Tape/Core.lean) · [全部指令](Tape/Main.lean) · [最终定理](Kernel/Conclusion.lean.in) |
| 核对实测结果 | [工程重放](logs/modules.txt) · [分片摘要](logs/shards.txt) · [全域拼接](logs/kernel.txt) · [最终公理表](logs/conclusion.txt) |
| 复现 | [工程脚本](audit.py) · [数值分片步骤](Kernel/README.md) · [独立整数程序](Numeric/README.md) |

## 一　最容易出错的五处

### 1. 固定行检验与两层插值

记 $R=1-r,\ q=r/R,\ L=1/q$。固定行零和问题的两种权重把目标恰好表示成两个线性式的最大值。求得通过检验的列策略后，若行遗憾为 $f_1>r$，则 $f_1$ 一定是较大者。保留 $r/f_1$ 的原行策略并补入纯最佳回应，新列遗憾的上界满足

$$
\frac r{f_1}f_2+1-\frac r{f_1}\le r
\quad\Longleftrightarrow\quad
R f_1+r f_2\le r.
$$

检验失败时将极大策略按行项的系数归一化，行项总权重落在 $[r,R]$，斜率因此落在 $[q,L]$。安全行、纯格收益和上界及固定列的反馈约束可同时取得。[Game.lean](Stitch/Game.lean) 对上述步骤使用有限混合策略求和，有限矩阵极小极大二择结论由 [Minimax.lean](Stitch/Minimax.lean) 提供。

第二次对偶检验的输入必须是一级插值得到的 $u(w)$。固定一个二级三角形，记其内部点相对二级、一级、原三角形的权重为 $\ell_2,\ell_1,\ell_0$。若二级顶点在上一级的坐标为 $c_w$，一级顶点在原三角形的坐标为 $c_v$，则 $\ell_1=\sum_w\ell_{2,w}c_w$ 且 $\ell_0=\sum_v\ell_{1,v}c_v$。两次输入误差均由相邻一级的三个坐标各相差至多 $1/N$ 控制。把输入换到该点后，反馈行和斜率才能同时作仿射平均。两行各自损失至多 $2(1+2L)/N<3\cdot10^{-17}$。见 [grid_fixed_point](Stitch/Interpolation.lean)。

不动点存在性的手写步骤如下。同一细分顶点只保留一份解。相邻三角形的仿射函数在公共边两个端点一致，所以在整条边一致。两层对应三角形相互嵌套，故整个斜率映射在闭方形上连续，且以斜率界映回方形。Brouwer 定理给出实不动点。在任一含该点的二级三角形内，两个定点等式和三角形归属都是有理线性条件。非空有理多面体有有理点，定点在边界上或不唯一都不影响枚举。[GridAtlas.lean](Stitch/GridAtlas.lean) 已证明实不动点条件，[QPolicy.lean](Stitch/QPolicy.lean) 进一步证明可以选取有理坐标。


### 2. 跨区间的历史来自同一矩阵

一轮开始时的缓冲记为 $A_l^-$，结束时为 $A_l^+$。对任意固定信号 $f$ 都有
$$
 \sum_l\lambda_{s,l}A_l^- Q^{h-1}f=(Q^hf)(s).
$$
左边先抽一份旧记录，再走 $h-1$ 步。所有旧行仅指向更早记录，所以事后补全 $Q$ 不会改变在线预测。只在把参数冻结到同一值之后使用这个恒等式。顶点的实际参数仍各不相同，这一步另付 $2\Delta$ 误差。[Prediction.lean](Stitch/Prediction.lean) 和 [Evaluate.lean](Stitch/Evaluate.lean) 将该等式落实到实际缓冲、同一转移矩阵和收益测试上。

若 $Q_{s,v}>0$ 且 $v>0$，则某个正权标签记住了 $v$。向这份缓冲写入 $v$ 的唯一机会就在第 $v$ 轮。因此该标签在两轮的权重都为正，两个斜率向量相距至多 $2\Delta$。沿 $D$ 步路径得到 $2D\Delta$，不需要相邻全局轮次的斜率连续，也不要求历史只留在一个证书盒内。密度在选定起点后按这个起点的 $(A,b,z)$ 选取一次，回溯时不沿途更换。邻盒密度无需彼此连续。

冻结时先用实际预测上的 $0\le M_v-p_v\mathcal C e\le1$ 换斜率，再把两项预测收益改为冻结值。$M_v$ 始终取自实际预测。第一行额外损失至多 $2D\Delta+(1+L)(2+4D)\Delta$。第二行先用 $M(u_v)\le1$，再换斜率。包括插值在内，两项各小于 $10^{-14}$。实际的 13 个插值节点、截断和 Lipschitz 界见 [Freeze.lean](Stitch/Freeze.lean)。

### 3. 双窗口对角项和两份密度的合计

给定信号在 $[0,1]$ 内，长度为 $n$ 的平均平移 $d$ 项，端点损失至多 $d/n$。两重平均来自同一个 $Q$，因此可以交换两个指数并用较长窗口比较。非对角误差至多 $1/B$，每个外窗只对应一个等长内窗，该处用误差 $1$。所有内窗等权，于是总误差至多 $(1+A)m(1/B+1/K)$。[Windows.lean](Stitch/Windows.lean) 允许信号依赖内窗编号。

以原文从 1 开始的编号为例，收集 $\max(i,k)=j$ 时，一组为 $k=j,i\le j$，另一组为 $i=j,k<j$。第一组含对角，第二组不含。混入量取内窗的 $\vartheta_i$，所以混合信号系数恰为
$$
 \frac1K\left(\omega_j\sum_{i\le j}\vartheta_i+
              \vartheta_j\sum_{k<j}\omega_k\right)
   =[HG]_{(j-1)/K}^{j/K}.
$$
普通信号将 $\vartheta_i$ 全部取 1，得到 $[tG]$ 的端点差。时间分段网格与 $K$ 对齐，允许密度在格间跳跃，格内有连续延拓。[Matching.lean](Stitch/Matching.lean) 用区间积分验证了两条公式。

另一个风险是把两份密度各计一次单位质量。若 $w_j,w_d$ 分别为两份质量，$Y$ 为当前正列预测中去掉锚点的部分，[Slot.slot](Stitch/Slot.lean) 导出两项修正 $A(w_j-1)Y$ 和 $Aw_dY$，它们因 $w_j+w_d=1$ 恰好相消。只剩 $A\gamma k\,w_d$ 的锚点费用和一次共同的动态误差。一份质量为零时仍成立。


### 4. 初始自环和层数

这里用了一种与原稿等价、便于形式化的证明。对每个编号 $v$，逐项相减得到
$$
 \sum_l(A_l^+(v)-A_l^-(v))=\mathbf1_{\{s=v\}}-Q_{sv}.
$$
同一真实编号只插入一次。对所有真实轮次求和，利用最终缓冲非负，得到真实列和至多 1，初始列和至多 $V$。这两个界在 [History.lean](Stitch/History.lean) 中都由更新式推导。

在真实状态上记 $H_n(s,b)$ 为后续 $n$ 步内命中初始点或某个 $M_v\ge b$ 的概率。初值为 0，递推为
$$
 H_{n+1}(s,b)=Q_{s0}+\sum_{v>0}Q_{sv}
 \begin{cases}
 1,&M_v\ge b,\\
 H_n(v,b),&M_v<b.
 \end{cases}
$$
初始点一旦命中就停止，不再累加自环。换序求和，按真实列和及根列和上界归纳得
$\sum_s H_D(s,b)\le D(V+|\{v:M_v\ge b\}|)$。
若每个起点的 $H_D(s,M_s+\eta)$ 都至少为 $\eta$，就有
$\eta|E_k|\le D(V+|E_{k+1}|)$。
从空的第 $10^{11}+1$ 层递推回第 0 层，违背 $T=C_0+1$。原递推的向上取整可去掉，因为 $1/\eta$ 为整数。

于是有**同一个起点** $s$，使所有 $1\le n\le D$ 的窗口都满足 $P_n M(s)\le M_s+2\eta$。这里 $P_n$ 暂指长度为 $n$ 的平均。任一费用信号只要在邻域内的真实记录上至多为 $\epsilon$，在初始点上至多为 1，其所有这些窗口平均就至多为 $\epsilon+\eta$。该结论对费用信号作全称量化，选出 $s$ 后再确定 $j,d,z$ 和密度仍有效。具体推导见 [Counting.lean](Stitch/Counting.lean) 和 [Selection.all_windows](Stitch/Selection.lean)。

### 5. 误差与量词

对这个 $s$ 固定最佳回应列 $j$ 和它的反馈列 $d$。两份费用分别取 $-Z_e$ 及第二条约束超出右侧的量。取 $\rho=\epsilon+\eta\ge0$，可使每一尺度的八维收益都满足同一组静态约束。两条 $z$ 约束和两条总收益上界由所有记录逐点满足，平均后保持。由 [Means.lean](Stitch/Means.lean) 和 [Endgame.lean](Stitch/Endgame.lean) 得到，若全程失败，则必须有
$$
10^{-6}\le 1001(\epsilon+\eta)+A(2\eta+2\Delta)
 +(1+A)m(1/B+1/K)<2\cdot10^{-8}.
$$
这不可能。用原文的保守常数 $A\le5,m\le1,\Delta\le10^{-18}$，右侧预算约为 $1.01200706636\cdot10^{-8}$。Lean 用有理数验证严格不等式，未依赖打印出的小数。这一预算属于式 (5) 的证明，不能直接从 $r$ 再减去。


## 二　独立复算静态证书

两套核验均覆盖 $[0.218,4.6]^3\supseteq[q,1/q]^3$。两个程序共用 `mesh.txt` 和 `simplex.h`，后者仅提出乘子。主程序对参数做排列平均，支付保守截断费用。交叉程序在每段和每个斜率盒使用同一分支的多项式，从等距样本反解 Bernstein 控制系数，用整数区间运算向外取整。两者都逐项重算非负对偶乘子的支撑上界，不要求浮点单纯形达到最优。

| 检查项 | 结果 |
|---|---:|
| 初始闭盒 | 33,320 |
| 被访问节点 | 123,056 |
| 通过的叶盒 | 78,188 |
| 叶盒缺口 | 0 |
| 最大递归深度 | 8 |
| 两套程序的有序叶盒清单 | 逐行相同 |
| 交叉核验中通过的分支实例 | 80,690 |
| 对应的斜率控制点 | 968,280 |
| 时间支撑上界核验次数 | 31,953,240 |

主程序未补偿前的最大上界为
$-55331791684802170568/11016000000000000000000000$，
加上 $60/10^{12}$ 的保守费用仍小于 $-10^{-6}$。第二套程序含区间外扩的最大上界为
$-1991944500652878140448000/396576000000000000000000000000$，
约为 $-5.02285690675401\cdot10^{-6}$。最紧盒为
$[1.05,1.08]\times[1.5,1.55]\times[1.2,1.22]$。
[有理数脚本](certificate/audit_tight.py)还用 Python 分数在这一盒直接重建结果。交叉程序实际选用的乘子累计松弛系数上界小于 $0.576$，动态证明仍按 $1000$ 计。

核验对象是连续盒。每个叶盒对每个可能出现的裁剪分支延拓到整盒，分支内目标关于 $A,b,t$ 分别至多为三、二、二次。检查全部 Bernstein 控制系数才给出连续域结论。时间基积分各为 $1/3$，每个控制位置可采用不同的支撑上界，故允许收益随尺度变化。对于固定可行收益路径，目标关于 $(A,m,c,Am,Ac)$ 仿射，放宽后的六行约束在盒内统一，因而可先固定该路径，再按斜率控制点作凸组合。该顺序避免把随斜率变化的最优解当成多项式。

两套程序保留断言并使用 `-ftrapv`。主程序最大的锚点乘积可由
$12\cdot4.6\cdot10^{12}\cdot10^{12}\cdot10^8\cdot3060<2^{124}$
控制。交叉程序的斜率控制值用 $S=3.6\cdot10^{16}$ 表示，验收时绝对值至多 $10S$，时间及乘子倍率为 $K_0=3.672\cdot10^{12}$。每个乘子至多 $100K_0$，矩阵、右侧各项绝对值小于 $5S$，33 组支撑上界累加远小于有符号 128 位上限。它还会检查样点反解矩阵的整数乘积。下节的 Lean 证明将整数验收公式直接连接到静态结论，不依赖这两套 C++ 验收结果。

## 三　从分盒到有理输出的形式化链条

### 全域覆盖与数值证书

1. [`Cover.covers_outer`](Stitch/Cover.lean) 沿三轴有序网格和整数中点二分树证明每个外立方体内的实点都落在某个叶盒中。`covers` 将此结果用于 $[q,1/q]^3$，`leaves_length` 通过内核归约核对 78,188 个叶盒。[`Leaf.knots`](Stitch/CoverKnots.lean) 保证叶盒不跨越必须分段的折点。闭盒允许共边，各点只需选一个包含它的盒。
2. [整数检查器](Numeric/Check.lean) 逐项核对端点、质量、截断分支、乘子、八个残差与严格整数阈值。[`Sound`](Numeric/Sound.lean) 从成功的验算中提取每个合法索引的条件。[`Blossom`](Stitch/Blossom.lean) 和 [`IntScore.score_bound`](Stitch/IntScore.lean) 把实际整数公式、舍入误差、锚点、六行放松和支撑界转成实数不等式。C++ 单纯形只负责提出见证，浮点最优性不参与证明。
3. [`Certificates.leaf_bound`](Stitch/Certificates.lean) 对固定可行收益向量使用参数凸组合，得到整盒结论。每个斜率分支包含 $4\times3$ 个控制，每个控制可独立处理 $11\times3$ 个八维向量。`points` 在选定三元组后先选两组质量，随后对所有可行收益向量成立。
4. [`Fine.static_of_points`](Stitch/Fine.lean) 使用分段原函数端点差，将 11 段上的时间控制连接到 $K=765\cdot12\cdot10^{12}$ 个细窗口。每个二次基的非负权重在整段求和为 $1/3$。这一步直接证明算法所需的 [`Endgame.StaticHyp windows`](Stitch/Endgame.lean)，避开了早期版本中更强的积分前提 `Density.IntegralHyp`。
5. [`Grid`](Kernel/Grid.lean) 将覆盖树的顺序叶表分解为 28 行、每行 34 组。每个叶盒使用一组公共质量，全部有效分支和控制分别提交对偶见证。[`Packed.Fast.sound`](Packed/FastCheck.lean) 将内核算出的 `Fast.Checked` 推回原始整数公式的 `Accepted`。[`static_of_accepted`](Kernel/Game.lean) 经过 `Certificates.listed` 接入连续参数定理。`Forest.All` 的全称量词覆盖任意 `B` 和任意 `Cover.Leaf B` 证明。

### 动态归约与实际查询

[`Reduction.dynamic_discrete_1794`](Stitch/Reduction.lean) 排除达到时域的全失败轨迹。[`Application`](Stitch/Application.lean) 用实际支付矩阵、对偶 LP、历史和最佳回应构造归约的输入。[`Minimax`](Stitch/Minimax.lean) 通过有限维鞍点给出极小极大二择。[`Brouwer`](Stitch/Brouwer.lean)、[`Charts`](Stitch/Charts.lean) 和 [`GridAtlas`](Stitch/GridAtlas.lean) 证明方形不动点、公共边一致性、两级细分和同一顶点取值的一致性。

[`Grid.execution_1794`](Stitch/GridExecution.lean) 对实际网格的两层全部顶点检验作结论。规则在没有成功查询时选择合法的对偶解和不动点。轨迹补全到固定长度是证明工具。首次成功之前的预测仅依赖前缀，后续占位数据不改变首次成功的位置。若成功出现在第二层，同一轮第一层的所有检验均已失败。

### 有理数与位复杂度

[`Rational.projection`](Stitch/QTransfer.lean) 构造保持常数 1、保持指定有限组正性的有理线性映射。应用于一个线性系统时，只转换见证及相应松弛量。有理系数和零松弛保持精确，严格正松弛仍严格为正。[`QProject`](Stitch/QProject.lean)、[`QLP`](Stitch/QLP.lean) 处理安全检验、失败对偶和成功修复。[`QGrid`](Stitch/QGrid.lean) 与 [`QPolicy`](Stitch/QPolicy.lean) 保证可在同一个三角形上获得有理不动点。

[`QHistory`](Stitch/QHistory.lean) 仅假定锚点、标签和此前所有记录有理。[`QRun`](Stitch/QRun.lean) 按时间归纳，构造有理执行并证明时域内有可修复的查询。[`RationalGame`](Stitch/RationalGame.lean) 显式给出以 `ℚ` 为权重类型的两份策略，对手允许任意实混合偏离。

精确的有理执行给出第一条正确性证明。为了把求解器本身也纳入费用界，[定精度版本](Fixed/README.md) 使用整数遗憾匹配与三变量精确可行性检验。它在失败时允许对偶阈值损失 $10^{-24}$，成功时仍须满足原阈值。对共享历史的扰动引理将误差吸收到已核验的静态条件里。算法在两个方向上都展开到同一固定时域，最后选取通过两项实际遗憾检验的候选。此证明覆盖全部候选、全部求解费用、程序串及输入输出。原手写推导的第 8 节讨论的是精确 LP 路线。

## 四　从源码重建终局定理

使用 Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、Python 3.9 或以上和支持 `__int128` 的 GCC。以下命令从含 `lakefile.toml` 的目录运行。建议在项目外使用两个新的空目录，并预留数十 GB 空间。内存较少时可把并发度 `-j` 降到 1。

~~~sh
lake update
lake exe cache get
python -B audit.py --out ../core-1794 -j 2
python -B Kernel/replay.py --out ../forest-1794 --mode fast --game --size 40 --group-from 5001 --table-from 10001 --join-rows --build ../core-1794 -j 4
python -B audit.py --out ../core-1794 --forest ../forest-1794 --link-only
~~~

1. `audit.py` 编译所有维护中的普通模块并调用 `leanchecker` 重放声明。`--base` 只供复用可信的 `Stitch`、`Numeric`、`Feedback` 和 `OracleCost` 构建。独立复核时按上面的命令从空目录开始。
2. `Kernel/replay.py` 从覆盖树导出盒表，调用 C++ 程序产生候选见证。Lean 为每个分片生成可核对的证明，再合并成 `Forest.All` 和 `Forest.Final`。每个分片在编译时都由内核验算。`--replay` 可为每个生成模块另外调用一次 `leanchecker`。本次额外重放了[抽查分片](Kernel/README.md)。程序的布尔输出、散列和浮点计算都不能替代证明。
3. `--link-only` 编译 `Forest.Conclusion` 并检查 17 条声明的传递公理。`evaluator_1794` 提供 `tape_solver_of_evaluator_1794` 的前提，得出无外部假设的 `tape_solver_1794` 和 `tape_dense_1794`。`execution_1794` 和 `rational_1794` 保留精确反馈路线的结论。生成文件保存在本地构建目录中。

已有依赖缓存时可为两个 Python 脚本指定 `--bin PATH_TO_LEAN_BIN --packages PATH_TO_LAKE_PACKAGES`。核验中断后可使用自己的构建目录续跑。第三方提供的缓存不属于独立验证。早期的 `replay.py` 仍可单独重放原来的 67 个基础模块。

以下命令提供独立复算。`Numeric/leaf.py` 用 `decide +kernel` 检查两类截断和最紧仿射盒。

~~~sh
python -B Numeric/run.py -j 4
python -B Numeric/leaf.py 771 48258 73691 -j 2
python -B certificate/verify_all.py --serial
python -B certificate/compare.py
~~~

[整数程序记录](Numeric/result.txt)包括损坏见证的拒绝测试。[主程序串行记录](logs/serial.txt)、[交叉检查记录](logs/compare.txt)和[交叉程序串行记录](logs/cross-serial.txt)便于复核不同算法的上界和叶盒清单。`SHA256SUMS.txt` 记录分发文件的摘要。研究起点见[原仓库](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794)和 [Atashbar 的固定行检验](https://github.com/tatashbar/beyond-019-toward-018-bimatrix-nash-approximation/blob/2873d7827cdd7d2d29a293ade9033b2730420497/paper/beyond_019_toward_018.tex#L287-L406)。
