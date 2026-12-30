# 0.1794 的多带图灵机求解定理

最终声明在 [`Kernel/Conclusion.lean.in`](../Kernel/Conclusion.lean.in)。构建脚本把它写成 `Forest.Conclusion`，并导入完整的数值覆盖证明。命名空间为 `Stitch.Kernel.Replay`。

~~~lean
theorem evaluator_1794 : ∀ d, Uniform.Evaluator d :=
  Tape.evaluator

theorem tape_solver_1794 : Uniform.TapeSolver :=
  tape_solver_of_evaluator_1794 evaluator_1794

theorem tape_dense_1794 : Tape.DenseSolver :=
  Tape.dense_solver tape_solver_1794
~~~

`tape_solver_1794` 和 `tape_dense_1794` 均无外部前提。保留 `tape_solver_of_evaluator_1794` 可以单独核查机器连接步骤。其求值器前提由第一条声明直接提供。上游的博弈论前提由 [`static_1794`](../Kernel/Final.lean.in) 提供。

## 机器接收什么，保证什么

固定一台机器，再给定任意非空尺寸 $m,n$ 和两张同尺寸有理矩阵。输入带为 [`canonical`](../Uniform/Input.lean) 规定的位串。按一元头部依次给出行数、列数和公共位宽，随后先 A 后 B，按行排列。每个条目包含符号、分子绝对值和分母。两个数值字段的低位在前。机器没有其他输入，所有工作带初始为空。

[`TapeSolver`](../Uniform/Bridge.lean) 要求机器在多项式步数内停机，除指定输出带外各带为空。输出是按行策略、列策略排列的带分帧有理数。对 $[0,1]$ 内的收益，[`Solved`](../Uniform/Output.lean) 要求读出的每个坐标等于概率分布的对应权重，并对任意实混合偏离给出双方分别至多 $897/5000$ 的加性遗憾。量词只覆盖规范博弈输入。对规范编码中超出收益范围的有理数，时间界仍成立。

[`DenseSolver`](Main.lean) 把同一机器的时间界换算到未填充的二进制规模 $D$。这个数包括维数的二进制位数、每个条目的符号，以及各自分子绝对值和分母的二进制位数。由 [`canonical_padding`](../Uniform/Input.lean) 得到

$$
|s|\le 3D+3+D(1+2D).
$$

把转移步数多项式与右侧多项式复合即可。输入带仍按规范格式提供，并未额外假设一个免费转换器。

## 怎样从程序变成机器

| 环节 | 需要核查的不变量 | 代码 |
|---|---|---|
| 生成 | 双参数模板只依赖维数。读完头部后，原博弈和对应电路分别在两条带上 | [模板正确性](../Uniform/Generate.lean) · [直接生成](../Uniform/Direct.lean) |
| 解析 | 读出一棵树的有理值后，剩余串恰好等于附加在树后的任意后缀 | [规范](Spec.lean) · [指令分派](Tag.lean) · [向量与矩阵](Vector.lean) |
| 算术 | 符号和两个二进制数值字段统一表示既约有理数，执行精确比较和算术 | [二进制运算](Nat.lean) · [整数](Int.lean) · [约分](RatFrac.lean) · [有理数](RatOps.lean) |
| 矩阵指令 | 逐项计算的平均策略和标志位与原求值语义一致 | [语义等式](GateValue.lean) · [轨迹](GateState.lean) · [矩阵求值](Gate.lean) |
| 输出 | 两个变长公式向量分别生成两组坐标。输出与 `Circuit.execute` 逐位相等 | [输入](Input.lean) · [分帧输出](Output.lean) · [两栈运行](Close.lean) |
| 实际步数 | 统一的有限控制和有限字母表，写入、移动、循环、交接、清理均计时 | [编译](Compile.lean) · [重编号与连接](../Uniform/Bridge.lean) · [双向无限纸带](../Uniform/TapeMachine.lean) |

`Prog` 只有位串基本操作、配对与拆对、复合、按首位分支和计数循环。[`Run`](Core.lean) 逐条给出操作语义。[`compile_clean`](Compile.lean) 对每个固定程序产生一份固定的布尔栈程序及常数 $B$，把预算 $n$ 转为最多 $B(n+1)$ 个栈步骤。每个栈步骤至多使用两次纸带转移。转移函数只读有限控制状态和当前各读头下的符号，每次至多在一条带上写一个符号并移动一格。字母表为 0、1 和空白，停机状态没有后继。

### 三个容易遗漏的时间界

1. **循环状态也必须小。** [`P.iter`](Iter.lean) 对每个中间状态的位长要求共同的多项式上界。这样才能把一次迭代的多项式时间代回原始输入规模。二进制数转换成一元计数器时需要另证数值本身有多项式界。[欧几里得算法](NatGcd.lean) 用每两轮至少减半的估计限制轮数。
2. **深度固定，长度和扇入可变。** [`reader`](Main.lean) 对深度归纳。向量读取过程中只记录未消费的后缀，求和时另证所有部分和的位长界。由 [`eval_clean`](Close.lean)，固定深度后，同一个求值程序对所有尺寸和所有该深度以内的合法电路都适用。其步数上界只依赖输入与程序的总位长。`Uniform.Evaluator` 允许额外的计费项，使用单调性即可得到这个较弱的接口。
3. **矩阵指令要实际计算。** 对 $m$ 行指令，固定 $K=6\cdot 10^{25}$，迭代 $mK^2$ 轮。程序计算整数分数、最小支付列、状态更新及行列平均量，平手时取最小下标。[`gate_eq`](GateValue.lean) 将该实现与原算法的输出联系起来。矩阵指令没有调用外部 LP 求解器，也无需按原缓存实现逐条复制中间操作。

求解机使用直接按维数打印电路的路径。旧的按长度生成整张程序表的定理保持有效。这里不需要运行整个程序表解释器。固定阈值下的网格与时域可能大到无法实跑，因此证明的产物是存在性定理及其内核可检查的证明。

## 复核

在工程根目录装好固定的 Lean 和 Mathlib 后，先用下面的命令检查全部求值器模块及其依赖。

~~~sh
python -B audit.py --out ../eval-check --only Tape.Main -j 2
~~~

这一步可以单独检查 `Tape.evaluator`。要核验无前提的求解机定理，按[工程主说明](../README.md)完成所有普通模块、数值分片和终局连接。核查时可以从[最终报告](../logs/conclusion.txt)直接查看输入输出定义、转移函数和终局公理表。[各模块记录](../logs/modules.txt)给出源文件摘要及独立重放清单。
