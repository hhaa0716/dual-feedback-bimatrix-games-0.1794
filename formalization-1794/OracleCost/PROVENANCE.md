# 定精度矩阵博弈求解器的来源与复核

本目录和 [`Feedback/`](../Feedback/) 中下列 27 个 Lean 源文件是 [`OracleCost.ApproximateOracleContract`](ApproximateOracleContract.lean) 和 [`OracleCost.ApproximateEncodedWidth`](ApproximateEncodedWidth.lean) 在本仓库内的完整导入闭包，逐字节取自 [`6b4f21bde246bf69a593820526c0687d8b2c5c31`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/commit/6b4f21bde246bf69a593820526c0687d8b2c5c31)。其中 10 个文件来自 [`formalization/Feedback/`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/tree/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback)，17 个文件来自 [`oracle-cost/OracleCost/`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/tree/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost)。保留原始导入路径和命名空间，使用 Lean `v4.33.1` 及 mathlib [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)。

## 定理的适用范围

`Feedback.ApproximateOracleContract.fixed_precision` 先固定正整数 $N$，再给出与输入无关的多项式 $Q_N$。输入为非空有理矩阵，条目位于 $[-1,1]$，两个维数至多为 $L$，规范分数的分子绝对值和分母均至多为 $2^L$。一次确定性整数执行返回双方策略和上下界，保证上下界之差至多为 $1/N$，且所计费用至多为 $Q_N(L)$。

[原语费用](../Feedback/ApproximatePrimitives.lean) 取两个操作数有符号位宽的较大值，加减和比较等按该位宽计费，乘除法按其平方计费。该定理只覆盖[求解器](ApproximateEncodedOracle.lean)内部计费的整数指令，不含外层算法、数据结构管理或实际机器运行时间。具体实现及适用边界见[上游说明](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/README.zh-CN.md)。

## 复核

27 个源文件均通过 `-DwarningAsError=true` 编译。按声明所在模块收集上述导入闭包，未发现新增公理。用 `Lean.collectAxioms` 逐一检查 1061 条声明记录，包含定义及私有声明。共有 1,060 个不同的声明名，`Feedback.ApproximateCache.prices.eq_1` 在两个模块中各有一条记录。依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。从此工程根目录运行下列命令可查看入口定理自带的 `#print axioms` 结果。

```sh
lake build OracleCost.ApproximateOracleContract OracleCost.ApproximateEncodedWidth
lake env lean -DwarningAsError=true OracleCost/ApproximateOracleContract.lean
```

```text
'Feedback.ApproximateOracleContract.fixed_precision' depends on axioms: [propext, Classical.choice, Quot.sound]
```

另外，`leanchecker` 已从各文件的导入环境逐一重放这 27 个模块和本工程的 [`Fixed.OracleWidth`](../Fixed/OracleWidth.lean)。后者把求解器内部的整数费用、未约分的分子分母和外层公式所用的有理数位长统一到同一多项式上。以下命令复核这 28 个模块。

```sh
lake build Fixed.OracleWidth
lake env leanchecker -v Feedback OracleCost Fixed.OracleWidth
```

<details>
<summary>复现完整导入闭包的公理检查</summary>

本次使用了[上游检查器](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/CheckAxioms.lean)的扩展版本。先执行上面的构建命令，再将以下代码保存为 `CheckOracle.lean`，运行 `lake env lean -DwarningAsError=true CheckOracle.lean`。

```lean
import OracleCost.ApproximateOracleContract
import OracleCost.ApproximateEncodedWidth
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Select imported declarations by their defining module so that changing
the namespace of a result cannot remove it from this audit. -/
run_cmd do
  let env ← getEnv
  let mut declarations : Nat := 0
  let mut modules : Nat := 0
  let mut projectNames : List Name := []
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if ((`Feedback).isPrefixOf modName || (`OracleCost).isPrefixOf modName) then
      modules := modules + 1
      logInfo m!"Imported {modName}"
      for name in data.constNames, info in data.constants do
        declarations := declarations + 1
        if name ∈ projectNames then
          logInfo m!"Duplicate record for {name} from {modName}"
        projectNames := name :: projectNames
        if info matches .axiomInfo _ then
          throwError m!"Project module {modName} declared axiom {name}"
  unless modules == 27 do
    throwError m!"Unexpected module count {modules}"
  logInfo m!"Checked {declarations} local declaration records for new axioms."
  if projectNames.isEmpty then
    throwError "No project declarations found"
  for name in projectNames.mergeSort Name.quickLt do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"{name} uses unapproved axioms: {unexpected}"
    logInfo m!"{name} | {axioms}"
  logInfo m!"Checked {projectNames.length} declarations including definitions and private declarations."

#print axioms Feedback.ApproximateOracleContract.fixed_precision
```

</details>

## 文件对应关系

下表路径相对于此 Lean 工程根目录，点击可查看固定提交中的源文件。SHA-256 按原始文件字节计算。

| 本地相对路径 | SHA-256 |
|---|---|
| [`Feedback/ApproximateCache.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateCache.lean) | `8e296ba87ce438055479a196904330fc159bc36453c1a18206bbda08765b8cc0` |
| [`Feedback/ApproximateCachedSolve.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateCachedSolve.lean) | `a0e6418affd4f273cc1645a8a15abdd04ef9a2e33493228396658a104cf6a4ec` |
| [`Feedback/ApproximateDigitCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateDigitCost.lean) | `81bf8a573e767652c015d1dcd0fccb71f559727b6067d479993a1ab0236ba02b` |
| [`Feedback/ApproximateLP.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateLP.lean) | `8e0728ceacd8610ffc73ea0c2bb15198d89a019244dd7fa2a615e3a5647f3174` |
| [`Feedback/ApproximateMeter.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateMeter.lean) | `af82a918921fad2f3be1f84c3735717326c27f886ce3b1f0c19c23197a82c315` |
| [`Feedback/ApproximateMeterBasic.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateMeterBasic.lean) | `ff2575b497490b9c656f4cb64779c0fc9b8998b9ddd18b4c07eb81f0288d063b` |
| [`Feedback/ApproximateMeterSum.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateMeterSum.lean) | `9e95ca0bd59aafe83b7f5bff488c5f06b4035262fa6083b5e9f8f49a7aa1f486` |
| [`Feedback/ApproximateMinCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateMinCost.lean) | `68688b20927707c9b4201d1255d06f05c9a64a3cba61e180ccaad513c27ea521` |
| [`Feedback/ApproximatePrimitives.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximatePrimitives.lean) | `d1334bb33abd93347f1fd4de3031cec1f45a7de7aa8be66e1da6794a2e83202c` |
| [`Feedback/ApproximateRoundMeter.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/formalization/Feedback/ApproximateRoundMeter.lean) | `3d56bdc5026f7bf44b2040960c8241d3914de2bc21945012ce13afbbc058adb3` |
| [`OracleCost/ApproximateCacheBounds.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateCacheBounds.lean) | `bd3c6e6f4df8ef3466e3b2cee7df88f0b505d3ee40be319c6163f27b709c34a5` |
| [`OracleCost/ApproximateCoreCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateCoreCost.lean) | `51b48a083109ab47380056407c1216c6347c0ca687d5a0bd638a4b3830e79733` |
| [`OracleCost/ApproximateEncodedCorrect.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateEncodedCorrect.lean) | `27b9c865d4077ac3ce2c6232d57c2aa21b6c4d4e2b56f7342f479a6f12c78bb0` |
| [`OracleCost/ApproximateEncodedCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateEncodedCost.lean) | `abd93094d7b386c7f03f4a3698b589e2486e256cf3cc86618100051f44420534` |
| [`OracleCost/ApproximateEncodedOracle.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateEncodedOracle.lean) | `1b81d17535956b9aef0e16e6b89cc6e363c64012228f7b14510eb6394ffc5891` |
| [`OracleCost/ApproximateEncodedWidth.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateEncodedWidth.lean) | `b1b75a11341f706ea88dd3126919bb652db23354818cf8737c34895c9d8e8cc8` |
| [`OracleCost/ApproximateOracleContract.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateOracleContract.lean) | `fd60b7270f7064c4d195d79dc93c6b7c785941870606d47b2d7d37c402e7b053` |
| [`OracleCost/ApproximateOracleKernel.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateOracleKernel.lean) | `7fe4ed5f571287231fccf872af22407af7648b1ccdb3c0598662bd3c7fb8cc10` |
| [`OracleCost/ApproximateOraclePolynomial.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateOraclePolynomial.lean) | `fd1dacc4922144f0c7e1247a304dda69095a9a9b46e89427b2137b81e3a48eec` |
| [`OracleCost/ApproximatePrepareCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximatePrepareCost.lean) | `520cc072377f09a373fc7b44f0e76a47cd6930949d24993a7ebb16ce9501ca30` |
| [`OracleCost/ApproximateReadback.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateReadback.lean) | `ffea05eea25bf9465e2580cfd7981849d59fa8756f31569731bfd4fa06116de8` |
| [`OracleCost/ApproximateStoreCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ApproximateStoreCost.lean) | `18275f59c1fe141fa786a65a7a48bb06e1d0d6681e30e6ac6ea8141d1e502506` |
| [`OracleCost/EncodedExtremaCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/EncodedExtremaCost.lean) | `3492d8082d100b7c46bdca5d882825aee94228f00608af47660c8ccf8a00c7d0` |
| [`OracleCost/EncodedReadout.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/EncodedReadout.lean) | `f4484a86c185580cd6ae29f95e4388f14f1e2a3891db0ae6c62f72e1ec991d6e` |
| [`OracleCost/ReadbackExtrema.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ReadbackExtrema.lean) | `02dab9a66d95009b4471be840bd7c3c07a6fa5fb1c5bf7835a7b62e7ae6b4750` |
| [`OracleCost/ReadoutCost.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ReadoutCost.lean) | `b650e292e77a2d4c9004a7cfc3e5f77844eb331fe4fe6e8fe997e0da89b22ba0` |
| [`OracleCost/ReadoutTable.lean`](https://github.com/hhaa0716/dual-feedback-bimatrix-games-0.1794/blob/6b4f21bde246bf69a593820526c0687d8b2c5c31/oracle-cost/OracleCost/ReadoutTable.lean) | `2b0c9582fe2993620a7600d89065e4f0b0815fa5897e1f034e21940a7975cd5a` |
