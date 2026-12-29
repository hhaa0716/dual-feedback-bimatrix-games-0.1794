# 0.1794 的整数证书复算

[全量记录](result.txt)覆盖 78,188 个叶盒、80,690 个有效分支、968,280 个斜率控制和 31,953,240 次支撑函数验算。每个控制的整数分子都严格小于 `-55080000000000000000`。最大上界为

```text
-55331791684802170568 / 11016000000000000000000000
```

它出现在 `[1.05,1.08] × [1.5,1.55] × [1.2,1.22]` 的仿射分支，控制索引为 `(3,2)`。

## 证明与运行记录的范围

- [Tight.lean](Tight.lean) 内嵌 [tight.txt](../certificate/tight.txt) 的整数见证。`Stitch.IntCert.Tight.accepted` 由 `decide +kernel` 证明这个盒的 12 个控制分别给出列出的精确分子，含 396 次支撑验算。`Tight.maximum` 确定盒内最大分子和索引，`Tight.member` 证明该盒属于实际覆盖树。
- [Sound.lean](Sound.lean) 给出验收逻辑的条件定理。`checkFrame_spec` 从成功结果提取长度、六个端点及同一组质量和乘子的验收结论。`checkLeaf_valid`、`checkLeaf_control` 提供质量、盒条件，以及每个有效分支和每一对合法索引的 `calcControl` 成功证据。
- `verifyList` 同步消费叶盒和数据包，要求两列同时结束。`verifyList_append` 可合并分片结论。`verifiedCover_of_chunks` 证明所有分片整体验收蕴含 `VerifiedCover`，即覆盖树的每个叶盒都有通过 `checkFrame` 的见证。
- [Main.lean](Main.lean) 用 Lean 原生程序逐盒调用同一个纯函数 `checkFrame`，按顺序收集结果并检查流结束。全量运行依赖 Lean 编译器、运行时和输入输出。当前尚未给出 `verifyChunks parts = true` 覆盖全部叶盒的内核证明，运行日志没有引入为公理。可选的[全域证明](../Optional/README.md) 用 39 批 `native_decide` 证明 `VerifiedCover`，完整定理保留这些原生计算依赖。

## 复现

从 `lean1794` 根目录运行。需要 Python 3.9 或以上和 Lean 4.33.1。可在命令后添加 `--bin <Lean 工具链的 bin 目录>`。本目录的命令独立于 Mathlib 缓存。

```sh
python -B Numeric/run.py --kernel-only
python -B Numeric/run.py --tight-only
python -B Numeric/run.py -j 4
```

第一条编译并逐模块调用 `leanchecker` 重放最紧盒及其依赖，见[内核记录](kernel.txt)。第二条将 `tight.txt` 送入原生程序，并要求七种人为破坏全部被拒绝。第三条重复第二条并重算完整覆盖，需要支持 `__int128` 的 g++，默认用 OpenMP。无 OpenMP 时可加 `--serial`。参数 `-j` 设置 Lean 运行线程和 OpenMP 线程数。全量临时见证文件约 1.17 GB，建议预留 2 GB 空间，可用 `--scratch <已有目录>` 指定临时目录的父目录。

程序先从 [CoverList.lean](../Stitch/CoverList.lean) 中的 `Stitch.Cover.leaves` 展开叶盒，核对总行数及按 LF 规范化后的 SHA-256。若另用 [cross.cpp](../certificate/cross.cpp) 生成 `leaves.txt`，可加 `--leaves leaves.txt` 逐行比较。全量记录已完成这次独立比对。七个拒绝样本分别改变端点、破坏归一化、超出乘子范围、把乘子全部置零、删去一个控制、截短数据及追加数据。

## 核验数据与单位

[export.cpp](export.cpp) 调用原证书的提议程序，仅传递六个整数端点、44 个非负半质量及各组对偶乘子。提议阶段可用浮点。验收阶段在 Lean 中以 `Int` 重算，分支和控制索引由程序枚举，不读取外部上界或通过标记。

每包以两字节小端无符号整数记录后续的字数，每字六字节小端无符号整数。前六字依次为 `a0 a1 b0 b1 z0 z1`，然后是原证书顺序的 44 个半质量。剩余按有效分支、斜率控制、时间控制、乘子下标排列。分支顺序为仿射、下截断、上截断，斜率控制依次取 `i = 0,3,1,2` 和 `j = 0,2,1`。每个斜率控制有 33 组六元乘子。[Decode.lean](Decode.lean) 先核对控制数对应的精确包长和端点，再交给 [Check.lean](Check.lean)。

| 量 | 整数单位 |
|---|---:|
| 三轴坐标 | Q = 10⁷ |
| 半质量 | D = 10⁸ |
| 约束系数与右端 | P = 10¹² |
| 时间控制 | K0 = 3060 D |
| 斜率控制 | 12 P |
| 乘子 | LAM = 12 K0 |
| 八维目标和单次支撑 | UNIT = P LAM |
| 完整上界 | 3 UNIT |

[Core.lean](Core.lean) 实现乘子范围、松弛费用、八个残差和式 (U)。[Formula.lean](Formula.lean) 实现式 (B)、锚点上取整与严格阈值。对正的 `P`，任意有符号整数 `n` 的上取整统一写作 `-((-n)/P)`。量化误差及与连续目标的关系见 [static.md](../certificate/static.md)。

## 按行选择叶盒做内核重放

[leaf.py](leaf.py) 可单独按一基行号或闭区间重放。[三行重放记录](leaf.txt)中，第 771 行同时检查仿射和下截断分支，第 48,258 行是最紧盒，第 73,691 行同时检查仿射和上截断分支。

```sh
python -B Numeric/leaf.py 771 48258 73691 -j 2
python -B Numeric/leaf.py 771-773
```

脚本从覆盖树展开并校验行序，让原提议器只生成所选盒的见证。每个盒在独立临时目录内生成 Lean 源码，由 `decide +kernel` 证明 `∃ vs, checkLeaf box mass dual = some vs`，并通过覆盖树内的查找证明 `Stitch.Cover.Leaf box`。随后用 `leanchecker` 重放，记录结果并移除临时文件。行号用于选择见证，定理的对象是六个端点明确的盒。多个行号或区间会去重。脚本依赖 g++，支持 `--bin`、`--scratch` 和 `-j`。大区间耗时随叶盒数增长，选定行的证明不会自动合成为整棵树的证明。
