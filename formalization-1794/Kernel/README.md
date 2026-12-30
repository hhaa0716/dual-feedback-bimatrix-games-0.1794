# 0.1794 数值证书的可续跑内核验证

[Grid.lean](Grid.lean) 给出真实叶盒表的分组、覆盖和拼接定理。[Accepted.lean](Accepted.lean) 定义逐盒验收命题。[Game.lean](Game.lean) 证明全表验收蕴含静态证书、反馈轨迹的首次成功和有理双矩阵博弈保证。每一片可单独编译和重放，全量完成后可用 [Final.lean.in](Final.lean.in) 连接不带数值前提的博弈定理。

## 核实进度

内核检查分成三步。

1. 布局检查覆盖全部 78,188 个叶盒。程序按 28 个 $a$ 区间和 34 个 $b$ 区间分出 952 组。每一组都包括对应的完整 $z$ 轴细分。内核证明各组的有序盒列表与覆盖树展开值完全相等，再用 `flatten_grid` 和 `full` 把所有组的同一谓词拼接起来。见[全布局重放记录](layout.txt)。此步不检查数值见证。
2. 数值分片对每一叶分别生成 `decide +kernel` 证明。`fast` 模式先用 [FastTest](../Packed/FastTest.lean) 进行轻量的整数计算，汇总后通过 [FastCheck](../Packed/FastCheck.lean) 证明它满足 `Accepted`。这使每片计算都能独立于 Mathlib。`packed` 模式用 [Packed.Check](../Packed/Check.lean) 把 33 个支撑计算打包进任意精度自然数，解包正确性也由 Lean 证明。`scalar` 模式用 [Numeric.Check](../Numeric/Check.lean) 的原始 `checkLeaf`。三者均用同一叶的公共质量向量核对所有活跃分支和控制。分片的输出是该片中每个叶盒都满足验收条件的定理。
3. 当且仅当所有叶盒的数值证明都已构建，脚本才装配 `Forest.All` 并打印 `Stitch.Kernel.Replay.allLeaves` 的公理。指定 `--game` 时还会生成 `Forest.Final`，输出静态、实数博弈、执行与有理输出定理的公理表。只有终端记录中出现这些结果，才可依据该次检查声称全量内核验证。单独的布局记录、分片进度或条件引理均不足以得出这一结论。

## 从源码开始

在项目根目录使用 Lean 4.33.1、Python 3.9 或更新版本、支持 C++17 和 `__int128` 的 GCC。使用 `packed` 模式或连接博弈定理时，还需要主工程和所锁定的 Mathlib 缓存。下列命令从零开始生成叶表和二进制见证，未使用原生判定公理。

~~~sh
lake update
lake exe cache get
lake build Stitch
python -B Kernel/replay.py --out ../kernel-1794 --mode fast --game --size 40 --group-from 5001 --table-from 10001 --join-rows -j 6
~~~

首次运行先由 `lean --run Numeric/Main.lean --leaves` 导出有序叶盒，再编译并执行 [export.cpp](../Numeric/export.cpp) 提议数值见证。程序自动保存 `leaves.txt` 和 `witnesses.bin`，第二次运行直接复用。默认用 OpenMP 生成候选，若 GCC 无此支持可加 `--serial`。生成程序及其输出不具备证明效力。即使替换为其他候选，内核仍须对具体公式逐盒核算，坐标也须匹配覆盖树。

示例命令保留了分阶段加速时使用的两处分界，以便复现相同的分片。按每个分片的首个叶盒行号选择实现，行号从 1 开始。

| 分片首行 | 检验方式 |
| --- | --- |
| 1 至 5,000 | [FastTest](../Packed/FastTest.lean) 通过整数数组读取质量向量。 |
| 5,001 至 10,000 | [FastGroup](../Packed/FastGroup.lean) 直接读取 44 个自然数字段。 |
| 10,001 起 | [FastTable](../Packed/FastTable.lean) 另为相同斜率区间复用经内核核对的参数表。 |

三种实现都证明 `Stitch.Packed.Fast.Checked`。见[打包计算和正确性说明](../Packed/README.md)。**全新构建**可同时省去 `--group-from` 和 `--table-from`，默认从首片起使用共用参数表。仅传 `--group-from` 时保持早期分组方式，不使用共用表。续跑时保留先前分界，改变分界可能导致相关分片重新编译。

`--join-rows` 在同一个模块里依次建立某行的 34 个分组定理和整行定理，从而减少 Lean 进程启动次数。未指定时，对每个分组单独构建一个模块。此选项不影响布局和数值分片缓存。仅指定部分行号时，不够拼成整行的部分仍然对所有完整分组单独验证。

全量验证耗时较长。每片 40 叶时，由于每组边界会提前截断，共有 2,243 个分片。数据包约 1.17 GB，所有分片还会保留 Lean 源码、编译产物和日志。请预留数十 GB 磁盘空间。可减小 `-j` 控制并发数。已有依赖缓存时，用 `--bin PATH_TO_LEAN_BIN --packages PATH_TO_LAKE_PACKAGES --build PATH_TO_BUILD_LIB_LEAN` 指定工具链、依赖包目录和普通 `Stitch` 构建产物目录。


## 断点续跑与独立复查

~~~sh
python -B Kernel/status.py --out ../kernel-1794 --mode fast --size 40
python -B Kernel/replay.py --out ../kernel-1794 --mode fast --game --size 40 --group-from 5001 --table-from 10001 --join-rows -j 6
python -B Kernel/replay.py --out ../kernel-1794 --mode fast --game --size 40 --group-from 5001 --table-from 10001 --join-rows -j 6 --replay
~~~

中断后，等待当前任务的进程退出，再对同一个工作目录重启。保持 `--mode` 和 `--size` 不变，可以改变并发数。每个成功的分片单独提交 JSON 记录。脚本根据 Lean 版本、源码、上游输入摘要和对应 `.olean` 文件的摘要决定能否跳过。若曾在同一路径运行其他版本的工程，请改用新目录做独立复核。避免两个运行进程同时写同一个输出目录。

`status.py` 显示磁盘上的分片范围及数量，加 `--hash` 可复算源码和构建文件摘要。它仅用于查看进度，不证明导入依赖正确。`--replay` 在内核编译外再用 `leanchecker` 重放声明，第一次运行未加此标志时，可用同一目录补做重放。重新检查未知来源的结果时请从源码和空目录开始。

已有二进制见证和叶表时可直接添加 `--witness FILE --leaves FILE`。`status.py` 此时也应指定同一份 `--leaves FILE`。

## 先做小范围测试

~~~sh
python -B Kernel/replay.py --out ../layout-1794 --mode layout --size 16 --replay -j 2
python -B Kernel/replay.py --out ../sample-1794 --mode fast --size 16 --group-from 78188 --rows 1-35 78188 48258 771 73691 --replay -j 2
python -B Kernel/replay.py --out ../table-1794 --mode fast --size 40 --rows 73691 78188 48272 --replay -j 1
python -B Kernel/replay.py --out ../scalar-1794 --mode scalar --size 16 --rows 78188 --replay
~~~

`--rows` 接受从 1 开始、两端包含的行号或闭区间。实际验证范围扩展至所有相交的分片。例中前 35 行恰构成第一组的三个片，末行所在分片覆盖第 78,186 至 78,188 行。`fast`、`scalar` 和 `layout` 模式不带 `--game` 时无需 Mathlib。生成的 `Forest/B00001.lean` 等文件按首行编号，`C00_00` 等模块按 $a,b$ 两个从 0 开始的区间编号命名。测试完成后去掉 `--rows`，完整运行将复用相同分片。局部成功只给出局部定理。

16 叶分片的末片从 78,186 开始，设置 `--group-from 78188` 可复现原始数组实现。将上面快速抽查命令的该参数改成 `--group-from 5001` 再运行，可[复现混合分组的续跑检查](group.txt)。此前已核对的首 51 个抽查叶直接复用，另外 35 个抽查叶重新使用分组版核验。

共用参数表的[独立重放记录](table.txt)覆盖 3 个已编译分片、共 110 叶，另含分组 `C24_08` 和 `C27_33`。示例中的 `../table-1794` 使用独立目录，从空目录执行会先编译再重放。

本次[快速抽查与续跑记录](sample.txt)包括 7 片共 86 个叶盒，覆盖首尾、两类截断和最紧盒，第一组的 3 片已合并，并经 `leanchecker` 逐项重放。[标量抽查](scalar.txt)另用原始 `checkLeaf` 重放最后 3 个叶盒。

`Kernel/Grid.lean` 的拼合引理可作用于任意逐盒谓词。`packed` 与 `scalar` 的输出分别使用 `Accepted` 和 `Checked`。`fast` 通过逐盒蕴含定理 `Packed.Fast.sound` 也得到 `Accepted`。然后分别通过 `static_of_accepted` 和 `static_of_leaves` 接入同一个静态不等式。重放过程中没有自定义公理、外部链接的布尔判定或基于哈希的数学假设。展开器只构造候选数据，所有数学结论均需内核核对。

## 分片清单和最终连接

执行 `python -B Kernel/report.py --out ../kernel-1794 --size 40` 可检查缓存中的每份分片源码和编译产物是否仍与本地构建记录相符，汇总各片覆盖区间及其公理表。若使用外部盒表，另传 `--leaves`。清单可与[本次记录](../logs/shards.txt)对照。不同平台重新提出的见证可能不同，证明是否成立由内核判定。

[完整构建步骤](../README.md)中的 `audit.py --link-only` 还会导入定精度博弈算法和费用界。[最终公理报告](../logs/conclusion.txt)覆盖 17 条声明。旧的条件推论由 [`evaluator_1794`](../Tape/Main.lean) 消去求值机前提，生成无外部假设的 `tape_solver_1794` 和 `tape_dense_1794`。

终局连接后，还可将 `LEAN_PATH` 设置为完整分片目录、`audit.py` 的输出目录和锁定的依赖目录，依次运行 `leanchecker -v Forest.All Forest.Final Forest.Conclusion` 中指定的重放。本次额外重放的返回码为 0，见[终局记录末尾](../logs/conclusion.txt)。该命令只重放三个汇总模块。需要对每个生成模块都另行重放时，使用上面的 `--replay`。
