# 可选的全量原生核验

[Accepted.lean](Accepted.lean) 给出 `Stitch.IntCert.Native.accepted : Stitch.IntCert.VerifiedCover`。[AllGames.lean](AllGames.lean) 用这个证明实例化 [game_of_verified](../Stitch/Complete.lean)。对任意两方行动集有限、非空的实双矩阵博弈，只要两方收益均落入 $[0,1]$，`Stitch.IntCert.Native.game_1794` 就给出一对独立混合策略，使双方加性遗憾都不超过 $897/5000$。这里的 [Game.Nash](../Stitch/Game.lean) 采用这个近似精度。该存在性结论本身不包含有理编码、算法运行时间或位复杂度的证明。

[同一模块](AllGames.lean) 还给出 `static_1794`、`execution_1794` 和 `rational_1794`，分别证明实际细窗口上的静态界、反馈轨迹在规定轮数内成功、有理游戏存在符合界的有理输出。四条定理均已用脚本核对完整依赖集合。详见[主报告](../README.md)。

## 信任范围

`#print axioms` 列出 `propext`、`Classical.choice`、`Quot.sound`，还列出 **39 个原生计算公理**。后者由 Lean 4.33.1 官方 `native_decide` 自动生成，名字从 `block000._native.native_decide.ax_1_1` 到 `block038._native.native_decide.ax_1_1`，都在 `Stitch.IntCert.Native` 命名空间。每个公理对应特定常量上的布尔计算。这一层依赖 Lean 编译器、解释器、随工具链提供的 C 编译及链接工具、Lean 运行时和本次编译得到的共享库。`leanchecker` 重新核对 Lean 声明时保留这些公理，不会把原生计算变成内核归约。常规构建不导入此可选目录。

[重放脚本](replay.py) 从源码直接编译 `Stitch.CoverList`、`Numeric.Core`、`Numeric.Formula`、`Numeric.Check`、`Numeric.Decode`、`Numeric.Sound` 和 [Optional.Chunk](Chunk.lean)，仅把这些模块经 Lean 生成的 C 代码链接成插件。没有外加的判定器。C++ 和 Python 负责提出、整理候选见证。Lean 只通过内置的 `include_str` 导入数据常量，随后由纯函数解码，按 `Cover.leaves` 给出的盒与所需分支数重新切分，并调用 [verifyList](../Numeric/Sound.lean) 逐盒检查。候选值本身不足以证明任何盒通过。

## 如何复现

在项目根目录使用固定的 Lean 4.33.1 与 Mathlib 缓存。完整流程需要 Python 3.9+、工具链中的 `lean`、`leanc` 和 `leanchecker`，另需支持 C++17 的 GCC。生成文件约 4 GB，`--out` 指定尚不存在的目录。使用 4 个并发进程时建议预留 8 GB 内存，内存有限时可用 `-j 1`。

```sh
lake build Stitch
python Optional/replay.py --out ../native-1794 --build .lake/build/lib/lean
```

- 省略 `--build` 时验证到 `accepted`，无需预先编译主工程。已有完整数值见证时可以加 `--witness witnesses.bin`，省去 C++ 步骤。如 GCC 不支持 OpenMP，可用 `--serial`。
- `--bin` 可指定固定工具链的 bin 目录，`--packages` 可指定已缓存的 Lake packages 目录。使用 `--build` 时须指向同一版本源码的普通编译产物，包含 `Stitch/RationalGame.olean` 等模块。
- 已完成数值核验后，运行 `python Optional/replay.py --out ../native-1794 --build .lake/build/lib/lean --link-only` 可重新连接博弈定理。该命令复用已有声明，不会重算见证。
- `Optional/Block*.lean`、`Optional/All.lean`、数据字面量和二进制产物在构建目录生成。源代码分发包只保留重建所需的脚本和输入。

## 如何检查覆盖和依赖

38 批各 2,048 个叶盒，末批 364 个，共 78,188 个。每个 `Passed i j` 都断言实际叶表半开区间 $[i,j)$ 上的每个盒都有通过 `checkFrame` 的见证。`join` 使用列表定理拼接相邻区间，`complete` 使用 [leaves_length](../Stitch/Cover.lean) 消去最后的长度条件。后者由内核在共享树上核算。脚本还将首盒端点故意改错，要求同一检查器返回 `false`。负例不被任何正向定理导入。

本次见证长 1,173,929,416 字节，SHA-256 为 `f4c39b7b84d55d17565c107a6055478db593245f7856dcf2b837904ec648ac11`。哈希用于比对本次运行。接受条件是实际通过逐项判定以及覆盖证明。完整依赖和重放记录见 [replay.log](replay.log)。
