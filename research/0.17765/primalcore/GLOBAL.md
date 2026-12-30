# 同一均匀预测下的三组合并证书

令 $r=0.16999,\ R=1-r,\ q=r/R,\ L=R/r$。运行 `python -B global_verify.py`，仅需 Python 标准库。程序依次检验 `core.json` 的 195 个闭盒、`legacy.json` 的 52 个闭盒，以及 `extra.json` 的 62 个闭盒，然后按所有端点精确计算并集体积。第三组可用 `python global_generate.py` 重新搜索，计算乘子时需 SciPy 和 NumPy。

本结论以 [局部证书](README.md) 的动态归约为前提。**三组都用相同的预测** $m=1,c_0=c_1=0$、三标签 $(a,b,T)$、窗口行 $x_i=(P_i u)(s)$ 和同一个共同好起点 $s$。在同一轮额外检验原始最优列 $y$ 和对 $p_s$ 的纯最佳列 $j$。两者的转置斜率分别记为 $w,z$。任何一个检验成功就结束，失败时这两条轨迹同时存在，预测和历史缓冲区更新均不读取 $w,z$。因此三组能直接取并集。改变预测的其他证书不参与计算。

## 新增的两翼证书

给定 $b$ 区间，若 $a$ 落在左翼或右翼，任意 $w,z\in[q,L]$ 均被排除。

| $b$ 区间 | 左翼 $a\le$ | 右翼 $a\ge$ |
|---|---:|---:|
| $[0.204,0.5]$ | 0.305 | 2.91 |
| $[0.5,1]$ | 0.318 | 2.86 |
| $[1,1.8]$ | 0.33 | 2.83 |
| $[1.8,2.5]$ | 0.34 | 2.78 |
| $[2.5,4.89]$ | 0.33 | 2.81 |

令 $d$ 是转置检验 $j$ 得到的反馈列，$e$ 任取 $j,d$。简记 $X_{ei}=x_iAe,\ Y_{ei}=x_iCe$。这里 $\bar Y_j=M(p_s)$ 正好等于同一起点的评分。用 [局部证书](README.md) 的 $B_i$ 算子。第一检验及历史评分上界、第二检验、纯单元筛查和转置检验分别给出下式，先略去动态误差。

$$
\begin{aligned}
 B_i X_e-X_{ei}+a(B_iY_e-\bar Y_j)&\le-r(1+a),\\
 B_iY_e&\le\bar Y_j,\\
 X_{ei}+bY_{ei}&\le R(1+b),\\
 X_{ei}+Y_{ei}&\le 2-q,\\
 Y_{ji}+zX_{ji}-Y_{di}&\le Rz-r.
\end{aligned}
$$

最后一行只需 $N(j)\le1$。左翼取 $V=a,\ Z=X,\ W=VY$。右翼取 $V=1/a,\ Z=VX,\ W=Y$。记 $h$ 为 $V$ 在该翼的上界，即左翼阈值本身或右翼阈值的倒数。两翼均有 $q\le V\le h<1$。历史约束写成

$$
 B_iZ_e-Z_{ei}+B_iW_e-\bar W_j+rV\le-r,\qquad B_iW_e\le\bar W_j.
$$

设 $\beta=rl_b+Rh_b,\ \zeta=rl_z+Rh_z$，其中 $[l_b,h_b],[l_z,h_z]$ 为当前盒的区间。对 $0\le y\le1$ 有 $b(R-y)\le Rh_b-\beta y$，对 $z$ 同理。以下隐去 $i$。

左翼利用 $W_e\le hY_e$ 和 $VX_j\ge hX_j+V-h$ 放宽为

$$
 W_e\le V,\quad
 hZ_e+W_e\le h(2-q),\quad
 hZ_e+\beta W_e\le hR(1+h_b),\quad
 h\zeta Z_j+W_j-W_d+(\zeta-Rh_z+r)V\le h\zeta .
$$

右翼利用 $Z_e\le hX_e$ 放宽为

$$
 Z_e\le V,\quad
 Z_e+hW_e\le h(2-q),\quad
 Z_e+h\beta W_e\le hR(1+h_b),\quad
 \zeta Z_j+h(W_j-W_d)\le h(Rh_z-r).
$$

由于历史不等式只乘以至多 1 的系数，沿用原 $10^{-7}$ 松弛足够。所有点态约束均对同一段的三个 Bernstein 矩施加。区间 $[0.204,4.89]$ 包括全部 $z$，递归分裂只沿 $z$ 取中点。62 盒的最大有理验收值约为 $-9.37929\cdot10^{-5}$。

## 原始最优列的两组证书

195 盒见 [局部证书](README.md)。52 盒沿用先前均匀预测下的 `primal` 验收器及乘子，复制为 `legacy.py` 和 `legacy.json`。三标签中额外的 $b$ 不影响这些推导。简述如下。

记 $f_1=\bar\delta=N(y)-p_sAy,\ f_2=M(p_s)-\bar Y,\ \tau=T(p_s)$。在上限为 $A\le4.8$ 的斜率区间上有 $R-ra>0.01$。第一检验给出

$$
 f_1+af_2=(1+a)\tau,\quad rf_1+Rf_2\le\tau.
$$

于是 $f_1\ge\tau,\ f_2\le\tau$，允许 $a=q$。等式有 $\epsilon$ 误差时，分别额外损失至多 $R\epsilon/(R-ra)$ 和 $r\epsilon/(R-ra)$。令 $\alpha=1/5,\ \lambda=\alpha/a,\ Z_i=\lambda x_iAe$，此处 $e$ 表示 $y$ 的转置反馈，$G_i=x_iCe$。这组只使用

$$
\begin{aligned}
 \bar\delta&\ge r,\quad \bar G-\bar Y\le\bar\delta,\quad
 \alpha/A\le\lambda\le1,\quad Z_i\le\lambda,\\
 Y_i-G_i-\omega\delta_i&\le-r(1+l_w),\qquad \omega=rl_w+Rh_w,\\
 \bar\delta+\delta_i-B_i\delta+A(B_iY-\bar Y)&\le0,\\
 B_iZ-Z_i+\alpha(B_iG-\bar Y)+\lambda r&\le0 .
\end{aligned}
$$

后两行均使用 $f_1+af_2=(1+a)\tau$ 消元，第一条历史式以 $A$ 代替 $a$ 时最多放大误差 $A/q<24$ 倍。用 [局部证书](README.md) 的常数，取
$24[500\cdot10^{-14}+(2+4L)\eta+(1+L)(1/B+1/K)]<10^{-7}$。
在 `legacy.GOALS` 中每一对 $(A,W)$ 排除 $a\le A,\ w\ge W$，允许所有 $b,z$。

## 精确并集和剩余部分

按上述所有 $a,b$ 阈值切分 $[q,L]^2$。在每个开矩形上，用任意内点确定与其相交的各组证书的 $w$ 下界。取最小值 $w_0$，若该矩形属于两翼则取 $q$，无覆盖则取 $L$。用矩形面积乘 $L-w_0$ 并求和，除以 $(L-q)^3$。边界对体积无影响，验收本身保留所有闭端点。

在 $(a,b,w)$ 全域中，排除的体积比例为
$$
 \frac{6139213405924687077358881201452767}
 {8985066774750250000000000000000000}
 \approx 0.6832685343 .
$$

在 $a\in[0.98,1.02]$ 内相应比例为 $0.6044228228$。纯最佳列的 $z$ 无需限制。比例只衡量这些斜率坐标下的几何体积，无法解释为算法成功概率。仍有例如 $a=b=w=1$ 未被三个表格排除。这并不意味着存在可实现的反例，亦不足以推出 $0.16999$ 的通用保证。