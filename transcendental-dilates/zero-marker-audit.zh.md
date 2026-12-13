# §9.2 零点标记的逐前缀核查

2026 年 12 月 13 日　仅核对零点标记这一步。精细渐近式仍为待审稿。

核对位置为《伸缩和集与条件熵》[英文稿](transcendental_dilates.pdf)第 9.2 节与[中文稿](transcendental_dilates_zh.pdf#page=14)第 9.2 节。下文沿用中文审查稿的式 (8) 编号。

**结论**　同一前缀上的标记概率与条件熵确实可能相关。原稿取无条件的 $\lambda=p/2$ 来确定一个全局权重 $v$，逐前缀使用的是删掉一半零点质量后重新归一化的分布。按此操作可直接得到原稿的下界，无需把相关量的期望拆成乘积。

## 1　先确定每个前缀上的分布

只考虑从大端点开始读、$w=1$ 且 $p\ge D^{-2\nu}$ 的情形。保留原稿的总权重 $s$，故 $z=1/s$。本说明用 $R,S$ 表示内邻系数 $U$ 与端点系数 $V$ 各自的前缀。设

$$
P_r=\operatorname{Law}(U\mid R=r),\qquad
Q_t=\operatorname{Law}(V\mid S=t),\qquad
h_{\rm in}=\mathbb E_r H(P_r),\qquad h^*=\mathbb E_t H(Q_t).
$$

这里 $R,S$ 可取独立。按第 7 节的赋权，从该端点出发至目标步骤之前，所有 $a_j=1$。这些步骤只需给出第一输入的条件熵。逐步使用独立耦合即可达到该下界，因为独立随机变量之和的熵至少为任一输入的熵。反向读取时在同一端点只用普通损失界，无需独立性。

令 $M=1$ 表示已标记，$M=0$ 表示未标记。写

$$
 p_t=Q_t(0),\qquad p=\mathbb E_t p_t,\qquad
 \lambda_t=p_t/2,\qquad \lambda=\mathbb E_t\lambda_t=p/2,\qquad
 v=\frac{z}{1-\lambda}.
$$

给定 $(R,S)=(r,t)$，以概率 $\lambda_t$ 选择标记分支，置 $V=0$，并让 $U$ 服从 $P_r$。余下概率 $1-\lambda_t$ 使用式 (8) 耦合 $P_r$ 与

$$
 \widetilde Q_t=\frac{Q_t-\lambda_t\delta_0}{1-\lambda_t}.
$$

因为 $\lambda_t\le1/2$，分母总为正。两分支混合后的边际分别为 $P_r,Q_t$，满足逐步生成法的要求。式 (8) 的参数 $v$ 对所有 $r,t$ 取同一个值，且 $v\le 2/s\le1$。式 (8) 允许任意确定的 $v\in[0,1]$，无需逐前缀强求 $(1-\lambda_t)v=z$。

## 2　端点熵的精确恒等式

记 $b(x)=-x\log x-(1-x)\log(1-x)$。给定 $S=t$，若 $V=0$，则 $M$ 等概率取零、一。若 $V\ne0$，则 $M=0$。用两种顺序展开联合熵得

$$
\begin{aligned}
 H(V,M\mid S=t)
 &=H(Q_t)+p_t\log 2\\
 &=b(\lambda_t)+(1-\lambda_t)H(\widetilde Q_t).
\end{aligned}
$$

最后一步用到已标记分支上 $V$ 确定为零。故逐前缀有

$$
 \boxed{\ (1-\lambda_t)H(\widetilde Q_t)
     =H(Q_t)+p_t\log 2-b(\lambda_t).\ }
$$

对 $t$ 取原前缀分布下的平均，并用 $b$ 的凹性，得到

$$
\begin{aligned}
 (1-\lambda)H(V\mid S,M=0)
 &=\mathbb E_t[(1-\lambda_t)H(\widetilde Q_t)]\\
 &=h^*+p\log 2-\mathbb E_t b(\lambda_t)\\
 &\ge h^*+p\log 2-b(\lambda)\ge h^*-b(\lambda).
\end{aligned}
$$

第一行已经包含前缀的重新加权，因为

$$
 \Pr(S=t\mid M=0)=\frac{(1-\lambda_t)\Pr(S=t)}{1-\lambda}.
$$

也可将中间等式写成 $H(V\mid S,M)=h^*-I(V;M\mid S)$。损失最多为 $H(M)=b(\lambda)$。这些等式均无须假定 $\lambda_t$ 与 $H(Q_t)$ 不相关。

## 3　把另外三项放回式 (8)

记 $m(P)=\max_x P(x)$ 和 $J=H(U+V\mid R,S)$。再给定标记会降低或保持条件熵。对每个 $(r,t)$ 的两个分支分别估计后，得到

$$
\begin{aligned}
J\ \ge\ 
 &\mathbb E_{r,t}\big[(1-v(1-\lambda_t))H(P_r)\big]\\
 &+v\,\mathbb E_t[(1-\lambda_t)H(\widetilde Q_t)]
 +(1-\lambda)b(v)-\Delta,\\
\Delta={}&\mathbb E_{r,t}\big[(1-\lambda_t)
 \mathcal L((1-v)m(P_r),v\,m(\widetilde Q_t))\big].
\end{aligned}
$$

第一项中，$H(P_r)$ 与 $\lambda_t$ 来自两个独立前缀，因此恰为 $(1-v(1-\lambda))h_{\rm in}=(1-z)h_{\rm in}$。这是使用前缀独立性的位置。第二项用第 2 节的恒等式。第三项的 $v$ 是常数。

对损失项，由下闭性，$m(Q_t)=Q_t(0)=p_t$，且 $\mathbb E_r m(P_r)=p_k$。删除质量后，$(1-\lambda_t)m(\widetilde Q_t)\le m(Q_t)$。利用 $\mathcal L$ 的一次齐次性、联合凹性和坐标单调性，

$$
\begin{aligned}
s\Delta
&\le \mathcal L\left(
 s(1-v)\mathbb E_{r,t}[(1-\lambda_t)m(P_r)],
 sv\mathbb E_t[(1-\lambda_t)m(\widetilde Q_t)]\right)\\
&\le \mathcal L(sp_k,2p).
\end{aligned}
$$

减去 $D^*=(1-z)h_{\rm in}+zh^*+b(z)$，乘以 $s$，用 $sz=1$ 可得

$$
\begin{aligned}
s(J-D^*)\ \ge\ 
 &\frac{\lambda h^*+p\log 2-\mathbb E_t b(\lambda_t)}{1-\lambda}\\
 &+s\left((1-\lambda)b\left(\frac z{1-\lambda}\right)-b(z)\right)
 -\mathcal L(sp_k,2p).
\end{aligned}
$$

把第一行的 $p\log 2-\mathbb E_t b(\lambda_t)$ 降至 $-b(\lambda)$，即为原稿第 715–717 行。这个放松与精确表达式之差为

$$
 \frac{p\log 2+b(\lambda)-\mathbb E_t b(\lambda_t)}{1-\lambda}\ \ge\ 0 .
$$

在 §9.2 所用的其余假设下，$T=\log D,\ h^*\ge T/8,\ Dp_k=O(T),\ s\asymp D$。因为 $\lambda\le1/2$，上式的网格项为 $\log(1-\lambda)+O(1/s)\ge-p-O(1/s)$。用反向的普通损失界，并用 $\mathcal L(x,y)\le y(1+\log(1+x/y))$，两个方向放大后的增益之和至少为

$$
 p\left(h^*/2-4\log(1/p)-O(1+\log T)\right)-O(1/s).
$$

由 $\log(1/p)\le 2\nu T$ 和 $\nu=1/256$，有 $1/16-8\nu=1/32$。又 $1/s=o(pT)$，故充分大时仍至少为 $pT/64$。

## 4　为什么质疑中的相关性值得注意

取三点下集 $\{(0,0),(0,1),(1,0)\}$ 上的均匀分布，第一位为 $S$，第二位为 $V$。当 $S=0$ 时，$Q_0=(1/2,1/2)$。当 $S=1$ 时，$Q_1=\delta_0$。于是

$$
 \mathbb E_t[\lambda_t H(Q_t)]=\tfrac16\log2
 \ne \tfrac29\log2=\lambda h^* .
$$

因此质疑中所说的乘积替换即使在下集上也不成立。但未标记分支的分布是 $\widetilde Q_0=(1/3,2/3)$、$\widetilde Q_1=\delta_0$。实际加权熵为 $\tfrac12 b(1/3)$，正好符合第 2 节的恒等式。这个例子只用于辨别两种计算。

本核查说明 §9.2 的这项质疑不破坏上述增益估计。它没有审定定理 2、3 所需的其他引理、误差的一致性或全文的精细渐近式。
