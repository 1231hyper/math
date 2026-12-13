# 一个超越伸缩与普通倍增

*独立短证 · 2026 年 12 月 13 日 · 使用人工智能辅助研究和写作，待独立审阅*

**摘要**　设 $\xi$ 为特征零域中超越于 $\mathbb Q$ 的元素。我们证明

$$
\log\frac{|A+A|}{|A|}\,
\log\frac{8|A+\xi A|}{|A|}
\ \ge\ (\log 2)\log |A|.
$$

这给出 [Bloom 猜想 1](https://arxiv.org/pdf/2501.11580#page=10) 所要求的乘积下界。证明只用一维压缩、独立随机变量和熵的链式法则。关键在于，给定两个非负向量的和后，第一向量的支集能告诉我们第二向量的哪些坐标已经确定。

## 1　定理与归约

令 $A$ 为该域中非空有限集，$n=|A|$。用自然对数，记

$$
L=\log n,\quad E=\log(|A+A|/n),\quad F=\log(|A+\xi A|/n),\quad \ell=\log 2.
$$

**定理**　$\ell L\le E(F+3\ell)$。特别地，若 $K_1,K_2\ge 2$，且 $|A+A|\le K_1n,\ |A+\xi A|\le K_2 n$，则

$$
(\log K_1)(\log K_2)\ge \tfrac{\ell}{4}L .
$$

第二式来自 $F+3\ell\le4\log K_2$。第一式中 $L$ 的系数 $\ell$ 不能增大。取 $A=\{0,\ldots,n-1\}$，则 $E=\log(2-1/n)$，$F=L$，再令 $n\to\infty$ 即可。

沿用 [Conlon 与 Lim 的多项式模型和压缩](https://arxiv.org/pdf/2212.10128#page=3)。在 $A$ 的 $\mathbb Q(\xi)$-线性包中选基，用同一个非零因子清除所有坐标的分母，得到整系数多项式。超越性保证多项式取值相等当且仅当各系数相等。把各基方向的系数依次串联，每段末尾留一个零，乘 $\xi$ 就成为右移一位。这样得到 $B\subset\mathbb Z^m$。设 $S(x_1,\ldots,x_m)=(0,x_1,\ldots,x_m)$，未移位的向量在末尾补零，则

$$
|A|=|B|,\qquad |A+A|=|B+B|,\qquad |A+\xi A|=|B+SB|.
$$

还可将 $B$ 换成 $\mathbb Z_{\ge0}^m$ 中的下集，保持大小且不增加两个和集的大小。这里下集指包含每个点逐坐标减小后所得的所有非负整数向量的集合。具体做法是在同一坐标上把各非空纤维替换为从零开始的等长整数区间。固定其余输出坐标，任意一对长度为 $u,v$ 的输入纤维原来至少贡献 $u+v-1$ 个和，压缩后贡献恰好这么多，各对贡献的区间又相互嵌套。故输出纤维不会变大。对 $B+SB$ 按输出坐标从后向前操作，去掉恒零坐标后，两份输入上的操作顺序相同。对 $B+B$ 也用相同顺序。纤维的包含关系保证已得到的向下封闭性不会丢失。以下用 $E,F$ 表示压缩后的两个对数增长量，最后再用单调性。

## 2　三条估计

取 $B$ 上独立均匀随机向量 $X,Y$。记 $H$ 为熵，$X_{<j}$ 为前 $j-1$ 个坐标。令

$$
h_j=H(X_j\mid X_{<j}),\qquad q_j=\Pr(X_j>0),\qquad
Q=\sum_jq_j,\qquad W=\sum_jq_jh_j.
$$

链式法则给出 $\sum_jh_j=L$。

**支集的平均大小**　$\ell Q\le E$。每个 $x\in B$ 产生 $2^{|\operatorname{supp}x|}$ 个不同的和 $2x-\varepsilon$，其中 $\varepsilon$ 在 $x$ 的正坐标上取零或一，其他坐标取零。这些和都属于 $B+B$，因为 $x-\varepsilon\in B$。逐坐标除以二再向上取整可以恢复 $x$。所以

$$
e^E\ge\mathbb E\,2^{|\operatorname{supp}X|}\ge 2^Q .
$$

**单个坐标的条件熵**　$\max_j h_j\le F$。记 $Y_0=X_{m+1}=0$，$h_0=h_{m+1}=0$。令 $D=X+SY$。两个输入前缀决定相应的输出前缀。给定前缀后，两个待相加的坐标独立，和的熵至少为任一输入的熵，这是再给定另一输入即可得到的。因此

$$
\begin{aligned}
L+F&\ge H(D)\\
&\ge \sum_{j=1}^{m+1}H(X_j+Y_{j-1}\mid X_{<j},Y_{<j-1})\\
&\ge \sum_{j=1}^{m+1}\max(h_j,h_{j-1})
 =L+\tfrac12\sum_{j=1}^{m+1}|h_j-h_{j-1}|.
\end{aligned}
$$

从零出发再回到零，总变差至少是最大值的两倍。

**普通和中尚未确定的信息**　$L-W\le3E$。记 $Z=X+Y$ 和 $J=\operatorname{supp}X$。由于坐标非负，$J\subseteq\operatorname{supp} Z$。于是

$$
H(J\mid Z)\le \ell\,\mathbb E|\operatorname{supp} Z|
=\ell\sum_j(2q_j-q_j^2)\le 2E.
$$

给定 $Z$ 和 $J$ 后，$Y_{J^c}=Z_{J^c}$，而知道整个 $Y$ 就能恢复 $X$。对任意有正概率的 $J=I$，由条件熵的单调性和 $Y$ 与 $J$ 的独立性，

$$
\begin{aligned}
H(X,Y\mid Z,J=I)
 &=H(Y_I\mid Z,J=I)\\
 &\le H(Y_I\mid Y_{I^c},J=I)=H(Y_I\mid Y_{I^c})\\
 &\le \sum_{j\in I}H(Y_j\mid Y_{<j}).
\end{aligned}
$$

最后一步按指标递增顺序展开左边，每次给定的坐标包含全部前缀。对 $I$ 平均，右边等于 $W$。因而

$$
2L=H(X,Y)=H(Z)+H(J\mid Z)+H(X,Y\mid Z,J)
   \le (L+E)+2E+W.
$$

三式合并给出

$$
L\le 3E+W\le3E+QF\le3E+EF/\ell.
$$

恢复压缩前的增长量即得定理。$\square$

## 3　范围

短证保留了一个余项 $\ell\sum_j q_j^2$，其中的 $q_j$ 取自压缩后的集合。它给出任意有限集的乘积下界。要确定大 $n$ 时的精确最小值，或确定只约束 $|A|$ 时 $|A+\xi A|$ 的次主项，还需要长文《伸缩和集与条件熵》中的其他论证。这里的代数假设是 $\xi$ 超越。Erdős 第 101 题中抽取的实伸缩参数是否满足该条件，需要另外证明。
