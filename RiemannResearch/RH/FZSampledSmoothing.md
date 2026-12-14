# Complex smoothing and the distribution of sampled mollified products

Fix $\alpha>0$, $L=\log T$, $x_\rho=\{\alpha\gamma\}$ and $d_\rho=|\beta-1/2|$. The sum over $0<\gamma\le T$ counts every occurrence with its analytic multiplicity. The Lean namespace is `RiemannResearch.Analysis.FZInterval`.

**What changed.** [The original proposal](FZEndpointEstimates.md) had two inputs. The smoothing input is now unconditional for every $c>0$. For the [weighted count](FZLocalMass.md), §5 proves a log-free distribution estimate in **every bin** for local square averages of the shifted Mellin product. The shift depends on the height. §§2–4 give a different estimate for the flat mollifier on the critical line. Neither distribution theorem alone gives bounds on nearby complex disks. The remaining comparison in §6 allows exceptional nodes. No uniform discrepancy upper bound at prescribed scale or RH is claimed.

## 1. Exact complex smoothing

Write $v=2\pi\alpha(\beta-1/2)$, $q=\exp(v+2\pi i(x-t))$, and $D_n(q)=\sum_{j=0}^{n-1}q^j$. We use the finite kernel

$$
 K_n(x,v,t)=\frac{D_n(q)^3 D_{3n}(q^{-1})}{n^3},
 \qquad S_y(x,v)=\int_0^y \Re K_n(x,v,t)\,dt.
$$

A frequency is $k=i+j+h-l$ for $0\le i,j,h<n$ and $0\le l<3n$. Each triple contributes exactly one constant mode, even when $v\ne0$. Thus $\int_0^1 K_n\,dt=1$. At $x<y$ the exact error $1_{[0,y)}(x)-S_y(x,v)$ is the integral of the real part over $[y,1]$. At $x\ge y$ it is the negative integral over $[0,y]$. This includes the value at the jump.

Let $\|u\|$ denote distance to the nearest integer. A half-angle rotation gives $|q-1|\ge 2\|x-t\|$ for every real $v$. The finite geometric series and the triangle inequality yield

$$
 |D_n(q)|(1+L\|x-t\|)\le(n+L)e^{n|v|}.
$$

Use this on one short factor and on the long factor. Integrate the other two by the exact identity
$\int_0^1 |D_n(q)|^2\,dt=\sum_{j<n} e^{2vj}$.
On the opposite interval, $\|x-t\|\ge\min(\|x\|,\|x-y\|)$. For $L\le Hn$ we obtain

$$
 |1_{[0,y)}(x)-S_y(x,v)|
 \le (1+H)(3+H)e^{6n|v|}
 \left((1+L\|x\|)^{-2}+(1+L\|x-y\|)^{-2}\right).
$$

The signed sum uses the repository's unconditional real Landau formula. At $a\le |u|\le L/4$, with $a>0$ fixed, [the exponential estimate](../Analysis/FZLandauDecay.lean) gives

$$
 \left|\sum_\rho e^{u(\rho-1/2)}\right|\le C_a T e^{-|u|/4}.
$$

The nearest prime power is retained. Reflection treats the negative frequencies. For $a=2\pi\alpha$ and each triple above, $l\mapsto k$ is injective, so the sum of nonconstant mode bounds costs at most $C_a T \sum_{k\in\mathbb Z}e^{-a|k|/4}$. The $n^3$ triples cancel the denominator. Integrating in $t$ gives $|\sum_\rho S_y-yN(T)|\ll_\alpha T$ uniformly in $y$.

Take $R=1+12a+6a/c$, $n=\lfloor L/R\rfloor$ and $H=2R$. Eventually $n\ge1$, $L\le Hn$, $3an\le L/4$ and $6an\le cL$. This proves [smoothMajorant_unconditional](../Analysis/FZActualSmoothing.lean). For any positive tilt, LocalMass alone now suffices for $D^*=O_\alpha(1/L)$ and the signed limit against every periodic absolutely continuous test with the matching profile.

## 2. The actual product and the exact sample statistic

Take integers $1\le X<Y\le2T$. Write $M_k(s)=\sum_{m\le k}\mu(m)m^{-s}$ with $m\ge1$. Our mollifier is

$$
 M_{X,Y}(s)=\sum_{X\le k<Y}
 \frac{\log(k+1)-\log k}{\log Y-\log X}M_k(s).
$$

These nonnegative coefficients sum to one. Telescoping at $\max(X,m)$ gives the flat Möbius coefficients up to $X$ and a linear taper in $\log m$ down to zero at $Y$. For $Y=X^2$ this is the two-taper combination of the proposal. Write $F(t)=\zeta(1/2+it)M_{X,Y}(1/2+it)-1$. Jensen's inequality and the checked [Ingham mixed moment](../Analysis/ActualInghamMixedMomentBound.lean) give $\int_0^{2T}|F(t)|^{4/3}\,dt\ll TL^2$ with a single constant.

For real $z$ let $t_j=(j+z)/\alpha$ and define

$$
 E_j=L\int_0^{2T}|F(t)|^{4/3}
 \frac{4\,dt}{4+L^2(\alpha t-z-j)^2},\qquad
 A_j=(1+E_j)^{3/4}.
$$

These are local critical-line averages of the actual product. They differ from both point samples and the square integral of the auxiliary polynomial in the proposal. The Cauchy weights sum to at most 32 for $L\ge1$. Thus for **every finite** $J\subset\mathbb Z$, the exact interchange of sum and integral gives $\sum_{j\in J}E_j\ll TL^3$. For $u\ge1$ this implies

$$
 \#\{j\in J:\log A_j\ge u\}
 \ll T\exp(3\log L-4u/3).
$$

In particular the requested decay $O(Te^{-bn})$ holds on every bin $n\le\log A_j<n+1$ with $n\ge1$ and $(4/3-b)n\ge3\log L$. For $b=1$ this covers $n\ge9\log L$. There is no dependence on the sampling shift. This leaves a growing transition, and gives no estimate for an unproved complex supremum.

## 3. Removing the high-energy samples from LocalMass

One can make the remaining range shorter than the $b=1$ example suggests. Set $0\le c\le1/3$ and

$$
 \delta_c=\frac{3\log L}{(4/3-c)L},\qquad
 U_c=\max\{1,(3+9c/4)\log L\}.
$$

At lattice index $j$ count all occurrences satisfying $d_\rho\le\delta_c$ and $|\gamma-t_j|\le 1/(2\alpha L)$, with weight $\exp(cLd_\rho)$. Write $W_j$ for this total. The lattice has $-1\le j\le\lfloor\alpha T\rfloor+1$ and $|t_j|\le T+1$. For all sufficiently large real heights and $g\ge0$,

$$
 \boxed{\displaystyle \sum_{\log A_j\ge U_c+g} W_j\ll T e^{-4g/3}.}
$$

Indeed each weight is at most $L^{3c}$, and the unit-interval bound gives $W_j\ll L^{1+3c}$. At $u=U_c+g$ the distribution estimate contributes at most $O(T L^{-1-3c}e^{-4g/3})$ indices. No approximation of values off the critical line enters this argument.

For $L>1$ the arc has length less than one turn. A closed endpoint still has a unique lattice representative whenever it is counted. [arc_eq_lattice](../Analysis/FZExactWindow.lean) gives exact equality of the core arc and the lattice sum once $1/(2\alpha L)<1/2$. Combining the high-energy estimate and the previous [Ingham exterior estimate](FZLocalMass.md), [localMass_iff_low_energy](../Analysis/FZExactWindow.lean) gives an equivalence. LocalMass for some finite constant holds if and only if $\sum_{\log A_j<U_c}W_j=O(T)$ uniformly for $z\in[0,1]$, with an admissible pair $X,Y$ allowed to depend on $T,z$. Necessity holds even for every admissible pair by positivity. At $c=1/8$ the threshold is eventually $(105/32)\log L$. The low levels can contain a positive fraction of the entire lattice. A bound on the number of large samples alone does not settle the remaining count.

## 4. Remaining analytic and arithmetic estimates

[SampleTransition](../Analysis/FZSampleCriterion.lean) is one sufficient approach for $0<c\le1/3$. Choose $\kappa\ge\max(1,1/(2\alpha))$, $K\ge0$ and $b>c\kappa$. For each large height and shift choose the same pair $X,Y$ for the following two requirements.

- **Open distribution estimate.** Among $\log A_j<U_c$ bound the number of indices in bin $n$ by $BT e^{-bn}$ only for integers $1\le n<U_c$. Bin zero is automatic.
- **Open analytic estimates.** Only for these low-energy nodes, including bin zero, put $r=\kappa(1+\log A_j)$ and $Q=\zeta M_{X,Y}$. If $256r<L$, require $|Q(s)|\le A_j e^{Kr}$ on the circle of radius $6r/L$ centered at $1/2+r/L+it_j$. Also require $|Q(s)-1|\le A_j e^{-Lx/\kappa}$ when $x=\Re s-1/2$ is between zero and $\max(\delta_c,r/L)$ and $|\Im s-t_j|\le 1/(2\alpha L)$.

The earlier Jensen argument bounds each remaining window by $O_K(r e^{cr})$ subject to those estimates. Summing by bins and using the unconditional high-energy bound gives LocalMass. The new smoothing theorem then gives logarithmic discrepancy. The implication is conditional. No hypothesis from either bullet is used in the smoothing or high-energy theorems.

## 5. A log-free distribution estimate at every level

Use the square-root scale Mellin mollifier already constructed in the repository. For a block top $S$ put $L_S=\log S$, $k_S=\lceil\log L_S\rceil$ and $\sigma_S=1/2+k_S/L_S$. Define
$Q_S(t)=$ [gridProduct](../Analysis/ConreyBaluyotMovingEnergy.lean) $S\ k_S\ 2\ t$.
It is the actual product of $\zeta(\sigma_S+it)$ with the finite Mellin mollifier at that point, with parameters fixed by $S,k_S$. This is a different multiplier and abscissa from §2. The block energy at node $j$ is

$$
 E_{S,j}=L_S\int_{S/2}^S|Q_S(t)-1|^2
 \frac{4\,dt}{4+L_S^2(\alpha t-z-j)^2}.
$$

Eventually $2\le k_S\le2\log L_S$. The [checked square-root energy](../Analysis/ConreyBaluyotSquareRootEnergy.lean) bounds the unweighted integral by $C S e^{-k_S}$. The Cauchy weights have sum at most 32. Hence, uniformly over shifts and finite index sets,

$$
 \sum_j E_{S,j}\le32 C S L_S e^{-k_S}\le32 C S.
$$

The last inequality is why the shift matters. The factor $L_S$ pays for local sampling, and $e^{-k_S}$ cancels it. [shiftEnergy_log_sum](../Analysis/FZShiftedEnergy.lean) proves this step.

Fix a sufficiently large absolute starting height $H$. Take $S_i=T/2^i$ for $0\le i<m$ with every $S_i\ge H$. One can include every such block, stopping when $T/2^m<H$. Write

$$
 B_j=\left(1+\sum_{i<m}E_{S_i,j}\right)^{1/2}.
$$

The block tops sum to $2T-2T/2^m$. On the full lattice of §3, the number of nodes is at most $(\alpha+3)T$. For every real $z$ and every permitted depth, [shiftedLevel_sum and shifted_band_unconditional](../Analysis/FZShiftedDistribution.lean) prove

$$
 \boxed{\displaystyle \sum_j B_j^2\ll_\alpha T,
 \qquad \#\{j:n\le\log B_j<n+1\}\ll_\alpha T e^{-2n}
 \quad(n=0,1,2,\ldots).}
$$

The formulas use the actual product inside local integrals. They do not give the same estimate for point evaluations or for the complex disk maximum.

## 6. What remains for LocalMass at the shifted levels

For $0\le c<1$ let $V=\log L/(1-c)$. [localMass_iff_thin_core](../Analysis/FZThinWindow.lean) uses the [unconditional density theorem with slope one](../Analysis/ActualSelbergOne.lean) to restrict the horizontal range to $Ld_\rho\le V$. Let $W'_j$ denote the §3 tube count with this restriction replacing $d_\rho\le\delta_c$. The unit-interval zero bound gives $W'_j\ll L e^{cV}=e^V$. By §5, [shifted_high_tubes](../Analysis/FZThinWindow.lean) gives, for $g\ge0$,

$$
 \boxed{\displaystyle\sum_{\log B_j\ge V/2+g}W'_j\ll_\alpha T e^{-2g}.}
$$

At $c=1/8$ the horizontal cutoff is $(8/7)\log L$, and the level cutoff is $(4/7)\log L$. These two cutoffs refer to different variables.

[ShiftedComparison](../Analysis/FZShiftedTransfer.lean) is a **sufficient open estimate**. For all sufficiently large choices of starting height, use the full stack. At each sufficiently large $T$ and each $z\in[0,1]$ one may discard a set $E$ of size $O(T e^{-V})$. By [shifted_exception_count](../Analysis/FZShiftedTransfer.lean) this allowance can include every node with $\log B_j\ge V/2$. On the rest require the original [ProductControl](../Analysis/FZProductControl.lean), using level $B_j$, horizontal cutoff $V/L$ and $r=\kappa(1+\log B_j)$. This means the two complex bounds of §4 with those replacements, allowing an analytic multiplier chosen locally. No equality between this multiplier and the one in §5 is assumed.

For $\kappa\ge\max(1,1/(2\alpha))$, $K\ge0$ and $c\kappa<2$, the weak bin bound sums the Jensen costs. The omitted nodes cost $O(T)$ by the estimate on $W'_j$. Thus [localMass_of_shifted_comparison](../Analysis/FZShiftedTransfer.lean) implies LocalMass under that comparison alone. For $c>0$ this gives the logarithmic discrepancy bound and, with the matching profile, the extension to periodic absolutely continuous tests. The new input still needed is a uniform comparison with complex values near the critical line. The displacement $k_S/L_S$ can exceed a disk radius of order $1/L_S$, so that comparison cannot simply be read off from the square mean.
