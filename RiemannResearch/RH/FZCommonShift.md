# Sharp arcs of zeta ordinates

Let $L=\log T$. Count each occurrence $\rho=\beta+i\gamma$, $0<\gamma\le T$, with its analytic multiplicity. Put

$$
 E_\alpha(T,I)=\#\{\rho:\{\alpha\gamma\}\in I\}-|I|N(T),\qquad
 D_\alpha(T,I)=E_\alpha(T,I)/N(T),\qquad Z_\alpha(T,I)=E_\alpha(T,I)/T.
$$

For an oriented arc $[x,y)$ on $\mathbb R/\mathbb Z$, the quantity `sharp α T x y` is $E_\alpha(T,I)/T$. The centered count on a whole turn is zero, so subtraction of prefixes also handles wraparound. For the signed correction use $G_\alpha(y)-G_\alpha(x)$, where $G_\alpha(0)=G_\alpha(1)=0$. At $|\alpha|=a\log p/(2\pi q)$ in lowest terms,

$$
 G_\alpha(y)=\frac{\log p}{2\pi^2 q}
       \Im\log(1-p^{-a/2}e^{2\pi i q y}).
$$

At all other nonzero scales take $G_\alpha=0$. The density $g_\alpha=G_\alpha'$ is even, so the same primitive works for both signs. For integer $k>0$ its Fourier coefficient is $-\Lambda(e^{2\pi|\alpha|k})/(2\pi e^{\pi|\alpha|k})$, with the von Mangoldt function extended by zero off prime powers. These conventions agree with [Ford–Zaharescu](https://arxiv.org/abs/math/0405459) and [Ford–Soundararajan–Zaharescu (FSZ), (1.3) and Conjecture 1](https://arxiv.org/pdf/0805.2745#page=2).

## What is proved and what remains

* **Almost every fixed scale, unconditional in Lean.** For Lebesgue-almost every real $\alpha$, uniformly over all arcs and all sufficiently large real $T$, we have $\sup_I |D_\alpha(T,I)|\ll T^{-1/32}$. On this set $G_\alpha=0$ and $\sup_I |Z_\alpha(T,I)|\ll T^{-1/32}\log T=o(1)$. The constant is independent of the scale, but the initial height can depend on it.
* **Moving scales, unconditional in Lean.** Uniformly for $T\ge1$, $h>0$ and $|\alpha|=1/h$, every half-open arc satisfies
  $$
  |E_\alpha(T,I)|\ll (1+\log(T+4))(h+T/h+1).
  $$
  This proves the signed interval asymptotic for moving periods with $\log T=o(h)$ and $h\log T=o(T)$. The correction itself is small there. This range excludes every fixed period. On the probability scale, Haar convergence holds throughout the larger range $T|\alpha(T)|\to\infty$, $\alpha(T)=o(\log T)$, including every fixed nonzero scale.
* **Every prescribed nonzero scale.** Sections 2–4 give a paper proof, using published results, of $\sup_I |E_\alpha(T,I)|\ll_\alpha T$. Hence $\sup_I|D_\alpha(T,I)|\ll_\alpha1/\log T$. Lean proves the full transfer from the three estimates in §2. The analytic supply of those estimates in §§3–4 is a paper argument awaiting independent review. No new axiom in Lean asserts it.
* **Full fixed-scale conjecture.** Section 5 gives a Lean equivalence with two specified microscopic averages. I have not obtained their vanishing for every fixed scale. A bounded error on the $T$ scale does not establish the conjecture.

The fixed-scale comparison is with [A. Fujii, *On the zeros of Dirichlet L-functions III*, Trans. AMS 219 (1976), 347–349](https://doi.org/10.1090/S0002-9947-1976-0418410-6), as reported by [FSZ, p. 3](https://arxiv.org/pdf/0805.2745#page=3), namely $O_\alpha(\log\log T/\log T)$. At a prime resonance the order $1/\log T$ is sharp by the lower bound of FSZ, Theorem 1(i), or the established star lower bound in [FZPrimeScale](../Analysis/FZPrimeScale.lean). No claim of a new priority result is intended.

## 1. Unconditional interval estimates

### Almost every fixed scale

This argument concerns Lebesgue measure on the real line of scales. The estimates hold for one set of full measure **simultaneously** in all real heights past a scale-dependent threshold and in both arc endpoints. They imply FSZ Conjecture 1 on that set.

Put $T_m=m^{32}$, $R=m^{16}$. The particular powers allow a direct summable estimate without a maximal inequality. The Backlund estimate and monotonicity of the gamma density give

$$
 N(t)-N(s)\le D(t-s+1),\qquad 0\le s\le t\le T,\qquad
 D=C(1+\log(T+4)).
$$

For $S_k(\alpha)=\sum_{0<\gamma\le T}e^{2\pi i k\alpha\gamma}$ and $k\ne0$, expand the square and integrate in $\alpha$ over $(a,b]$. At $T=R^2$ each ordinate has at most $3DR$ occurrences within the window $(\gamma-R,\gamma+R]$, clipped to the height range. Those terms each cost at most $b-a$. Every other term costs at most $2/R$ by integrating the exponential exactly. This handles all ties. Since $N(T)\le2DT$,

$$
 \int_a^b |S_k(\alpha)|^2\,d\alpha
 \le 2(4+3(b-a))D^2 R^3.
$$

At $T=T_m$, sum over $0<|k|\le m^3$ and bound $D\ll m$. The result is $O_{a,b}(m^{53})$. Markov at the squared threshold $m^{56}$ and the first Borel–Cantelli lemma give $|S_k(\alpha)|/T_m\le m^{-4}$ for every such harmonic, eventually for almost every $\alpha$. Take a countable exhaustion of the real line.

For the deterministic step, write $F(y)=E_\alpha(T,[0,y))/T$, $L_0=N(T)/T$, $d=1/m$, $n=m^3$, and

$$
 P_n(s)=\sum_{j=0}^{n-1}e^{2\pi i js},\qquad
 J(x)=\int_0^1 F(t)|P_n(x-t)|^2\,dt.
$$

The nonconstant modes of $F$ have modulus at most $m^{-4}$ through degree $n$, by integration by parts. Hence $|J(x)-J(y)|\le 2n^2m^{-4}$. The constant mode cancels. For $0\le a\le a+2d\le1$, on this interval $F(a)-2L_0d\le F(t)\le F(a+2d)+2L_0d$. Outside it $|P_n(a+d-t)|\le1/d$ and $|F|\le L_0$. Since the packet has squared integral $n$, we get

$$
 n(F(a)-2L_0d)-2L_0/d^2
 \le J(a+d)\le
 n(F(a+2d)+2L_0d)+2L_0/d^2.
$$

Compare against the packets at $d$ and $1-d$ using $F(0)=F(1)=0$. Within $2d$ of the relevant boundary the one-sided drift alone suffices. Thus $\sup_y |F(y)|\le(8L_0+2)/m$ at the grid heights.

Finally take $x=T^{1/32}$, $m=\lfloor x\rfloor$. The inequality $x(T-m^{32}+1)\le33T$ and the count increment bound give $|E_\alpha(T,[0,y))|/T\le 69D/x$ once $D\ge1$. Subtract prefixes to cover every oriented arc. The prime resonances and zero form a countable null set. We have therefore proved, for almost every fixed scale,

$$
 \sup_I |Z_\alpha(T,I)|\ll T^{-1/32}\log T,\qquad
 \sup_I |D_\alpha(T,I)|\ll T^{-1/32}.
$$

The exponent is chosen for a short summability argument. The proof gives no membership test for a specified scale.

### Moving scales

Use the sign $-1/h$ first. In a full period $(a,b]=(nh,(n+1)h]$ the prefix $[0,u)$ selects precisely $(b-uh,b]$. Its centered contribution equals

$$
 N(b)-N(b-uh)-u\{N(b)-N(a)\}.
$$

Write $N(t)=\int_0^t\mu(s)\,ds+D(t)$, using the exact gamma density from the project. The signed discrepancy terms are $(1-u)D(b)+uD(a)-D(b-uh)$. Their absolute sum per period is bounded by $2\sup |D|$. Monotonicity of $\mu$ bounds the smooth contribution by $uh(\mu(b)-\mu(a))$ in absolute value. Summing telescopes. The incomplete terminal period costs at most its actual count. The proved bounds $\sup_{0\le t\le T}|D(t)|\ll 1+\log(T+4)$, $\mu(T)\ll\log(T+3)$ and $\mu(0)>-1$ give the result.

Reflection exchanges strict and weak endpoints. For a finite configuration, a single sufficiently small $d>0$ gives the exact reflected centered prefix at $u>0$ as the centered prefix at $d$ minus that at $1-u+d$. This retains all atoms, including at zero. Subtraction gives every arc. Finally $|G_\alpha|\le |\alpha|/2$ by the arcsine bound, so its increment is absorbed by the displayed error divided by $T$. For example $h=\sqrt T$ gives $E=O(\sqrt T\log T)$, hence $D=O(T^{-1/2})$.

### From fixed harmonics to moving Haar laws

At a fixed nonzero scale the unconditional Haar result is already in [ActualScaledAngularIntervals](../Analysis/ActualScaledAngularIntervals.lean). Here is a larger range in which the scale itself may oscillate. Assume

$$
 T|\alpha(T)|\longrightarrow\infty,\qquad
 \frac{\alpha(T)}{\log T}\longrightarrow 0.
$$

Then $\sup_I |D_{\alpha(T)}(T,I)|\to0$.

For each lower cutoff $a>0$, the real Landau formula gives
$\left|\sum_\rho e^{u(\rho-1/2)}\right|\ll_a T e^{-|u|/4}$ on $a\le |u|\le L/8$, retaining the nearest prime power. Reflecting $\rho$ to $1-\bar\rho$ replaces its weight by $\cosh(u(\beta-1/2))$. The right-tail density estimate, with exponent $1/4$, and layer integration bound the difference from the ordinate sum by $O(Tu^2/L)$. These are the mechanisms of [Ford–Meng–Zaharescu, Lemmas 1 and 2](https://arxiv.org/abs/1511.06814). The Lean application uses [the actual Landau estimate](../Analysis/FZLandauDecay.lean), [the unconditional density provider](../Analysis/ActualSelbergOne.lean) and [the comparison with explicit constants](../Analysis/ActualZeroFMZComparison.lean). This gives

$$
 \frac{|\sum_\rho e^{iu\gamma}|}{N(T)}
 \ll_a \frac{1}{L}+\left(\frac{u}{L}\right)^2.
$$

On scales bounded away from zero apply this to each nonzero harmonic $u=2\pi k\alpha(T)$. Fourier density gives weak convergence and monotonicity on a finite mesh gives uniform convergence on sharp arcs. For the remaining scales, replace $\alpha(T)$ by a fixed $a>0$ when $|\alpha(T)|<a$. The modified function has the same upper growth condition. On the replaced set, the original discrepancy is $O(1/(T|\alpha|)+a+1/T)$ by the period estimate. Let $a$ decrease to zero. This argument treats both signs and arbitrarily many changes of sign.

## 2. The Lean input at a fixed scale

Fix $\alpha>0$, $\lambda=1/\alpha$, $z\in[0,1]$, $t_j=\lambda(j+z)$. Use the finite lattice [nodes](../Analysis/FZLatticeMass.lean). It has $O_\alpha(T)$ elements. Choose $\kappa>18$, $2\alpha\kappa\ge1$, $b=1/\kappa$, $P\ge0$, and $H\ge1$ with $2bH^2\ge P+6$. Define

$$
 f_j(w)=(\zeta m_j)(1/2+it_j+w/L)-1.
$$

Here $m_j$ is entire and $f_j$ is holomorphic near the closed rectangle $|\Re w|\le L,|\Im w|\le HL$. With one constant $B$, write $V(w)=\sum_j|f_j(w)|^2$. The required bounds for sufficiently large $T$, uniformly in $z$, are

$$
 \begin{array}{ll}
 V(iy)\le BT, & |y|\le HL,\\
 V(w)\le BT\,e^{PL}, & w\text{ in the rectangle},\\
 V(L+iy)\le BT\,e^{-6bL}, & |y|\le HL.
 \end{array} \tag{1}
$$

Only **common** shifts occur. The bound is on the sum before taking the supremum. There is no premise about how many zeros the disks contain.

### Analytic transfer checked in Lean

On the two half rectangles multiply every $f_j(w)$ by $\exp(qw+bw^2/L)$, with $q=2b$ on the right and $q=P+2$ on the left. On the axis the multiplier has modulus at most one. On the right face its squared modulus is at most $e^{6bL}$. On the left face it is at most $e^{-PL}$, and the same holds at the top and bottom by the choice of $H$. The vector maximum principle follows by scalar pairing against the vector at the interior point. On $|w|\le L/4$ it gives, with $C=2(P+2)$,

$$
 V(w)\le BT\exp\{-4b\Re w+C((-\Re w)_++|\Im w|)\}.
$$

For a disk of radius $r$, Cauchy on the doubled circle and Jensen bound the squared inner supremum by four times the outer mean square. Sum these integrals over the lattice. Use two families of disks, for $0\le n\le\lfloor L/256\rfloor$.

* Center $0$, radius $7(n+1)$, multiply by $\exp(-Kn)$ with $K=14(4+2C)+1$.
* Center $n$, radius $1+1/(2\alpha)$, multiply by $\exp(b(n+1))$.

The squared costs summed over $j$ are $O_\alpha(Te^{-n})$ and $O_\alpha(Te^{-bn})$, respectively. For each $j$ add the two resulting sums of nonnegative squared bounds and two units. The resulting $A_j\ge1$ have $\sum_j A_j\ll_\alpha T$. The inequality $x\le 1+x^2$ gives control of the moduli. Put $r_j=\kappa(1+\log A_j)$. For $256r_j<L$, the first family bounds the product on the circle centered at scaled displacement $r_j$ of radius $6r_j$ by $A_j e^{Kr_j}$. The second gives

$$
 |f_j(w)|\le A_j e^{-b\Re w}
 \quad (|\Im w|\le1/(2\alpha),\ 0\le\Re w\le L/256).
$$

This is exactly the input to [the existing Jensen and lattice argument](FZLocalMass.md). The $A_j$ are constructed from critical-line and contour information. They are independent of the earlier proposed levels computed from a shifted line. For $0<c<1/\kappa$ the cost $r_j e^{cr_j}\ll A_j$ sums, including the large-radius case by the coarse tube bound. Thus the paper argument gives the weighted local bound for every $0<c<\min(1/18,2\alpha)$ by choosing $\kappa$ afterwards. [Complex smoothing](FZSampledSmoothing.md) yields the sharp-arc $O(T)$ bound, and the existing transfer gives the signed limit against periodic absolutely continuous tests. This last class does not include the indicator of a proper arc.

## 3. A uniform shift from a published fixed-shift theorem

This extends the calculation in [FZEndpointEstimates, §1](FZEndpointEstimates.md) to any fixed taper exponent $0<\theta<1/2$. It is the main external analytic step. Write $X=(4/3)^n$, $\ell=\log X$, and

$$
 M_{\theta,X}(s)=\sum_{m\le X^\theta}\mu_{\rm Mob}(m)
    (1-\log m/(\theta\ell))m^{-s},\qquad
 Z(t)=|(\zeta M_{\theta,X})(1/2+i\lambda t)|^2 .
$$

Choose a nonnegative smooth cutoff $\phi$ supported inside $(1,2)$, at least one on $[1.1,1.9]$. Put

$$
 J(v)=X^{-1}\sum_{j\in\mathbb Z}Z(j+v)\phi((j+v)/X),\qquad
 I=X^{-1}\int_{\mathbb R}Z(t)\phi(t/X)\,dt.
$$

The continuous mollified second moment gives $I\ll_{\lambda,\theta,\phi}1$, also for a slightly larger cutoff. See [Balasubramanian–Conrey–Heath-Brown, 1985](https://doi.org/10.1515/crll.1985.357.161) and its use in [Li–Radziwiłł (LR), §4](https://arxiv.org/pdf/1208.2684#page=12). For each **fixed** $v\in[0,1]$, [LR, Theorem 3](https://arxiv.org/pdf/1208.2684#page=2) with step $\lambda$ and shift $\lambda v$ gives $J(v)-I=O_v(\ell^{-3/4})$. Replacing their weight $\phi(j/X)$ by $\phi((j+v)/X)$ costs $O_v(1/X)$ after normalization, by positivity, the mean value theorem and LR with a slightly larger cutoff. The same argument works for the continuous integral. The fixed-shift estimate has not been used uniformly.

**A low-degree approximant.** Choose $\eta>0$ so $p_0=1+\eta+2\theta<2$. Use [LR, Lemma 3 and §6](https://arxiv.org/pdf/1208.2684#page=16) to replace $|\zeta|^2$ by the smooth finite sum over $mn\le X^{1+\eta}$ on this support. One may first use a smaller exponent in that lemma and extend the cutoff using rapid decay of its Mellin weight. Multiplying the uniform $O_\lambda(X^{-2/3})$ error by $|M|^2\ll X^\theta$ and summing costs $O(X^{-2/3+\theta})$ in $J$, uniformly in $v$. We take the Fourier series of the smooth finite approximant only.

For frequency $k>0$, unfold the periodization and scale the integration variable by $X$. Integrating by parts $A$ times bounds its coefficient by a constant times

$$
 \sum_{uw\le X^{p_0}}\frac{\tau(u)\tau(w)}{\sqrt{uw}}
 \left(1+X\left|\frac{\lambda}{2\pi}\log(u/w)-k\right|\right)^{-A}.
$$

Here $u,w$ are the products of one zeta and one taper index, paired according to their opposite phases. Each admits at most its divisor count in factorizations. The rescaled weights and any fixed number of their derivatives are uniformly bounded, by shifting the defining Mellin contour to the right at infinity and to the left at zero, retaining the constant residue.

Choose $p_0/2<\nu<1$ and $0<\delta<1/2$ with $p_0(1/2+\delta)<\nu$. Frequencies $k>C_\lambda\ell$ have mismatch $\gg k$. Among the remaining $O_\lambda(\ell)$ frequencies discard mismatches exceeding $X^{-\nu}$. The total discarded cost is $O(X^{-2})$ for sufficiently large fixed $A$, even using a polynomial bound for the unweighted sum.

For the rest put $R=e^{2\pi k/\lambda}$ and reduce $u/w=a/d$. Thus $|a/d-R|\ll_\lambda R X^{-\nu}$. At a given reduced fraction, summing over common factors costs at most

$$
 \frac{\tau(a)\tau(d)}{\sqrt{ad}}
 \sum_{m\le X^{p_0/2}}\frac{\tau(m)^2}{m}
 \ll_\delta \ell^4(ad)^{-1/2+\delta}.
$$

Indeed $\tau(m)^2\le d_4(m)$ and the fourfold harmonic sum is $O(\ell^4)$. For $D\le ad<2D$, we have $D\gg R$ and $d\ll\sqrt{D/R}$, so distinct fractions are separated by $\gg R/D$. There are $O_\lambda(1+D X^{-\nu})$ possibilities. Summing the two geometric series over dyadic $D$ bounds the retained coefficient by

$$
 O_{\lambda,\delta}\left(\ell^4
 \left(R^{-1/2+\delta}+X^{p_0(1/2+\delta)-\nu}\right)\right).
$$

Use conjugation for negative $k$. The first term has a geometric tail. The second saves a fixed power of $X$. Taking $K=\lceil C\log\ell\rceil$ with sufficiently large fixed $C$, we have a real trigonometric polynomial $Q_X$ of degree at most $K$ approximating $J-I$ uniformly within $O(\ell^{-2})$.

**Remez step.** At each fixed $v$, $|Q_X(v)|\le 2\ell^{-1/2}$ eventually. The sets on which this holds for every index from $n$ onward are measurable, increasing, and cover $[0,1]$. Choose $\delta_0>0$ so small that

$$
 T_{2K}(\sec(\pi\delta_0/2))
 \le \exp(2K\operatorname{arcosh}(\sec(\pi\delta_0/2)))\le\ell^{1/4}
$$

eventually, with $T_m$ the Chebyshev polynomial. One of the sets has length greater than $1-\delta_0$. [Tikhonov and Yuditskii, Theorem 1.1](https://arxiv.org/pdf/1809.09726#page=2), after changing from turns to radians, gives $\sup |Q_X|\le 2\ell^{-1/4}$ for all sufficiently late indices. In particular $J(v)=O(1)$ uniformly over **all real** $v$ by periodicity. The abstract measure argument is also in [FZShiftUniformity](../Analysis/FZShiftUniformity.lean).

## 4. Supplying the three estimates on paper

Take $b<1/18$ as in §2, and choose $0<\theta<\theta'<1/2$ and $\epsilon>0$ with

$$
 (2/3)\theta(1-2\epsilon)>6b.
$$

This is possible since the left side can approach $1/3$. On the $O(T^{2/3})$ initial indices with $j+z<T^{2/3}$, take $m_j=0$, $f_j=-1$. Even on the right face this costs $O(T^{1-6b})$. For the rest use the unique abutting shell $1.2X\le j+z<1.6X$, $X=(4/3)^n$. Set

$$
 m_j(s)=\frac{\theta'M_{\theta',X}(s)-\theta M_{\theta,X}(s)}
                  {\theta'-\theta}.
$$

The taper weight is exactly one up to $X^\theta$, then decreases linearly in the logarithm to zero. All such $t_j\gg_\alpha T^{2/3}$, so for every fixed $H$ these rectangles stay away from the pole eventually. The small-index products are identically zero.

1. **Critical line.** For a common displacement $iy$, $|y|\le HL$, the new translate is $v=z+y/(\lambda L)$. In each shell $j+v$ lies in $[1.1X,1.9X]$ eventually, uniformly. The square of the linear combination minus one is bounded by a fixed multiple of the two squares plus one. Section 3 and the cutoff plateau give $O(X)$ per shell, with constants independent of $y$ and $z$. The geometric sum is $O_\alpha(T)$.
2. **Growth.** Throughout $-1/2\le\sigma\le3/2$ at large heights the ordinary polynomial bound for $\zeta$ and the trivial sum for $m_j$ give a fixed power of $T$. For precision, Euler–Maclaurin through the $B_2$ term, with truncation $N=\lceil T\rceil$, gives a remainder $O(|s(s+1)|N^{-\sigma-1}/(\sigma+1))$, and the finite sum, pole and endpoint terms are $O_\alpha(T^{3/2})$ when $T^{2/3}\ll_\alpha |t|\ll T$. Also $|m_j|\ll_\alpha T^{3/4}$ by absolute values. Thus $P=6$ suffices. Choose any fixed $H\ge1$ with $2bH^2\ge P+6$, then take $T$ sufficiently large.
3. **Right face.** At $\sigma=3/2$ absolute convergence gives a Dirichlet series for $\zeta m_j-1$ supported on $n>X^\theta$ by Möbius inversion. Its coefficients are bounded by $\tau(n)$. Uniformly in the ordinate,
   $$
   |f_j(L+iy)|\le \sum_{n>X^\theta}\tau(n)n^{-3/2}
       \le \zeta(1+\epsilon)^2 X^{-\theta(1/2-\epsilon)}.
   $$
   Since $X\gg T^{2/3}$, the squared bound saves more than $T^{-6b}$. Summing over the lattice and adding back the initial indices proves the third line of (1).

All choices of $b,\theta,\theta',\epsilon,H$ precede the height limit. The argument needs no RH, pair correlation, gap law, or simplicity assumption. The main independent review points are the uniform shift passage in §3 and the use of both tapers on the same shell. In Lean the provider of `VerticalMoment` remains open.

## 5. Exactly two widths for the remaining problem

Fix $c>0$, $r=(\sqrt5-1)/2$. For $F_T(y)=E_\alpha(T,[0,y))/T-G_\alpha(y)$, let

$$
 B_dF_T(x)=d^{-1}\int_x^{x+d} F_T(t)\,dt,\qquad 0\le x\le1-d.
$$

The following two limits together are equivalent to FSZ Conjecture 1 at the prescribed scale.

$$
 \sup_x |B_{c/L}F_T(x)|\to0,\qquad
 \sup_x |B_{rc/L}F_T(x)|\to0.
$$

For $d,e>0$ and $d+e\le1/2$, extend any interval of length $d$ to length $d+e$ at the left or right within $[0,1]$. Subtract the added interval. If the averages for $d+e$ and $e$ are bounded by $\eta$ then the average for $d$ is bounded by $(d+2e)\eta/d$. Since $1-r=r^2$, the two limits give the same limit at each fixed width $r^n c/L$. At any fixed depth the one-sided drift is bounded by $N(T)/T+\operatorname{Lip}(G_\alpha)$, and both endpoints of $F_T$ vanish. The anchored ramp theorem bounds the limiting supremum by $r^n c/(2\pi)$. Let $n\to\infty$. Conversely a uniform bound on $F_T$ also bounds all its averages. This argument keeps the order of the two limits. An $O(1)$ bound for the averages does not suffice.

### Why one width and fixed harmonics can miss the error

Here is a test of the reduction on other finite configurations. Fix $c>0$, put $m=\lfloor L/c\rfloor$, and take $A=c/(8\pi^2)$. On the unit circle consider a counting density

$$
 N(T)+Tg_\alpha(t)+2\pi m T A\cos(2\pi mt).
$$

For large $T$ this is positive, since $g_\alpha$ is bounded and $2\pi m A\le L/(4\pi)$. It integrates to $N(T)$. Its residual is exactly $A\sin(2\pi mt)$. All fixed nonzero harmonics eventually agree with the proposed signed profile. The probability discrepancy is $O(1/L)$, and the average residual over the single width $c/L$ has supremum at most

$$
 A\frac{|\sin(\pi m c/L)|}{\pi m c/L}\ \longrightarrow\ 0.
$$

The supremum of the residual itself stays at $A$. Taking the $N(T)$ quantiles at the half-integer counting levels changes every raw prefix by at most one, so the same conclusions hold for integer point counts. For each fixed smooth test the quantile error on the signed scale is $O_f(1/T)$ by integration by parts. This example makes no assertion about the zeta ordinates. It explains why a second width matters even if a logarithmic probability bound and all the fixed modes are known.

## Source map

* [FZMetricPacket](../Analysis/FZMetricPacket.lean), [FZMetricSpectrum](../Analysis/FZMetricSpectrum.lean) and [FZMetricHeights](../Analysis/FZMetricHeights.lean) prove the almost-everywhere result directly for the actual ordinates. Neither a maximal moment bound nor a density hypothesis is assumed.
* [FZMovingHaar](../Analysis/FZMovingHaar.lean) proves the harmonic estimate and uniform probability law on the sublogarithmic range.
* [FZMovingInterval](../Analysis/FZMovingInterval.lean) and [FZSharpInterval](../Analysis/FZSharpInterval.lean) give the exact period identity, the uniform grid estimate, reflection and the moving signed limit.
* [FZVerticalMoment](../Analysis/FZVerticalMoment.lean), [FZStripTransfer](../Analysis/FZStripTransfer.lean), [FZDiskFamily](../Analysis/FZDiskFamily.lean) and [FZCommonShift](../Analysis/FZCommonShift.lean) give the implication from (1).
* [FZTwoWidths](../Analysis/FZTwoWidths.lean) and [FZEndpointBudget](../Analysis/FZEndpointBudget.lean) give the fixed-scale equivalence.
