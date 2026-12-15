# Lower bounds on the middle interval

**Positive-gap PCC remains open.** For the actual zeta zeros Lean bounds the
sum of the relative shortages on every doubling chain. A fixed width can
still be exceptional. With the published second-moment estimate of Fujii
as a separate input, a lower bound on the middle interval alone implies
PCC, including the signed comparison in [the earlier three-interval
criterion](SignedPrimeCancellation.md).

## The remaining target

Set $L=\log T/(2\pi)$, $D=TL$ and $\nu=N(T)/D$. Sum over all occurrences
through height $T$, including analytic multiplicity. Write

$$
 P_T(r)=D^{-1}\#\{(i,j):0<L(\gamma_j-\gamma_i)\le r\},\qquad
 M_T(r)=P_T(2r)-P_T(r),\qquad
 G(r)=\int_0^r(1-\operatorname{sinc}^2(\pi x))\,dx.
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ with its continuous value at zero.
For every **fixed positive rational** $r$ the open inequality is

$$
 \boxed{M_T(r)\ \ge\ G(2r)-G(r)-o(1).}
$$

The comparison counts gaps in $(r,2r]$. It uses all ranks and no
equal-ordinate pairs. The allowance means that for each $\varepsilon>0$
the inequality with $\varepsilon$ holds for every sufficiently large real
height. The threshold can depend on $r,\varepsilon$.

The proof below separates the results with no analytic premise from the
two uses of the argument second moment. The latter is unconditional in
the literature. The Lean proofs that use it take an explicit hypothesis.

## 1. A uniform bound on the sum of the shortages

Use $a_n=\Lambda(n)/(n\log T)$, $f_n=2\pi\log n/\log T$ and
$\Phi_T(u)=\sum_{n\le T} a_n e^{iuf_n}$. Set $m_T=\Phi_T(0)$ and define

$$
 A_T(r)=\frac{\nu^2}{m_T^2}\int_r^{2r}
   (m_T^2-|\Phi_T(u)|^2)\,du.
$$

This uses the actual intensity $\nu$ at finite height. The formula is
read with the Lean zero-division convention if $m_T=0$.
[The prime comparison](../Analysis/MontgomeryPrimeMiddleComparison.lean)
gives $0\le A_T(r)\le \nu^2 r$ and $A_T(r)\to G(2r)-G(r)$ at fixed
$r>0$. Thus $A_T(r)$ can replace the model in the boxed target.
The integrand is the full sum of
$a_na_m(1-\cos(u(f_n-f_m)))$ over prime-power pairs.

Let $r_j=2^j a$, $a>0$, and define the energy and its normalization

$$
 E_T(x)=\frac1D\sum_{i,j}(x-L|\gamma_i-\gamma_j|)_+,\qquad
 H_T(x)=E_T(x)/x^2.
$$

For **every** $T>1$ and finite chain, `primeShortage_chain` and
`middleShortage_chain` give

$$
 \sum_{j<N}\left(\frac{A_T(r_j)-M_T(r_j)}{r_j}\right)_+
 \le \sum_{j<N}\left(\nu^2-\frac{M_T(r_j)}{r_j}\right)_+
 \le 10H_T(a)+4\nu^2\frac{r_N-a}{D}.
$$

[The quantitative floor](../Analysis/MontgomeryMiddleFloor.lean)
uses the shifted support of length $T+x/L$, which gives
$H_T(x)\ge\nu^2/(1+x/D)\ge\nu^2(1-x/D)$.
The last term in the bound is the exact geometric sum of the losses
from this linear lower estimate at $4r_j$. The unit-width moment and
the dyadic energy contraction bound $H_T(a)$ uniformly in $a\ge1$
at all sufficiently large heights.

Consequently one constant $C$ works simultaneously for **every** $a\ge1$
and every $N$ with $2^Na\le D$ at such heights. At most $C/\eta$ indices
on a chain can satisfy $M_T(r_j)\le(\nu^2-\eta)r_j$. This controls the
number of exceptions. They may recur at the same fixed width at all
heights.

## 2. The finite translation identity

Suppress $T$. Let $W_h(t)$ count occurrences in $[t,t+h/L)$, with
the list fixed through $T$. Integrate over the entire real line. Then
$E(h)=T^{-1}\int W_h(t)^2\,dt$. For $x\ge h\ge0$ put

$$
 J(x,h)=\frac1T\int_{\mathbb R}
   (W_h(t)-W_h(t+x/L))^2\,dt.
$$

The [translation identity](../Analysis/MontgomeryWindowTranslationLoss.lean)
is
$$
 E(x+h)+E(x-h)+J(x,h)=2E(x)+2E(h).
$$

For $x=h$ this gives $H(h)-H(2h)=J(h,h)/(2h)^2$.
Write $c_T=D^{-1}\#\{(i,j):\gamma_i=\gamma_j\}$, including all
coincident copies, and $F(x)=c_T+2P_T(x)$. This is the right slope
of $E$ at $x>0$. The two nonnegative errors are

$$
 B_-(x,h)=hF(x)-E(x)+E(x-h),\qquad
 B_+(x,h)=E(x+h)-E(x)-hF(x).
$$

Their sum is $2E(h)-J(x,h)$. For $2h\le x$ the exact recursion is
$$
 B_\pm(x,2h)+J(x\pm h,h)=2B_\pm(x,h)+2E(h).
$$

Let $H_j=H(r_j)$, $V_0=2H_0$, $V_{j+1}=(V_j+H_j)/2$ and
$S_j=V_j+H_j$. Then $B_\pm(x,r_j)\le r_j^2 V_j$ for $x\ge r_j$.
At $x=r_j$ the resulting [slope estimate](../Analysis/MontgomeryDyadicSlopeControl.lean)
is

$$
 \left|\frac{F(r_j)}{2r_j}-H_{j+1}\right|\le S_j-S_{j+1}.
$$

The atom cancels from $2M_T(r_j)=F(2r_j)-F(r_j)$. With
$R_j=S_j+2S_{j+1}+H_{j+1}$ this gives

$$
 \left|\frac{M_T(r_j)}{r_j}-H_{j+2}\right|
 \le R_j-R_{j+1},\qquad 0\le R_j,\quad R_0\le 10H_0.
$$

The [sum of these absolute errors](../Analysis/MontgomeryMiddleInterval.lean)
is bounded by $10H_0$ even without a restriction on the last width.

## 3. Why one interval suffices

Write $d_T(x)=(2/x)\int_0^x(G(u)-P_T(u))\,du$. The exact difference
$d_T(2x)-d_T(x)$ is $(2/x)$ times the integrated middle shortage
$\int_0^x[G(2u)-G(u)-M_T(u)]\,du$ **with its sign**.
[Finite rational meshes](../Analysis/MontgomeryMiddleAverage.lean)
give $d_T(2x)\le d_T(x)+o(1)$ from the sharp lower bound. The averaged
inequality alone suffices for the next step.

* For the small endpoint, positivity gives $d_T(y)\le\pi^2y^3/18$.
  Iterate from $y=x/2^k$ to obtain an arbitrarily small upper error.
* For the large endpoint, it suffices that for each rational $x>0$ and
  tolerance $\varepsilon>0$ there exists one integer $k\ge0$ with
  $d_T(2^kx)\ge-\varepsilon$ eventually. Iterating up to that width bounds
  $d_T(x)$ from below. Both iterations are finite and fixed before the
  height tends to infinity.

Thus $d_T(x)\to0$ on the positive rationals, which is equivalent to PCC.
[The exact equivalence](../Analysis/MontgomeryMiddleCriterion.lean)
with the lower test and this endpoint has no external premise.

For the endpoint, [Fujii's estimate in GLSS I, Proposition 2 (5.6)](https://arxiv.org/pdf/2503.15449#page=4)
gives the argument moment upper bound used by the repository.
[The endpoint transfer](../Analysis/MontgomeryMiddleFujii.lean) yields
$E_T(x)\le x^2+C\log(x+2)$ eventually at each fixed $x\ge1$.
The sine second moment is at least $x^2$, and $c_T\ge\nu\to1$.
The identity $E_T(x)-E_*(x)=x(c_T-1-d_T(x))$ therefore supplies the
required lower endpoint by taking $x$ large. The same input and the
averaged lower test give the GLSS horizontal, simple critical and simple
count asymptotics. No density-one hypothesis is assumed.

## 4. Absolute error at large fixed widths

The same logarithmic envelope gives more than a relative bound. For
$1\le a\le2$ and fixed $j$, $E_T(r_j)\le r_j^2+C(j+3)$ eventually.
The recursion in section 2 gives

$$
 r_j^2 V_j+2C(j+4)\le r_j^2+(2+14C)r_j.
$$

Use the shifted mean lower bound $E_T(2r)\ge4r^2-r$ and the two
secants at $r$ to deduce $|F(r)-2r|\le3+14C$. Consequently
[the middle mass satisfies](../Analysis/MontgomeryMiddleBoundedError.lean)
$|M_T(r)-r|\le3+14C$ eventually for each fixed $r\ge1$.
The constant is common to the widths. The height thresholds may vary.

For the previous three-interval shortfall $\mathcal S_T$ and its
quintic correction $Q_T$, write $f_T(x)=F(x)-2x$. The
[exact signed relation](../Analysis/MontgomeryMiddleShellError.lean) is

$$
 2\mathcal S_T(r)=32f_T(r)-12f_T(2r)+f_T(4r)
      -21c_T+2(Q_T(r)+12r).
$$

It gives a common additive upper bound at fixed widths $r\ge1$ under
the same Fujii premise. A common constant still permits a persistent
positive error at a specified width. The sharp middle lower comparison
and the original vanishing upper error remain open.
