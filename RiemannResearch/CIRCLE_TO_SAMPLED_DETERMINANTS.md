# From circle harmonics to sampled prime determinants

Source: the six user-supplied Compact Orbit statements. All counts below use
positive ordinates through the inclusive cutoff and analytic multiplicities.
RH is an assumption for the exact horizontal transfer and for the statement
about the real coordinate at every rank. The signed torus law, Fourier tail,
phase limit and prime estimates do not need it. No simplicity or random
matrix assumption is used.

## 1. Which scales are exceptional?

Write
$$
 C_T(u)=T^{-1}\sum_\rho e^{u(\rho-1/2)},\qquad
 O_T(u)=T^{-1}\sum_\rho e^{iu\gamma}.
$$
Under RH the summands coincide, even before normalization and with arbitrary
common complex weights. Thus the signed difference vanishes identically
for every real frequency. The individual limits use normalization by $T$. See [OrbitHorizontalReadout](Analysis/OrbitHorizontalReadout.lean),
in particular `weighted_transfer_of_rh` and `common_endpoint_of_rh`.

For $L=\log T$ put $w=(48.0718L^{2/3}(\log L)^{1/3})^{-1}$.
For every fixed positive $\alpha$ outside a single set of dimension zero,
$$
 \max_{0<|2\pi k\alpha|\le 2L/(1-2w)}
 \max\{|C_T(2\pi k\alpha)|, |O_T(2\pi k\alpha)|\}\ \longrightarrow\ 0
 \qquad(k\in\mathbb Z).
$$
Indeed, the projected central sum at radial cutoff zero contains every
occurrence. Its diagonal counts copies, since all phase moduli are one.
Apply [projected_saving and central_limit](Analysis/HarmonicCentralLimit.lean)
with dimension parameter zero. The maximal estimate in
[HarmonicHeightBlocks](Analysis/HarmonicHeightBlocks.lean) treats every
real cutoff by a prefix with tied heights in the same slot. The frequency
cells are pulled back under $\alpha\mapsto2\pi |k|\alpha$ in
[HarmonicCover](Analysis/HarmonicCover.lean). Conjugation handles negative
frequencies. This gives [ordinate_exceptional_zero](Analysis/CircleHarmonicLimits.lean).
Equality gives the simultaneous claim, with no further exceptional scales.
The height threshold may depend on $\alpha$.

The **minimal** common exceptional set meets every positive interval.
For a prime $p$ and integers $m,n\ge1$, set
$\alpha=(\log p)/(2\pi)\cdot m/n$. The $n$th harmonic eventually lies
in the band since its frequency is the fixed number $\log(p^m)$. The
[rational Landau limit](Analysis/ActualRationalFMZLimits.lean) gives
$$
 C_T(2\pi n\alpha)=O_T(2\pi n\alpha)
 \longrightarrow -\frac{\log p}{2\pi\sqrt{p^m}}\ne0.
$$
Already $p=2$ suffices for density. In $(a,b)$ with $0\le a<b$, take
$d=\log 2/(2\pi)$, $n>d/(b-a)$ and $m=\lfloor an/d\rfloor+1$.
Then $a<dm/n\le a+d/n<b$. The failure set lies in the dimension-zero
exceptional set above. This proves density and dimension zero together,
without claiming these resonances exhaust all failures.
See [CircleEndpointResonance](Analysis/CircleEndpointResonance.lean).

## 2. Critical Sobolev tail

Set $w_k=(1+\|k\|_\infty)^{d+2}$ and
$E(J)=\sum_{\|k\|_\infty>J}w_k|a_k|^2$.
For an integer $R\ge1$ the lattice shell
$2^jR<\|k\|_\infty\le2^{j+1}R$ has at most $(5\cdot2^j R)^d$
points. Summing the geometric series of inverse weights gives at most
$2\cdot5^d/R^2$. For real $J\ge2$ choose $R=\lfloor J\rfloor\ge J/2$.
Cauchy–Schwarz on arbitrary finite subsets and passage to the limit give
$$
 J\sum_{\|k\|_\infty>J}|a_k|\le\sqrt{8\cdot5^d E(J)}\longrightarrow0 .
$$
Adding the finite head gives absolute summability. See
[FMZCriticalSobolev](Analysis/FMZCriticalSobolev.lean).

## 3. The signed law and its precise uniformity

Let $\chi_k(x)=e^{2\pi i k\cdot x}$, $u_k=2\pi k\cdot\alpha$ and
$H=\overline{\mathbb R\alpha}$ in the unit torus. Translation invariance
of Haar measure kills precisely the characters nontrivial on $H$.
Triviality on the generating line is equivalent to $u_k=0$. Therefore
$P_\alpha f(x)=\sum_{u_k=0}a_k\chi_k(x)$.
By [TorusOrbitHaar](Analysis/TorusOrbitHaar.lean) and
[FMZTorusTranslation](Analysis/FMZTorusTranslation.lean), the exact identity is
$$
 \frac{\sum_\rho f(x+\gamma\alpha)-N(T)P_\alpha f(x)}{T}
 -\sum_k a_k\chi_k(x)m(u_k)
 =\sum_k a_k\chi_k(x)e_T(u_k).
$$
Here $e_T(0)=m(0)=0$ and for $u\ne0$, $e_T(u)=O_T(u)-m(u)$.
The value $m(u)$ is $-\Lambda(n)/(2\pi\sqrt n)$ for
$|u|=\log n$, $n\ge2$, and zero otherwise.

Put $M(X)=\sum_{0<|u_k|\le e^{-X}}|a_k|$. The right side is bounded
uniformly in $x$ by $W_T=\sum_k |a_k||e_T(u_k)|$. The exact
[critical Wiener criterion](Analysis/FMZCriticalWiener.lean) gives
$W_T\to0\iff XM(X)\to0$.
For a short proof of sufficiency under RH, split at $T^{-1/4}$ and $L/8$.
On the bottom punctured band the trivial count bound costs $O(L) M(L/4)$.
On the middle band the [real Landau bound](Analysis/FMZRealBandContour.lean)
and RH bound the normalized modes uniformly, using conjugation for negative frequencies. Every fixed nonzero mode
has the asserted limit, so dominated convergence applies after inserting
the moving band indicator. On the top band, $|u_k|\le2\pi\|\alpha\|_1
\|k\|_\infty$ forces $\|k\|_\infty\gg_\alpha L$. The trivial $O(L)$
bound and Section 2 suffice. If $\alpha=0$ the residual vanishes.
Conversely take $T=e^X$. For $0<|u|\le1/T$ the multiplier is zero
eventually and $\Re O_T(u)\ge\cos(1)N(T)/T\gg X$. Hence
$W_{e^X}\gg XM(X)$.

The active exponential floor implies the criterion. If $B>0$ each
contributing mode satisfies $\|k\|_\infty\ge(X+\log c)/B>X/(2B)$
for large $X$, so Section 2 applies. For $B=0$ the punctured set of
active modes is eventually empty.

The stronger uniform statement in [FMZCoefficientEnvelope](Analysis/FMZCoefficientEnvelope.lean)
is the attained maximum
$$
 \max_{|b_k|\le |a_k|}\left|\sum_k b_k e_T(u_k)\right|=W_T .
$$
Choose $b_k=|a_k|\overline{e_T(u_k)}/|e_T(u_k)|$ off the zero residuals
and zero elsewhere. Absolute summability justifies the equality.
Consequently the criterion is necessary and sufficient for uniformity
over these coefficient choices. One threshold works for every continuous
test dominated by the same Fourier envelope and every translate. Necessity
for the larger family does not imply necessity for the translates of one
fixed test.

## 4. Nearby ranks

Write $N=N(T)$ and $r=\ell(T)=o(\log T)$. Sorting all occurrences gives
$$
 0\le\frac1{N-r}\sum_{j=1}^{N-r}(\gamma_{j+r}-\gamma_j)
 \le\frac{rT}{N-r}=o(1)
$$
by cancellation and $N\sim T\log T/(2\pi)$. This includes ties. Each
fixed prime phase is Lipschitz in the ordinate, so the two ranks approach
each other in probability on every finite set of primes. Exhausting the
prime coordinates gives the same conclusion in the product topology.
Deleting the last $r$ starts changes bounded averages by $O(r/N)$.
For a nonconstant prime character, unique factorization gives a nonzero
log-rational frequency. The fixed-frequency sum is $O(T)$, hence its
count-normalized mean vanishes. By the character criterion the marginal
converges to prime Haar. Thus the pair converges to $(U,U)$. Independent
sampling of $J$ takes the product with a second marginal at every height.
Under RH the marked real coordinate equals $1/2$ exactly. The resulting
limit is $(1/2,U,U,V)$ with independent Haar $U,V$.
See [ActualPrimeChronologicalJointLaw](Analysis/ActualPrimeChronologicalJointLaw.lean).

## 5. The deterministic prime kernel

With $A(x)=\sum_{p\le x}\log p/p$, Mertens' estimate gives
$A(x)=\log x+O(1)$ for $x\ge1$. Hence $A(T^v)/A(T)\to v$ on $[0,1]$.
For the kernel the finite mass is $A(T)/L$. Let $F_T(v)=A(T^v)/L-v$
and $f_h(v)=e^{2\pi ih(v-1/2)}$. Integration by parts gives
$$
 K_T(h)-S(h)=f_h(1)F_T(1)-\int_0^1 f'_h(v)F_T(v)\,dv ,
 \quad S(h)=\int_0^1 f_h(v)\,dv=\operatorname{sinc}(\pi h).
$$
As $\sup |F_T|\ll 1/L$, the bound is $O((1+|h|)/L)$ uniformly for
$T>1$. The determinant is a polynomial in its entries, giving convergence
at any fixed finite set of locations. See [PrimeOnlySineKernel](Analysis/PrimeOnlySineKernel.lean).

## 6. Actual adjacent gaps and a moving two-point determinant

In $(T,2T]$ list $\gamma_1\le\cdots\le\gamma_M$ and sample uniformly
from the $M-1$ starts. With $G=L(\gamma_{j+1}-\gamma_j)/(2\pi)$,
$$
 \mathbb E G=\frac{L(\gamma_M-\gamma_1)}{2\pi(M-1)}\ll1,
$$
since the span is at most $T$ and $M\sim TL/(2\pi)$. Section 5 yields
$\mathbb E|K_T(G)-S(G)|\ll1/L$.
See [DyadicPrimeSineGap](Analysis/DyadicPrimeSineGap.lean).

Keep the finite diagonal. For the prime determinant on $\{0,h\}$,
$D_T(h)=|K_T(0)|^2-|K_T(h)|^2$, and exactly
$$
 D_T(h)-(1-S(h)^2)
 =(|K_T(0)|^2-1)-(|K_T(h)|^2-S(h)^2).
$$
At $|h|\ge1$ the two terms are together $O(|h|/L)$ by the
[modulus bound](Analysis/PrimeDeterminantGapModes.lean). At $|h|\le1$
the [curvature bound](Analysis/PrimeGramSineProfile.lean) gives
$12\pi^2 h^2/L$. Hence for all sufficiently large $T$, simultaneously
for every real $h$ and every real dilation $s$,
$$
 |D_T(h)-(1-S(h)^2)|\ll\frac{\min(h^2,|h|)}{L},\qquad
 \mathbb E|D_T(sG)-(1-S(sG)^2)|\ll\frac{|s|}{L}.
$$
Thus the mean approximation holds even for $s=s(T)=o(\log T)$.
At ties the determinant error is exactly zero. See
[DyadicPrimeDeterminantError](Analysis/DyadicPrimeDeterminantError.lean).
Both observables are tested on the **same sampled gaps**. Identifying
their underlying gap distribution with the sine–Palm law remains open.
