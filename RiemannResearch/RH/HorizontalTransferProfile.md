# Horizontal energy and an explicit ordinate-to-Landau transfer profile

Write \(L=\log T\), and sample uniformly from the \(N(T)\) nontrivial zero occurrences \(\rho=\beta+i\gamma\) with \(0<\gamma\le T\). Set \(X=L|\beta-\tfrac12|\) and \(E(T)=\sum(\beta-\tfrac12)^2\). For a real frequency \(u\), write
\[
 D_T(u)=\frac1T\left|\sum_\rho e^{iu\gamma}-\sum_\rho e^{u(\rho-1/2)}\right|.
\]
The angular harmonic \(k\) at circle scale \(\alpha\) uses \(u=2\pi k\alpha\). The denominator of \(D_T\) is \(T\). The expectation below has denominator \(N(T)\).

## Two energy constants and their inputs

The published shifted mollified mean square of Conrey, Littlewood's rectangle and optimization over one-piece mollifiers give, for each fixed strike \(v\ge0\),
\[
 \limsup_{T\to\infty} S_T(v)\le F(v),\qquad
 S_T(v)=\mathbb E_T[(X-v)_+],\quad F(v)=\log\frac{1-e^{-bv}}{1-e^{-av}},
 \quad a=8/7,\quad b=22/7.
\]
The continuous value at zero is \(\log(11/4)\). The limit in mollifier length is taken after the height limit at each fixed strike. The uniform Selberg density estimate at any fixed slope below \(a\) supplies an integrable majorant. Even the classical quarter slope suffices for the unweighted second moment. [Conrey's paper](https://doi.org/10.1515/crll.1989.399.1) · [Derivation of the stop-loss profile](OptimizedHorizontalMoments20261119.md) · [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)

Let \(d\) bound the limiting upper fraction of off-line occurrences. At \(0\le s\le v\), \(S_T(s)\le S_T(v)+(v-s)\mathbb P_T(X>0)\). Thus one may use \(F(v)+d(v-s)\) below the chosen strike and \(F(s)\) above it. Integrate the envelope, using \(\mathbb E_T[X^2]=2\int_0^\infty S_T(s)\,ds\) and \(N(T)/(TL)\to1/(2\pi)\). The result for every fixed positive \(v\) is
\[
 \limsup_{T\to\infty}\frac{L E(T)}{T}
 \le\frac{vF(v)+d v^2/2+\mathrm {Li}_2(e^{-av})/a-\mathrm {Li}_2(e^{-bv})/b}{\pi}.
\]
In particular \(E(T)\ll T/\log T\). Using just \(F\) gives \(49\pi/528\). The two refinements have different source status.

| Source of the line proportion | Strike \(v\) | Strict upper bound for \(\limsup L E(T)/T\) |
|---|---:|---:|
| Pratt–Robles–Zaharescu–Zeindler, peer-reviewed, \(\kappa\ge0.417293962\) in §8 | 0.62604 | 0.283350865 |
| Lamzouri, Montgomery–Taylor proportion, \(\kappa\ge3/2-\cot(1/\sqrt2)/\sqrt2\) | 1.1643534 | 0.251275617 |

Here \(d=1-\kappa\); simple critical zeros also contribute to the critical-line fraction counted with multiplicity. These are derived upper bounds, with no assertion that the zero moments attain them. [PRZZ §8](https://arxiv.org/pdf/1802.10521#page=56) · [Lamzouri, Theorem 1.1](https://arxiv.org/html/2609.02882v2)

## Uniform transfer and the role of slope two

Zero reflection at each ordinate gives
\[
 D_T(u)\le\frac{N(T)}{T}\mathbb E_T[\cosh((|u|/L)X)-1].
\]
The two integrations of the second derivative of \(\cosh\) are finite identities for the empirical measure. For \(q\ge0\),
\[
 \mathbb E_T[\cosh(qX)-1]=q^2\int_0^\infty \cosh(qv)S_T(v)\,dv.
\]
When \(0<\lambda<a\), choose a fixed Selberg slope strictly between \(\lambda\) and \(a\). This dominates the integrand by an integrable exponential for every \(|u|\le\lambda L\). Define \(F_d(v)=\inf_{r\ge v}\{F(r)+d(r-v)\}\). The preceding stop-loss inequality holds for every fixed \(r\), hence \(\limsup S_T(v)\le F_d(v)\). Passing to the upper limit gives
\[
 \limsup_{T\to\infty}\sup_{0<|u|\le\lambda L}
   \frac{L D_T(u)}{u^2}
 \le \frac{1}{2\pi}\int_0^\infty\cosh(\lambda v)F_d(v)\,dv.
\]
The supremum is simultaneous in the frequency. If \(0<|u(T)|=o(L)\), first apply the estimate on each fixed positive \(\lambda L\) window and then send \(\lambda\downarrow0\). Each tabulated energy constant can be halved for this transfer. Thus the upper constants are respectively **0.1416754325** and **0.1256378085**, with the same strict inequalities for the limsup. This includes fixed nonzero frequencies. In particular the signed error tends to zero uniformly on any window \(|u|=o(\sqrt{\log T})\).

There is also a closed expression without the line-proportion input. The positive series for \(F(v)\) is \(\sum_{n\ge1}(e^{-anv}-e^{-bnv})/n\). Integrate it against \(\lambda^2\cosh(\lambda v)\) and use the partial fraction expansion of the cotangent. For \(0<\lambda<a\),
\[
 \lambda^2\int_0^\infty\cosh(\lambda v)F(v)\,dv
  =-1+\frac{\pi\lambda}{2}
       \left(\cot\frac{7\pi\lambda}{22}-\cot\frac{7\pi\lambda}{8}\right).
\]
Its quotient by \(\lambda^2\) tends to \(49\pi^2/528\) as \(\lambda\downarrow0\). The pole at \(8/7\) limits this particular positive envelope. For the larger band \(|u|\le2L\), the signed sums themselves admit \(D_T(u)\ll u^2/L\) by a Landau contour and short prime-interval bounds. The high-frequency part has size \(O(L)\). It supplies a signed estimate at the endpoint while the positive density theorem with one uniform slope-two constant is still open. [Sharp-height signed endpoint and its proof](SignedHorizontalTransferSlopeTwo.md)

## Finite meshes, tails, and the slope-two window

For a mesh with maximal width \(\Delta\) on \([0,R]\), let \(\omega\) bound
\(G(v)-G(t)\) when \(v\) is the left endpoint of the cell containing \(t\).
The finitely many strike estimates hold at one height threshold. Antitonicity
of \(S_T\) then gives \(S_T(t)\le G(t)+\varepsilon+\omega\) throughout the
interval. The removable singularity of \(F\) at zero cancels in a ratio of
two finite geometric sums. For \(G=F_d\), the function \(t\mapsto F_d(t)+dt\)
is nondecreasing on the positive half-line, so \(\omega=d\Delta\) suffices.

For \(0\le\lambda<a<b\) and the explicit density premise at \(b\), the
quantitative estimate at every \(|q|\le\lambda\) is
\[
 \int_0^\infty\cosh(qt)S_T(t)\,dt
 \le \int_0^R\cosh(\lambda t)G(t)\,dt
   +R\cosh(\lambda R)(\varepsilon+\omega)
   +\frac{M e^{-(a-\lambda)R}}{a-\lambda}.
\]
Here \(M\) comes from a size-biased exponential moment at \(a\). The same
\(M\) bounds the tail at every \(R\). For fixed positive \(\lambda<8/7\),
choose \(b\) strictly between \(\lambda\) and \(8/7\). A single positive
density slope, including \(1/4\), suffices for energy and sublogarithmic
frequencies. The proof of the uniform frequency theorem uses the repository's
fixed-frequency weighted overshoot at the largest allowed tilt. An ordinary
dominated-convergence argument handles the prescribed moving width.

The Lean declarations `przz_horizontalEnergy_limsup_lt` and
`przz_sublog_transfer_limsup_lt` use Conrey's fixed-strike premise,
the cumulative PRZZ bound for \(N_0(T)/N(T)\), and one uniform density slope.
The 32-term logarithm certificate at \(v=0.62604\) gives
\[
 F(v)<0.52071927305,\qquad
 \int_v^\infty F(t)\,dt<0.44999305301,\qquad
 \frac{1}{\pi}\int_0^\infty F_d(t)\,dt<0.2833508644.
\]
The transfer bound at zero tilt is half the energy bound. The rational script
below reproduces the tighter 64-term enclosures from the original note.

The slope-two specialization starts from \(r=0.6665889\) and covers
\(0\le y\le A=1.55584168\). For \(y>0\), reflection and count normalization
convert the coefficient-one count bound into the asymptotic survival cap
\(4\pi e^{-2y}\). For \(y\le7/6\) the trivial survival bound suffices.
For \(7/6\le y\le A\), the single-strike inequality already gives
\(\limsup_T\mathbb P_T(X\ge y)\le F(r)/(y-r)\le 4\pi e^{-2y}\).
At \(y=0\) the inclusive count is bounded by the total count. Thus the band
imposes no additional limiting constraint on the profiles used for the energy
certificate. A positive tail estimate at exponent two for all strikes would
require control beyond this fixed \(A\). Global uniform Selberg(2) remains open.
[Fixed-window argument](ConreyUnitSlopeTwoMicroscopicWindow.md) ·
[Conrey §5](https://doi.org/10.1515/crll.1989.399.1) ·
[PRZZ §8](https://doi.org/10.1007/s40687-019-0199-8) ·
[Baluyot, thesis Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)


There is also an extremal-law check for the limiting constraints. Put
\(a_0=8/7,\ b_0=22/7\). For \(x>0\),
\[
 F''(x)=\left(\frac{a_0}{2\sinh(a_0x/2)}\right)^2
       -\left(\frac{b_0}{2\sinh(b_0x/2)}\right)^2>0.
\]
Indeed \(z/\sinh z\) decreases for \(z>0\). The derivative \(F'\) increases
from \(-1\) to \(0\). For \(0<d<1\), put mass \(1-d\) at zero and take
survival \(\min\{d,-F'(x)\}\) on \(x>0\). Its integrated survival equals
\(F_d\). To the left of the unique strike satisfying \(-F'(r)=d\) it is the
line \(F(r)+d(r-x)\), and to the right it equals \(F(x)\).
This law satisfies the finite-window survival cap by the same strike
inequality. Consequently the supremal weighted integral permitted by these
limiting constraints is the same with the finite band added. This calculation
concerns the optimization over admissible profiles.

## Certificate for the Montgomery–Taylor input

[LamzouriStopLossCertificate](../Analysis/LamzouriStopLossCertificate.lean) takes the cumulative critical-line proportion at the full Montgomery–Taylor constant (ThmD.HD 1) as an explicit hypothesis, together with ConreyStopLossHypothesis and UniformSelbergDensity at one positive slope. The numerical lemma [montgomeryTaylor_fraction_gt_67250070367941](../Analysis/CriticalProportionClosedWindow.lean) gives \(d\le0.3274992964\) in the limiting upper fraction sense. Rounding the critical-line proportion down to 0.6725 would lose the precision needed for this certificate.

At \(v=1.1643534\), the two directed enclosures are
\[
e^{-8v/7}\le0.2642949406519,\qquad
e^{-22v/7}\ge0.0257480495595.
\]
Lean bounds the head and tail by finite polylogarithm sums of length 20 with a geometric remainder. The resulting eventual bounds are \(LE(T)/T<0.2512756162\) and \(LD_T(u)/u^2<0.1256378081\) simultaneously for \(0<|u|\le w(T)L\) whenever \(w(T)\to0\). The strict limsup constants are respectively \(0.251275617\) and \(0.1256378085\) for the energy and any eventually nonzero sublogarithmic frequency. The transfer uses the full signed sum, including all copies. See the [proof catalog](../THEOREM_CATALOG_SHARP_HORIZONTAL_20261214.md) for the distinct sharp and smooth endpoints.

## Reproducing the numerical bounds

The following pure Python certificate uses exact rational arithmetic. The alternating series for cosine and sinc bracket the independent proportion using \(z^2=1/2\); the off-line fraction is \(\cos z/\operatorname{sinc}z-1/2\). Taylor remainders for the positive exponential and the defining series for \(\mathrm {Li}_1,\mathrm {Li}_2\) give all remaining enclosures. The chosen strikes are rational and do not require certifying a numerical minimizer.

```python
from fractions import Fraction as Q
from math import factorial

def unit_exp_bounds(x):
    # Taylor through 40 with a geometric majorant for the positive tail.
    s = sum(x**j / factorial(j) for j in range(41))
    rem = (x**41 / factorial(41)) / (1 - x / 42)
    scale = 10**15
    lower = (scale / (s + rem)).__floor__()
    upper = (scale / s).__ceil__()
    return Q(lower, scale), Q(upper, scale)

def polylog_bounds(z, power):
    s = sum(z**j / j**power for j in range(1, 65))
    return s, s + z**65 / (65**power * (1-z))

def atan_bound(x, last):
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(last+1))

# Machin's identity and alternating Taylor enclosures.
pi_lower = 16*atan_bound(Q(1,5), 11) - 4*atan_bound(Q(1,239), 10)
cos_upper = sum(Q((-1)**j, 2**j * factorial(2*j)) for j in range(13))
sinc_lower = sum(Q((-1)**j, 2**j * factorial(2*j+1)) for j in range(12))
independent_offline = cos_upper/sinc_lower - Q(1,2)

def energy_cap(v, d):
    a, b = Q(8,7), Q(22,7)
    _, z = unit_exp_bounds(a*v)
    y, _ = unit_exp_bounds(b*v)
    F_upper = polylog_bounds(z,1)[1] - polylog_bounds(y,1)[0]
    I_upper = polylog_bounds(z,2)[1]/a - polylog_bounds(y,2)[0]/b
    return (v*F_upper + d*v*v/2 + I_upper) / pi_lower

assert energy_cap(Q('0.62604'), 1-Q('0.417293962')) < Q('0.283350865')
assert energy_cap(Q('1.1643534'), independent_offline) < Q('0.251275617')

# Outward-rounded rational certificates for the peer-reviewed input.
peer_energy = energy_cap(Q('0.62604'), 1 - Q('0.417293962'))
assert peer_energy < Q('0.283350864179794363')
assert peer_energy / 2 < Q('0.141675432089897182')
print('Energy < 0.283350864179794363 and transfer < 0.141675432089897182')
```
