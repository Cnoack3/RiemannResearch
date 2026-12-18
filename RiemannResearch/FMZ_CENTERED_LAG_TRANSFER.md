# Centered FMZ bands and sparse lag-two reconstruction

## Scope and sources

This note develops Christian Noack's proposed refinement of commit
[541a944830d595694a35ce4fe0152ca1f4927a9f](https://github.com/Cnoack3/RiemannResearch/commit/541a944830d595694a35ce4fe0152ca1f4927a9f).
The main exact inputs are `Balanced.centered`, `Balanced.abs_cross`,
`Balanced.variance`, `parseval`, `reading_bound`, `band_error`, and
`wave_center`. The existing `PrimeWordTowerMoments.signedExpansion` and
`sparseError` already preserve the two signed prime-supported linear errors.

The working base `303f3c197df1aa97c34a7f37415b72560f99f0dd` also contains
`FMZSievedBands.sieved_reading`, proved from the internal sieved Landau
estimate. This improves the same masked reading; it does not change the
observable. It supplies the additional logarithmic saving needed at square
height. RH is an explicit hypothesis. No simplicity, pair correlation,
independence, or twin-prime hypothesis is used for reconstruction.

The classical analogue is the Landau--Gonek formula recorded in
J. Kaczorowski, A. Languasco, and A. Perelli, *A note on Landau's formula*,
Funct. Approx. Comment. Math. 28 (2000), 173--186, equations (2)--(3):
<https://www.dei.unipd.it/~languasco/lavoripdf/R12.pdf>.
The formalized application below uses the repository's internal provider.

## 1. Exact centering and the optimal variance bound

Let a finite nonnegative matrix w have equal row and column marginals p,
where sum_i p_i=1. For complex readings z_i define

\[
m=\sum_i p_i z_i,\qquad
Q_w(z)=\sum_{i,j}w_{ij}\operatorname{Re}(z_i\overline{z_j}),\qquad
V_p(z)=\sum_i p_i|z_i-m|^2.
\]

Setting a=m in `Balanced.centered` gives the exact identity

\[
Q_w(z)-|m|^2=Q_w(z-m).
\]

Applying `Balanced.abs_cross` to z-m proves

\[
\boxed{|Q_w(z)-|m|^2|\le V_p(z).}
\]

For any reference a, the variance identity preserves the useful saving:

\[
V_p(z)=\sum_i p_i|z_i-a|^2-|m-a|^2.
\]

Equivalently, retaining the original disagreement loss,

\[
Q_w(z)-|m|^2
=V_p(z)-\frac12\sum_{i,j}w_{ij}|z_i-z_j|^2.
\]

The constant one is sharp: take p=(1/2,1/2), z=(1,-1). The identity coupling
gives +V and the transposition coupling gives -V.

The argument is pointwise. It remains valid for any frequency-dependent
choice w(theta) having the same fixed marginals p at each theta. No
independence or fixed matching is required. Integration requires measurability
or integrability of the observable being tested; arbitrary nonmeasurable
choices are not assigned a meaningful Fourier integral.

## 2. Parseval and the band-to-prefix error

Write e(t)=exp(2 pi i t), and, for a finite support s,

\[
Z_i(\theta)=\sum_{n\in s}b_i(n)e(n\theta),\qquad
M(\theta)=\sum_i p_iZ_i(\theta)=\sum_{n\in s}m(n)e(n\theta).
\]

For any reference coefficients a(n), normalized Haar integration and Parseval
give the exact integrated variance

\[
\mathcal V
=\sum_i p_i\sum_{n\in s}(b_i(n)-m(n))^2
=\sum_i p_i\sum_{n\in s}(b_i(n)-a(n))^2
 -\sum_{n\in s}(m(n)-a(n))^2.
\]

Consequently

\[
\int|Q_{w(\theta)}(Z(\theta))-|M(\theta)|^2|\,d\theta\le\mathcal V.
\]

Every bounded measurable test of modulus at most one has error at most
$\mathcal V$. This includes every Fourier character, simultaneously. Because
w(theta) need not be even, the band field's Fourier coefficient may be complex;
the result bounds its full complex modulus, including its imaginary part.

For equal height bands, let H=KD, p_i=1/K, and

\[
b_i(n)=\frac{(i+1)D\,u_{(i+1)D}(n)-iD\,u_{iD}(n)}D,
\qquad u_T(n)=\operatorname{reading}(T,n).
\]

The identity `band_center` telescopes exactly to m(n)=u_H(n).
Under RH, the requested commit proves, for 2<=n<=X and endpoints at most X^2,

\[
|b_i(n)-1_{\mathbb P}(n)|\le\eta,
\qquad \eta=\frac{2CX\log X}{D}.
\]

Thus, if |s|<=X,

\[
\boxed{\mathcal V\le |s|\eta^2
\le\frac{4C^2X^3\log^2X}{D^2}.}
\]

The precise vanishing condition is D/(X^(3/2) log X)->infinity. A fixed
lower multiple of X^(3/2) log X gives only bounded error. At H=X^2=KD,
the vanishing condition is K=o(sqrt(X)/log X).

This comparison is with the squared common prefix. Passing from that prefix
to the prime polynomial is a separate step.

## 3. Exact lag extraction and prime sparsity

For real b, finite Fourier orthogonality gives

\[
\widehat{|\sum_{n\in s}b(n)e(n\theta)|^2}(h)
=\sum_{\substack{n\in s\\n+h\in s}}b(n)b(n+h),\qquad h\ge0.
\]

Both endpoints must belong to the support. For s={2,...,N}, h=2,
the starting set is I={2,...,N-2}; an empty interval is allowed.
The prime coefficient is exactly

\[
T_2(N)=\#\{p:p,p+2\text{ prime},\ p+2\le N\}.
\]

Set a_n=1_P(n), u_n=u_H(n), and r_n=u_n-a_n. The complete signed identity is

\[
\widehat{|M|^2}(2)-T_2(N)=L_2+R_2,
\]

\[
L_2=\sum_{n\in I}\bigl(a_nr_{n+2}+a_{n+2}r_n\bigr),\qquad
R_2=\sum_{n\in I}r_nr_{n+2}.
\]

If |r_n|<=epsilon on the support, injectivity of the two endpoint maps gives

\[
|L_2|\le\varepsilon\left(\sum_{n\in I}a_n+\sum_{n\in I}a_{n+2}\right)
\le2\pi(N)\varepsilon,\qquad |R_2|\le N\varepsilon^2.
\]

Therefore

\[
\boxed{|\widehat{|M|^2}(2)-T_2(N)|
\le2\pi(N)\varepsilon+N\varepsilon^2.}
\]

For the actual prefix, epsilon=C X log X/H. Chebyshev's unconditional bound
pi(X)=O(X/log X) gives

\[
O(X^2/H)+O(X^3\log^2X/H^2).
\]

At H=X^2, the quadratic term vanishes but the linear budget is only O(1).
Indeed the envelope alone allows r_n=c log X/X, whose prime-supported linear
sum has a nonzero limit. This is a limitation of that estimate, not a claim
about the actual zero readings. In this regime the exact condition for a
vanishing prefix error is L_2=o(1), since R_2=o(1) is already available.

## 4. The internal sieved improvement closes the square-height estimate

The additional theorem `sieved_reading` states that, for all sufficiently large
real Y, uniformly for Y<=n<=3Y and for H=0 or H>=9 satisfying
log(H+3)<=4 log Y,

\[
|H(u_H(n)-a_n)|\le C_1Y\bigl(1+\log\log(3Y)\bigr).
\]

It follows from `SievedPrimeLandau.sieved_landau_band`. Zeros retain their
analytic multiplicities. The theorem has RH as its sole domain hypothesis.

On a multiplicative block, at H=X^2 this supplies epsilon_1=O(B(X)/X),
where B(X)=1+loglog(3X). Prime sparsity then gives

\[
O(B(X)/\log X)+O(B(X)^2/X)=o(1).
\]

For the complete support {2,...,X}, a low/high split avoids applying a
large-integer theorem to small n. Let M=floor(sqrt(X)). Retain the global rough
error epsilon_0=C_0 log X/X. For starts n>M, apply `sieved_reading` with its
local scale Y=n or Y=n+2. Since Y>M, integer arithmetic gives
X+1<=Y^2. For X>=1, this yields

\[
X^2+3\le Y^4,\qquad \log(X^2+3)\le4\log Y.
\]

The local scales tend to infinity, so the sieved theorem applies eventually,
and both errors are at most epsilon_1=C_1 B(X)/X. The finite mixed-error lemma
preserves all three budgets:

\[
\boxed{|\widehat{|M_H|^2}(2)-T_2(X)|
\le2M\varepsilon_0+2\pi(X)\varepsilon_1+X\varepsilon_0^2.}
\]

The result is

\[
O\!\left(\frac{\log X}{\sqrt X}
 +\frac{1+\log\log(3X)}{\log X}
 +\frac{\log^2X}{X}\right)=o(1).
\]

Thus the stronger result uses an existing internal analytic provider in the
working base. It does not follow from the coarser rectangular estimate alone.
The formalized result applies to every sufficiently large natural cutoff X,
not only a cofinal subsequence. The exact square-root cutoff is handled using
`Nat.sqrt` and its integer square inequalities.

### Comparable square heights: paper-level extension

The same estimates work uniformly on a fixed strip
$aX^2\le H\le bX^2$, where $0<a\le b<\infty$.
Put $A=\max(1,\sqrt b)$ and $q=(b+3)^{1/4}$. Apply the rough
`reading_bound` at the larger frequency scale $AX$ and split at
$M=\lceil q\sqrt X\rceil$. Eventually

\[
\varepsilon_0\le\frac{2CA}{a}\frac{\log X}{X},\qquad
\varepsilon_1\le\frac{C_1}{a}\frac{1+\log\log(3X)}{X}.
\]

For each high frequency $n>M$, the inequality
$n^4\ge(b+3)X^2\ge H+3$ gives the local sieved height condition.
Writing $R_X=1+\log\log(3X)$ and using
$\pi(X)\le2\log(4)X/\log X$ eventually, the mixed error is at most

\[
\frac{4CAq}{a}\frac{\log X}{\sqrt X}
+\frac{4CA}{a}\frac{\log X}{X}
+\frac{4\log(4)C_1}{a}\frac{R_X}{\log X}
+\frac{4C^2A^2}{a^2}\frac{\log^2X}{X}=o(1).
\]

This covers $H\sim X^2$ and the more general $H\asymp X^2$.
The current Lean endpoint declarations specialize to the exact height
$H=X^2$; the displayed uniform extension is a paper-level deduction from
those same analytic estimates. Applying the band estimate at scale $AX$
also preserves the stated width condition up to fixed constants.

## 5. Combined transfer and twin-count implications

For every integrable frequency-dependent balanced choice, let C_X denote its
lag-two Fourier coefficient. The finite total estimate is

\[
\boxed{|C_X-T_2(X)|\le\mathcal V
 +2\pi(X)\varepsilon+X\varepsilon^2.}
\]

The mixed-error expression replaces the last two terms when using the
sieved improvement on a full prefix. Hence H=X^2 and
D/(X^(3/2) log X)->infinity give C_X=T_2(X)+o(1), uniformly over balanced
couplings satisfying the stated integrability condition.

Eventually the error is less than 1/2. The unique integer within 1/2 of
Re(C_X) is exactly T_2(X), equivalently T_2(X)=round(Re(C_X)). The imaginary
part tends to zero as well.

These are reconstruction and transfer statements. Infinite twin primes require
an unbounded count. Equivalently one can prove unbounded real lag coefficients,
or a strict surplus above 1/2 on cofinally many escaping blocks. Positivity of
an arbitrarily long prefix alone does not supply new twins, since an old pair
can remain in every prefix. Even an O(1) transfer suffices to preserve
unboundedness. The remaining arithmetic obligation is a signed lower bound.

The repository already recovers exact finite constellations using nonlinear
thresholds at height A X log X. The new contribution here is control of the
linear lag-two Fourier statistic and of frequency-dependent balanced pairings.

## 6. Declaration map and verification discipline

- `FMZCenteredBands`: exact centering, sharp variance bound, real and complex
  integrated tests, and exact finite Fourier extraction with both endpoints.
- `FMZSparseLag`: injection into prime support, sparse finite error, exact
  quadratic remainder after retaining the signed linear error, Chebyshev
  normalization, and mixed rough/sharp finite budgets.
- `FMZBandLagTransfer`: specialization to the actual RH prefix and bands,
  complex lag-two transfer, conditional limit composition, unique integer
  recovery, and the precise remaining dyadic twin criterion.
- `FMZSievedLagRecovery`: `raw_pair_square_recovery` on multiplicative blocks;
  `full_prefix_reading_bounds`, `smallPrefixSqrtBudget_zero`, and
  `full_prefix_square_recovery` on the full prefix at every natural square
  cutoff; `balanced_lag_square_recovery` and
  `balanced_lag_square_integer_recovery` for the actual balanced field.

Finite identities, inequalities, and rate specializations must be distinguished
from one another when reporting kernel verification. A successful generic
limit theorem verifies the implication from its displayed rate hypotheses.
Only an actual provider theorem discharges those hypotheses for zero readings.
All acceptance jobs for this development are submitted serially through Bazel
with BuildBuddy; the final checkpoint validates the integrated project before
publication. The terminal checkpoint receipt identifies the published SHA.
