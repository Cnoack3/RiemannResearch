# The signed prime contour on both sides of frequency one

**The sharp inequality `ZeroSumFilterBandUpper` remains open.** The signed contour determines the contribution of the smooth terms and their mixed terms unconditionally. On every fixed band of radius $b\ge1$ the filtered power is $4q^2$ plus a nonnegative horizontal Fourier energy, up to $o(1)$. On $1<|\alpha|<b$ the constant drops out entirely. The missing estimate is a bound on that horizontal energy at fixed positive width. This note extends the [zero-sum calculation](SIGNED_CONTOUR_ZERO_SUM.md). See the [main Lean file](Analysis/SignedPrimeFilterBand.lean) for the unconditional statements, the exact conditional comparison, and the axiom audits.

## Exact signed representation of the projected power

Set $L=\log T$, $D=TL/(2\pi)$, $u=\alpha L$. Define
$$
Z_T(\alpha)=\sum_{0<\gamma\le T}e^{iu\gamma},\qquad
w_q(\alpha)=4q^2\operatorname{sinc}^2(\pi q\alpha)\bigl(1+\sin^2(\pi q\alpha)\bigr),
\qquad
\mathcal B_T(q,b)=D^{-1}\int_{-b}^b w_q(\alpha)|Z_T(\alpha)|^2\,d\alpha.
$$
The sum includes every analytic copy of every actual nontrivial zero in the indicated range. Distinct roots with the same imaginary part remain distinct occurrences. Write $\operatorname{sinc}(x)=\sin(x)/x$, extended continuously at zero. The finite-height normalization is $D$, with no replacement of $D$ by the number of occurrences.

Start from the signed prime prefix $P(t)$ at frequency zero, taking the right limit at singular heights. It equals the inclusive count $N(0,t]$. For $T\ge1$, define the Abel pairing
$$
\mathcal A_u[F]=e^{iuT}F(T)-e^{iu}F(1)-iu\int_1^T e^{iut}F(t)\,dt.
$$
There are no positive zero ordinates through height one. [Abel summation](Analysis/BandContour.lean) gives $Z_T(\alpha)=\mathcal A_u[P]$. This order of operations keeps the ordinates projected. Direct evaluation of an exponential residue at $\rho=\beta+i\gamma$ with test $\exp(u(\rho-1/2))$ would introduce the factor $\exp(u(\beta-1/2))$. No hypothesis on the real parts is required for the projected identity.

Let $H^+(t)$ denote the inclusive horizontal argument from the folded contour, let $\mu$ be the smooth gamma density, and put $e(t)=\pi^{-1}\Re[(\zeta'/\zeta)(2+it)]$. The [exact split](Analysis/BandContourSplit.lean) is
$$
Z_T(\alpha)=\mathcal A_u[H^+]+\int_1^T e^{iut}\mu(t)\,dt+\int_1^T e^{iut}e(t)\,dt.
$$
The filter is applied to the square of the sum. Estimating the three squares individually would lose the mixed terms.

## The contributions that can be evaluated

* **Euler edge above one.** Write $V_T(\alpha)=\int_1^T e^{iut}e(t)\,dt$. The [kernel estimate](Analysis/BandEulerKernel.lean) treats the near-resonant integers around $e^{|u|}$ separately from the remaining frequencies. It gives $|V_T(\alpha)|\ll1/(|\alpha|L)$ for $|\alpha|\ge1$. The [weighted difference of the two powers](Analysis/BandEuler.lean) satisfies
  $$
  D^{-1}\int_S w_q(\alpha)\left||Z_T(\alpha)|^2-|Z_T(\alpha)-V_T(\alpha)|^2\right|\,d\alpha\ll L^{-1}
  $$
  uniformly in $q$ and every measurable $S\subseteq\{|\alpha|\ge1\}$. This bound includes the mixed term and holds for unbounded $S$.
* **The central mass.** Write $F_T(\alpha)=\frac{L}{2\pi}\int_0^T e^{iut}\,dt$. The normalized power of this flat density concentrates at zero. On every fixed positive band, both the [weighted flat square](Analysis/BandFlatLimit.lean) and the [real mixed product](Analysis/BandFlatMixed.lean) of $Z_T$ and $F_T$ converge, after dividing by $D$, to $w_q(0)=4q^2$. The exact algebraic identity for $|Z_T-F_T|^2$ therefore subtracts one copy of $4q^2$.
* **The continuous contour density.** By vertical Stirling, $\mu(t)+e(t)=\log(t)/(2\pi)+O(1)$ for $t\ge1$. The integral of $(\log t-\log T)^2$ from 1 to $T$ is at most $2T$. [Plancherel](Analysis/BandPlancherel.lean) gives a [normalized squared Fourier error](Analysis/BandBulk.lean) of $O(L^{-2})$ on replacing the continuous term by $F_T$, uniformly in the radius. The [logarithmic bound](Analysis/BandBound.lean) for the total power suffices to control the product of the two errors. This yields $O_{q,b}(L^{-1/2})$ agreement of the [flat-centered and horizontal Abel energies](Analysis/BandHorizontal.lean).
* **The endpoints.** The [inclusive horizontal prefix](Analysis/BandHorizontalPrefix.lean) is $O(L)$ on $[1,T]$. The endpoint terms in $\mathcal A_u[H^+]$ may therefore be removed from the normalized square [with a vanishing error](Analysis/BandHorizontalTransform.lean), retaining the integral multiplied by $-iu$.

Define the remaining nonnegative energy by
$$
\mathcal H_T(q,b)=\frac{8L}{\pi T}\int_{-b}^b
\sin^2(\pi q\alpha)\bigl(1+\sin^2(\pi q\alpha)\bigr)
\left|\int_1^T H^+(t)e^{i\alpha Lt}\,dt\right|^2d\alpha.
$$
Here $H^+(t)$ is a function of physical height. It is distinct from the sampled increment $H_T(q)$ in the [original trace](SIGNED_PRIME_CONTOUR_GAP_TRACE.md). The [unconditional conclusions](Analysis/SignedPrimeFilterBand.lean) are
$$
\mathcal B_T(q,b)-\mathcal H_T(q,b)\longrightarrow 4q^2,\qquad
\bigl[\mathcal B_T(q,b)-\mathcal B_T(q,1)\bigr]
-\bigl[\mathcal H_T(q,b)-\mathcal H_T(q,1)\bigr]\longrightarrow0.
$$
The second formula controls the difference of the two energies in the shell. Neither shell energy has been shown to vanish. In the sine model the shell has positive mass for $q>0$ and $b>1$.

## The sharp comparison still required

Write $Y_*(q)=q+2\int_0^q\operatorname{sineGapMass}(v)\,dv$, the sine prediction for the complete second moment. The full target is $8Y_*(q)-Y_*(2q)$. The [spectral model identity](Analysis/BandSpectral.lean) separates its unit atom at zero from the continuous density $\min(|\alpha|,1)$. Consequently `ZeroSumFilterBandUpper` is equivalent to the following **open** estimate for every fixed $q\in\mathbb Q_{>0}$ and every fixed $b\ge1$,
$$
\limsup_{T\to\infty}\mathcal H_T(q,b)\le
8Y_*(q)-Y_*(2q)-4q^2 =\int_{\mathbb R}w_q(\alpha)\min(|\alpha|,1)\,d\alpha .
$$
The right-hand side integrates the entire model spectrum. Lean encodes the limsup bound as an eventual upper bound with arbitrary $\epsilon>0$ so the statement has no tacit boundedness premise. The implication to $A_T(q)+E_T(q)\to0$ is conditional on this bound. The inequality is a second moment of the horizontal argument at frequencies increasing with $\log T$. Controlling the Euler edge at these frequencies does not give that moment.

Here are two other precise approaches to the same problem.

1. A [sufficient interval comparison](Analysis/BandSpectral.lean) uses the unweighted folded spectrum $(|Z_T(x)|^2+|Z_T(-x)|^2)/D$ at $x\ge0$. On each fixed $[a,c]\subseteq[0,1]$ ask for an asymptotic integral upper bound $\mathbf1_{a=0}+c^2-a^2$. On each fixed $1\le a<c$ ask for the bound $2(c-a)$. Both arithmetic inputs are open for the raw projected statistic in this development. Positivity and a finite partition integrate against every $w_q$ without a pointwise convergence hypothesis.
2. A [finite correlation of signed contour counts](Analysis/BandMesh.lean) approximates the band energy to within $24qb\log T/T^2$ eventually, simultaneously for all $q,b\ge0$. The signed cosine kernel is retained. This gives an exact equivalent upper-bound problem on finite adaptive sums. The [truncation estimate](Analysis/BandContourTruncation.lean) concerns only the Euler edge. The other sides of the contour must still be supplied. Rounding the truncated prefix uses exact values of those other sides.

## A restricted range where the inequality holds

The [finite estimate](Analysis/BandBound.lean) gives $\mathcal B_T(q,b)\le 12\pi bq^2Y_T(1)$ for $b\ge1$, where $Y_T(1)$ is the actual unit-window second moment. The established Lean bound $Y_T(1)\ll\log T$ proves the sharp model inequality with no additive error whenever $bq\log T\le c$ for a sufficiently small absolute $c>0$ and large $T$. This range permits $b>1$ but forces $q$ to shrink. It cannot establish the assertion at a fixed positive rational width.

[Goldston, Lee, Schettler and Suriajaya, Propositions 1–2 and §6](https://arxiv.org/pdf/2503.15449) give a bounded unit-width moment unconditionally in the literature. The corresponding `ShortWindowSecondMomentUpper` is an explicit input to the Lean lemma that enlarges the restricted range to $bq\le c$. Even this enlarged range cannot send $b$ arbitrarily high at the same fixed positive $q$. No such premise is used for the unconditional contour identities, the Euler bound, or the central-mass calculation.
