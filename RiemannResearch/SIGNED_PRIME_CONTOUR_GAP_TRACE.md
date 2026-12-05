# What the signed prime contour determines about actual positive gaps

The convergence of `sampledArgumentIncrement T q + primeProbeEnergy T q` to zero for every fixed positive rational width remains open. The calculation below gives a uniform error bound after retaining one horizontal contour term. All counts use the actual zeta zeros with analytic multiplicity.

The follow-up [zero-sum calculation](SIGNED_CONTOUR_ZERO_SUM.md) evaluates the Poisson smoothing of the actual pairs and rewrites the probe by the Guinand–Weil formula. It also gives a sufficient upper estimate on the squared Fourier sum in each fixed frequency band.

## Finite decomposition

Write $L=\log T$, $D=TL/(2\pi)$, and $b_i=\min(T,\gamma_i+2\pi q/L)$. There is one label $i$ per occurrence through height $T$. At regular heights set
$$
  H(t)=-\pi^{-1}\operatorname{Im}\int_{1/2}^2
                  (\zeta'/\zeta)(\sigma+it)\,d\sigma.
$$
Use its one-sided limits $H^\pm$ at zero heights. The forward argument uses $H^+$ at both endpoints, so an occurrence at the start is excluded and one at the tip is included. The existence of these limits follows from the folded contour identity, the local constancy of the count on either side, and continuity of the gamma and right-line terms. No integral through a pole is used. The jump is the sum of the analytic multiplicities of all zeros at that ordinate.

Let $H_T(q)=D^{-1}\sum_i(H^+(b_i)-H^+(\gamma_i))$, and write $V_T(q)=D^{-1}\sum_i\operatorname{Re}\operatorname{rightLandauLine}(\gamma_i,b_i,0)$. The exact signed identity is
$$
 A_T(q)=H_T(q)+2V_T(q)
$$
where $A_T(q)$ is `sampledArgumentIncrement T q`. The factor two is from the folded contour. The Landau line integrates the Euler series at real part 2.

## Terms evaluated unconditionally

Write $B(q)=\int_0^q\operatorname{sinc}^2(\pi u)\,du=q-\operatorname{sineGapMass}(q)$, and $c(q)=m\operatorname{Si}(2\pi q)/\pi$. Here $m$ is the finite part `mertensCenter` of $\sum_{n\le x}\Lambda(n)/n-\log x$, and $\operatorname{Si}(z)=\int_0^z\operatorname{sinc}(u)\,du$ with $\operatorname{sinc}(u)=\sin(u)/u$ extended at zero.

* For each fixed $q\ge0$, $L^2 V_T(q)\to q\sum_{n\ge2}\Lambda(n)^2/n^{5/2}$. The series is strictly positive. Differentiated one-point Fourier asymptotics give the coefficient for each prime power. A summable bound on the weighted modes justifies the interchange with the infinite sum even with the upper endpoint clipped.
* For the deterministic prime probe $E_T(q)$, the signed mixed term of the squared energy gives $E_T(q)=B(q)+c(q)/L+O(q/L^2)$ for $T>1$ and $q\ge0$. The error uses the integrable centered Mertens remainder and the bound on the squared Fourier error.
* The resulting trace satisfies $A_T(q)+E_T(q)=H_T(q)+B(q)+c(q)/L+O(q/L^2)$ for all sufficiently large $T$, uniformly for $q\ge0$. At fixed positive width only $H_T(q)$ can supply the required negative term of order one.
* Writing $P_T(q)$ for the normalized strict positive-gap count, the first correction is also explicit relative to the pair statistic. At fixed $q>0$,
  $$
    L\,[A_T(q)+E_T(q)-(P_T(q)-\operatorname{sineGapMass}(q))]
    \longrightarrow 2(1+\log(2\pi))q+c(q).
  $$
  This evaluates the difference of two discrepancies. The leading term of the pair discrepancy remains unknown.

## Horizontal comparison still required

The missing limit is $H_T(q)\to-B(q)$ for every positive rational $q$. By the finite contour identity it is equivalent width by width to the requested cancellation. The whole family is equivalent to [strict positive-gap pair correlation](Analysis/MontgomeryPrimeProbeEnergy.lean). Approximation by a single prime mode or a bound on the absolute right edge cannot determine this average over the two horizontal endpoints at actual zeros.

There is a precise symmetric form. Let $M_T(q)$ use $(H^+(\gamma_i)+H^-(\gamma_i))/2$ at each start and $H^+(b_i)$ at the tip. If $m_\tau$ counts all copies at ordinate $\tau$, set $C_T=\sum_\tau m_\tau^2$ and $X_T=\sum_\tau m_\tau(m_\tau-1)$. Then
$$
 M_T(q)=H_T(q)+C_T/(2D),\qquad
 M_T(q)-X_T/(2D)=H_T(q)+N(T)/(2D).
$$
The counted diagonal satisfies $N(T)/(2D)\to1/2$. Thus the requested limit holds precisely when
$$
 M_T(q)-X_T/(2D)\longrightarrow \int_q^\infty \operatorname{sinc}^2(\pi u)\,du.
$$
This leaves the excess in place. It includes distinct reflected zeros at one height as well as repeated copies of a single zero.

## Two sufficient upper estimates

Write $F_T(q)=M_T(q)-\int_q^\infty\operatorname{sinc}^2(\pi u)\,du$ using the uncorrected midpoint. The following are separate open arithmetic estimates.

1. For each $\epsilon>0$, find a **fixed** rational $0<q<\epsilon$ with $F_T(q)\le\epsilon$ eventually. Nonnegativity of the strict pair count then forces $C_T/D\to1$.
2. For every pair of **fixed** rationals $0<a<b$, show $\limsup_T(F_T(b)-F_T(a))\le0$. The initial midpoint cancels from this difference. Only the two shifted endpoints are sampled.

Together these suffice for the requested statement by the existing comparison using the nonnegative variance of physical window counts. The reduction requires no RH, GUE, PCC, or separate multiplicity hypothesis. Choosing a width that vanishes with the height would change the quantifiers in the first estimate.

## Source map

| Result | Lean declaration |
|---|---|
| Inclusive contour identity and jump | [`sampledArgumentIncrement_eq_horizontal_add_right`, `horizontalArgument_jump_copy`](Analysis/SampledHorizontalArgument.lean) |
| Euler contribution on actual occurrences | [`sampledRightLandauLine_log_sq_tendsto`](Analysis/SampledRightLandauFMZ.lean) |
| First correction of the prime probe | [`primeProbeEnergyExcess_first_correction_error`](Analysis/MontgomeryPrimeProbeFirstCorrection.lean) |
| Uniform signed expansion | [`sampledPrimeTrace_horizontal_expansion`](Analysis/SignedPrimeContourGapTrace.lean) |
| Symmetric endpoint and projected ties | [`sampledPrimeTrace_tendsto_zero_iff_midpoint_tail`](Analysis/SampledHorizontalMidpoint.lean) |
| Conditional one-sided comparison | [`sampledPrimeTrace_tendsto_zero_of_midpoint_upper`](Analysis/SignedPrimeContourShellUpper.lean) |

For the distinction between the strict pair count and projected multiplicity see [Goldston, Lee, Schettler and Suriajaya](https://arxiv.org/abs/2503.15449). For the one-point phase asymptotic see [Ford, Meng and Zaharescu](https://arxiv.org/abs/1511.06814). Neither source supplies the outstanding fixed-width horizontal estimate.
