# Reciprocal-weighted actual zero marks

Let \(c\) range over the positive occurrences of nontrivial zeta zeros. An occurrence consists of a root \(\rho_c=\beta_c+i\gamma_c\), \(\gamma_c>0\), and an index in its analytic multiplicity fiber. Two different roots at the same ordinate and repeated copies of the same root remain separate labels. Write \(d_c=\beta_c-\tfrac12\).

## The law and its truncations

Set
\[
 w_c=\gamma_c^{-2},\qquad W=\sum_c w_c,\qquad
 \mu\{c\}=\frac{w_c}{W}.
\]
The positive zero count supplies at least one occurrence. Riemann–von Mangoldt gives \(N(t)\le t\log t\) for all sufficiently large \(t\). For those \(T\), integrating \(2/t^3\) from each omitted height to infinity gives
\[
 0\le \tau(T):=\sum_{\gamma_c>T}w_c
   =2\int_T^\infty\frac{N(t)-N(T)}{t^3}\,dt
   \le \frac{2(\log T+1)}{T}.
\]
Local finiteness handles the initial segment, hence \(0<W<\infty\). The Lean proof uses the corresponding finite inequality uniformly over *all* finite subsets of the tail. It uses the repository's actual zero-count theorem without an external numerical count hypothesis.

The joint mark is \((\gamma_c,\beta_c)\). Every actual positive occurrence has strictly positive probability, and each open neighborhood of its absolute mark \(|d_c|\) has mass at least \(w_c/W\). Conjugation supplies the same real part for every negative-height zero. The real interval \(0<\beta<1\) contains no real zeta zeros. This proves the existing predicate \(\texttt{CoversActualHorizontalMarks}\) for this law.

For \(N(T)>0\), let \(\mu_T\) condition \(\mu\) on \(\gamma\le T\). Its weights there are \(w_c/(W-\tau(T))\). Splitting an event into its included and omitted parts gives
\[
 \sup_B|\mu_T(B)-\mu(B)|=\mu\{\gamma>T\}=\frac{\tau(T)}{W}.
\]
The omitted set attains equality. The same bound controls every pushforward, including the joint marked law.

## Exact contour energy

Use the right-continuous cumulative energy
\[
 H(t)=\sum_{0<\gamma_c\le t}d_c^2,\qquad
 P(T)=\sum_{0<\gamma_c\le T}w_cd_c^2,\qquad
 E=\int d_c^2\,d\mu(c).
\]
Integrating \(2t^{-3}\) from each included ordinate to \(T\) gives, for \(T>0\),
\[
 P(T)=\frac{H(T)}{T^2}+2\int_0^T\frac{H(t)}{t^3}\,dt .
\]
A copy with \(\gamma_c=T\) contributes its full weight through the boundary term. The cumulative energy vanishes below the first ordinate.

Choose \(A>0\) with empty positive cutoff. At a regular \(t\ge A\), let \(R_A(t,u)\) denote the full signed Mellin contour residual. The repository's fixed-height curvature theorem gives
\[
 H(t)=\lim_{u\to0,\ u\ne0}\frac{2 R_A(t,u)}{u^2}.
\]
Set this curvature to zero below \(A\). The exceptional ordinates form a countable set, so the curvature can replace \(H\) inside the height integral. At any singular upper endpoint the boundary term remains \(H(T)/T^2\). Since \(0\le H(T)\le N(T)/4\), that boundary tends to zero. The infinite-height identity, as an improper integral, is
\[
 WE = 2\int_0^\infty\frac{H(t)}{t^3}\,dt
     = 2\int_0^\infty \frac{\text{signed contour curvature at }t}{t^3}\,dt ,
 \qquad
 0\le E-\frac{P(T)}W\le\frac{\tau(T)}{4W}.
\]
The curvature limit is taken at fixed regular height. This derivation uses its almost-everywhere identification before integrating.

There is a finite upper estimate as well. Write \(X(T)=\lceil T^2/\sqrt{\log T}\rceil\) and let \(U_A(T)\) be the prescribed signed score at \(X(T)\) plus the Chebyshev right-edge error radius. For regular \(T\ge\max(A,2)\),
\[
 WE \le \frac{4}{A^2}U_A(T)+\frac{\tau(T)}4 .
\]
Indeed \(H(T)/4\le U_A(T)\) by the reciprocal contour bound, and every included weight is at most \(A^{-2}\). This is an upper bound on the entire second moment using a single regular cutoff.

## What forces zero energy

Each fixed occurrence gives \(E\ge d_c^2/(W\gamma_c^2)\). Consequently \(E=0\) is equivalent to RH. Horizontal reflection preserves the weight, so \(\int d_c\,d\mu=0\) unconditionally. Reflection pairs the two equal positive squared charges when \(d_c\ne0\).

| Existing estimate | Exact condition needed for \(E=0\) |
| --- | --- |
| Reciprocal Mellin | For every positive tolerance there are arbitrarily large regular heights where \(U_A(T)\) is below it. The right-edge radius alone tends to zero. |
| Marked Fredholm determinant | At fixed positive parameters \(L,t\), the actual marked determinant is below \(1+\varepsilon\) at arbitrarily large heights for every \(\varepsilon>0\). The moving-window comparison of charged and ordinary Fredholm tests also requires its occupancy floor and a common limit. |
| Reflected passage and Tracy–Widom | For \(n(T)\to\infty\), the actual passage-tail probability at the calibrated threshold must be strictly below \(2/N(T)\) cofinally. The Tracy–Widom occurrence CDF results concern fixed arguments under their stated coupling and edge identification assumptions. They supply no error at this moving threshold on the \(1/N(T)\) scale. |

These three cofinal conditions remain open. The finite certificate and the marked determinant detect a fixed exceptional root. A weak limit of uniform occurrence CDFs can absorb an edit on finitely many labels because its CDF error is at most the fraction of edited labels.

## Stationarity and re-rooting

On this discrete occurrence space an event has probability zero exactly when it is empty. Thus an almost-sure assertion about the root holds at every actual occurrence. Once \(E=0\), evaluating the same charge after any re-rooting gives zero at every index. More generally each re-rooting pushes \(\mu\) to a measure absolutely continuous with respect to \(\mu\).

For a permutation \(s\) of labels, \((s_*\mu)\{c\}=\mu\{s^{-1}c\}\). Therefore \(s_*\mu=\mu\) exactly when \(s\) preserves the height of each occurrence. This includes permutations within ties and horizontal reflection. Under the one-sided successor, the first label has image mass zero and original mass \(w_0/W>0\). Equal expectations can still hold for a particular observable, including the signed first moment under reflection. A marked process with equal coordinate means can still use the existing stationary zero-mean theorem when its hypotheses are proved. Uniform empirical Palm or gap convergence supplies no such identification for the reciprocal root law.

## Lean sources

- [Positive-copy sums, Abel summation and the Riemann–von Mangoldt tail](Analysis/ReciprocalWeightedZeroSums.lean)
- [The probability law, support, second moment and label permutations](Analysis/ReciprocalWeightedMarkedZeros.lean)
- [Total variation, absolute continuity and the signed first moment](Analysis/ReciprocalWeightedZeroTruncation.lean)
- [Signed contour representation, finite upper bound and cofinal conditions](Analysis/ReciprocalWeightedContourEnergy.lean)
- [Underlying fixed-height curvature](Analysis/SignedMellinContourCurvature.lean), [Tracy–Widom CDF and edit bound](Analysis/PrimePassageTracyWidom.lean), [three-window Fredholm comparison](Analysis/ThreeClockMellinFredholm.lean) and [original marked-zero certificate](Analysis/MarkedZetaZeros.lean).
