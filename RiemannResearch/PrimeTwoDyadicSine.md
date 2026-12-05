# Power of the first passage prime needed to resolve adjacent gaps

There are two Fejér tests in this argument. The field proof averages a function of the prime angles of one uniform occurrence. For the tie test we take two consecutive occurrences, form their relative angle at the first prime, and evaluate a Fejér polynomial. We compute the width needed for this second statistic. The estimates on actual gaps have axiom-guarded proofs in [PrimeTwoDyadicSine.lean](Analysis/PrimeTwoDyadicSine.lean).

## The field normalization

Each [cubic passage](RH/PrimePhasePassageAirySheet.md) cell increment is \(\sqrt{2}\cos(\gamma\log p)/\sqrt m\), with Haar variance \(1/m\). The height centering is \(2\sqrt n\) and the shear is \(2(y-x)n^{1/6}\). Here \(n=\lfloor(\log\log T)^{1/5}\rfloor\), \(m=n^3\), \(D=3nm\), and the Fejér degree is \(n^4\). Its Fourier box has maximal physical frequency bounded by \(O(n^{12})\), eventually below \(\sqrt{\log T}\). The analytical Haar-to-Brownian coupling and Brownian passage limit identify the law of the rescaled field observed at a single uniform occurrence. The [Lean transfer](Analysis/ActualPrimeFieldAiryTransfer.lean) has explicit strong row coupling and Brownian convergence hypotheses. At the next rank the field changes by a vanishing mean compact distance. See [mean_reanchor_tendsto](Analysis/ConsecutiveOrdinateAiryTransfer.lean). This sets the scale at which the field compares consecutive observations.

## At two consecutive ranks

Let \(U=2^k,\ M=N(2U)-N(U)\). The sum below runs over the \(M\) occurrence labels \(i\) anchored in \((U,2U]\), including the last anchor with its genuine next ordinate. Invert the signed prime-contour count at both ranks and put \(\Delta_i=\gamma_{i+1}-\gamma_i\), \(d_i=\log(2U)\Delta_i/(2\pi)\), and \(\theta_i=\Delta_i\log2=2\pi d_i/(k+1)\). For a positive integer \(H\) define

\[
P_H(\theta)=\left|\frac1H\sum_{a=0}^{H-1}e^{ia\theta}\right|^2,
\quad
F_{k,H}=\frac1M\sum_i P_H(\theta_i)
=\frac1{MH^2}\sum_i\sum_{0\le a,b<H}\cos((a-b)\theta_i).
\]

The signed double sum involves a single coordinate of the actual phase array. The two ranks use that same prime, and no independence assumption occurs. Each summand \(P_H\) lies in \([0,1]\) and equals one at an exact tie. Thus \(J_k/M\le F_{k,H}\). This Fejér polynomial has value one at zero. The smoothing kernel in the field proof is normalized to have integral one.

## Uniform comparison with an unfolded sine test

Write \(\operatorname{sinc}(z)=\sin(z)/z\), extended by \(1\) at \(0\), and \(S(t)=\operatorname{sinc}(\pi t)\). The geometric sum identity gives
\[
P_H(\theta)\operatorname{sinc}(\theta/2)^2=\operatorname{sinc}(H\theta/2)^2.
\]
For each actual gap \(\Delta_i\) the [unconditional bounds for the first prime](Analysis/PrimeTwoCollisionWindow.lean) give \(0\le\Delta_i\le8\) and \(|e^{i\theta_i}-1|\ge\Delta_i/20\). The numerator of the geometric sum after multiplication by \(1-e^{i\theta_i}\) has modulus at most two. Consequently \(P_H(\theta_i)H^2\Delta_i^2\le1600\). Since \(1-\operatorname{sinc}(x)^2\le x^2/3\) and \(1600(\log2)^2/12<65\), we have

\[
0\le P_H(\theta_i)-S(Hd_i/(k+1))^2\le 65/H^2.
\]

This bound is pointwise and uniform in the rank, the block and the width, with no inverse gap. At \(H=(k+1)2^\ell\) it gives a comparison to the sine square at \(2^\ell d_i\) on the first prime of the very same array. The [geometric rows](GeometricPrimeGUERows.md) give a second construction of that test at the observed positions. For fixed \(k\), letting \(\ell\to\infty\) in the finite sum gives exactly \(J_k/M\). A strict upper bound on the raw cumulative count at cofinal cutoffs is the separate global criterion in [PrimeTwoCollisionWindow](Analysis/PrimeTwoCollisionWindow.lean).

There is an exact update for each doubling. It follows from the geometric sum that \(P_{2H}=P_H\cos^2(H\theta/2)\). The decrease \(P_H\sin^2(H\theta/2)\) is nonnegative and equals zero at a tie. The decrease in the mean telescopes across the dilation parameters. These identities and monotonicity are proved in the same module. They give no uniform upper bound on the residual at a moving height.

## At the field width

Telescoping bounds the mean unfolded gap on all late dyadic blocks by an absolute constant. The inequality \(1-\operatorname{sinc}(x)^2\le |x|\) and the lower side of the comparison give \(0\le 1-F_{k,H}\le C H/(k+1)\). In particular \(H=o(k+1)\) gives \(F_{k,H}\to1\). This applies to \(H=1+n(2U)^4\), the width corresponding to the field smoothing degree. Even a prescribed unfolded separation \(d=1\) has prime-two angle \(2\pi/(k+1)\). At small width its score approaches one. At \(H=k+1>1\) its score is exactly zero, while a tied pair always scores one.

More generally the first-moment estimate yields
\[
0\le 1-M^{-1}\sum_i\cos(v\Delta_i)\le C\,|v|/\log(2U).
\]
Throughout \(|v|\le\sqrt{\log(2U)}\), including the full physical frequency range used in the field proof, the real part of the relative character is \(1+O(1/\sqrt{\log(2U)})\), uniformly in \(v\). In particular for every nontrivial word covered by that proof the one-point character has small mean, while its adjacent product with the conjugate word has real mean near one. The limit determines the correlation of successive samples at low physical frequencies.

## What is still required

For every \(\varepsilon>0\) and every sufficiently late block one needs a dilation \(\ell\) such that \(F_{k,(k+1)2^\ell}\le\varepsilon\). This is equivalent to the vanishing density of ties in the moving Ingham band and to density one of simple critical zeros. The equivalence, the signed formula, the pointwise error and the limit at the field width use no RH, GUE, PCC or HMH. The large-width inequality remains open. Monotonicity or convergence at a fixed height determines the sampled tie frequency for that height, without bounding it as height grows.

The coupling compares tests of a single rank to Haar. For these terms a typical character has the form \(2^{ih\gamma_{i+1}}\overline{2^{ih\gamma_i}}\). Control of both marginal phase means alone leaves the signed correlations undetermined. The small-width limit computes them in the particular weighted average relevant to a tie test and proves that this average approaches one in the passage range. The arithmetic target is at larger harmonics. Neither a full spacing law nor a proof of the whole Airy construction is required by the criterion.
