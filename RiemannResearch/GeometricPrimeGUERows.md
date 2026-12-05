# Geometric prime rows at a stationary zero anchor

The deterministic geometric prime rows give the bulk GUE sine kernel and the corresponding reduced Palm determinants at prescribed locations. An occurrence anchor on each physical dyadic block gives stationary subsequential laws of the actual capped gaps with their exact tie marks. We can put the two results together. The deficit of the two-point prime determinant evaluated at the actual successive gaps detects the exact tie count in the dilation limit on any fixed block. An upper estimate for a **signed correlation between different rows** on the moving blocks is still needed to conclude density one.

## The deterministic prime matrix

Fix \(0<q<1\), such as \(1/2\) or \(1-1/[24(1+\lceil|H|\rceil)]\) at fixed \(H\). Select indices \(j_r=\lfloor n q^r\rfloor\) for \(1\le r\le m\). Indices are zero-based, and a repeated index appears with its exponent weight. For each row use the \(n^3\) central primes, with prime indices \(3n^3j_r+n^3+i\), \(0\le i<n^3\). The first omitted prime has index \(3n^4\), with log \(X_n\). Put
\[
 b_{r,i}=\frac{\log p_{3n^3j_r+n^3+i}-X_n}{\log q},
 \quad A_r(x)=\frac1{n^3}\sum_i\cos\left(\frac{\pi x}{m}(b_{r,i}-1/2)\right),
 \quad K(x)=\frac1m\sum_{r=1}^{m} A_r(x).
\]
The indexed prime estimate gives \(b_{r,i}\to r\) uniformly within each row of fixed exponent. For any fixed \(m\), every sufficiently large \(n\) gives \(|b_{r,i}-r|\le1\) on all its selected cells. This finite condition defines a good array. A schedule \(n(m)\ge m\) of good arrays exists and can be chosen independently of the query points and the zero set. There is no effective bound here for the starting \(n\).

The midpoint average \(C_m(a)=m^{-1}\sum_{r=1}^m\cos((r-1/2)a/m)\) satisfies \(C_m(a)\operatorname{sinc}(a/(2m))=\operatorname{sinc}(a)\) for \(\operatorname{sinc}(a)=\sin(a)/a\) and continuous value 1 at zero. This follows by telescoping the sine differences. The error \(|K(x)-C_m(\pi x)|\le \pi|x|/m\) follows from the unit Lipschitz constant of cosine. Consequently \(K(x)\to S(x)=\operatorname{sinc}(\pi x)\). Finite determinants at prescribed points converge entry by entry, also for the reduced kernel \(K(x-y)-K(x)K(-y)\). Capping a gap plays no role in the kernel theorems. [Lean kernel and determinant limits](Analysis/GeometricPrimeGUERows.lean).

## What the actual dyadic samples give

Use \(U=2^k\), \(M=N(2U)-N(U)\), and the zero-based occurrence indices \(I_k=[N(U),N(2U))\). Include the true successor of the final rank. Let \(d_i=(\log(2U)/(2\pi))(\gamma_{i+1}-\gamma_i)\), where both heights can be recovered by inverting the inclusive signed prime prefix. The indicator \(B_i\) of a tie at the anchor is one exactly when the integer level \(i+1\) is skipped. The mean \(B_i\) is \([J(2U)-J(U)]/M\). A run of multiplicity \(t\) contributes \(t-1\) to the stop loss. The half-open height boundaries do not cut through such a run.

For \(m,n>0\) the deficit of the determinant at \(0,x\) from one equals \(K(x)^2\). At a tie this is one for every dilation. At other gaps it is nonnegative. At a fixed block set \(m=4^\ell,\ n=n(m)\) and \(x_i=2^\ell d_i\). The midpoint identity has correction tending to one, the error from the prime positions vanishes, and \(S(2^\ell d_i)\to0\) at each positive gap. Hence
\[
 E_{k,\ell}=\frac1M\sum_{i\in I_k}K(x_i)^2\longrightarrow\frac1M\sum_{i\in I_k}B_i
 \quad(\ell\to\infty,\ k\text{ fixed}).
\]
The infimum over this single sequence is the tie fraction on each nonempty block. This gives the exact test for the existence of a small energy. A large \(\ell\) cannot remove an exact tie. There is no uniform lower bound on positive gaps in the proof.

Define the signed average
\[
 C_{k,\ell}=\frac1{M m^2}\sum_{i\in I_k}\sum_{r\ne s} A_r(x_i) A_s(x_i).
\]
The sum is over ordered pairs of exponents. Repeated selected row indices, if present, keep their weights. Since \(|A_r|\le1\),
\[
 \frac1M\sum B_i\le E_{k,\ell},\qquad 0\le E_{k,\ell}-C_{k,\ell}\le 1/m.
\]
Thus the needed arithmetic statement is that for every \(\varepsilon>0\), on every sufficiently late block there exists \(\ell\) with \(4^{-\ell}\le\varepsilon\) and \(C_{k,\ell}\le\varepsilon\). This one-sided assertion is equivalent to density one of simple critical zeros, to \(o(N(T))\) adjacent ties inside the moving Ingham band for any diverging band parameter, and to zero expected tie mark in every stationary subsequential marked limit. [Lean signed correlation and sharp test](Analysis/GeometricPrimeAnchorEnergy.lean). No RH, PCC, HMH, or GUE assumption enters these equivalences. The one-sided assertion remains open.

A further **uniform replacement estimate** controls the error at moving arguments. The pointwise squared-kernel error is at most \(3\pi|x|/m\). The mean of \(|d_i|\) is bounded on all late blocks by telescoping the gaps. The true successor is below \(4U\) once the next block is nonempty. The result for a good array is
\[
 \left|E_{k,\ell}-\frac1M\sum_{i\in I_k}S(2^\ell d_i)^2\right|\le C\,2^{-\ell}
\]
uniformly in late \(k\). This controls the value of the kernel at actual samples, while their distribution enters both averages. In particular the estimate holds at repeated positions. [Lean uniform bound](Analysis/GeometricDyadicSineError.lean).

## How the coupling and stationarity fit

* [The direct dyadic Fejér coupling](Analysis/ActualDyadicMetricEndpoint.lean) controls one occurrence's marks, scaled height and a finite vector of phases. Its metric endpoint is stated for almost every choice of generic scales. It gives no limit for the distribution of a microscopic adjacent gap.
* [Successive-ordinate passage fields](Analysis/ConsecutiveOrdinateAiryTransfer.lean) can be compared with the field frozen at one anchor in mean compact sup norm. [The product theorem](Analysis/ConsecutiveOrdinateAiryGaps.lean) assumes a forward spacing law in addition to the Brownian, strong coupling and sine realization hypotheses. Its passage-field independence conclusion retains these inputs.
* [The marked dyadic laws](Analysis/StationaryDyadicTieLaw.lean) use a uniform occurrence, record both the absolute gap capped at one and the exact forward tie indicator, and have index-stationary subsequential limits unconditionally. The exact mark distinguishes genuine ties from collapsing positive gaps. The unconditional mean bound is \(1-H_D(1)\simeq0.3274993\), inherited from the separate Montgomery–Taylor proportion. Vanishing is open. An atomless-at-zero first gap limit suffices. [Arias de Reyna and Rodgers, Theorem 2](https://arxiv.org/html/2311.13441v2) gives equivalences for the proposed GUE laws.
* The two limiting operations answer different questions. Increasing the number of prime rows approximates an integration kernel. Moving the height block samples a new finite set of zeta gaps. To obtain the GUE point process one needs an arithmetic comparison of the actual factorial measures or an equivalent spacing statement. For the density-one target just the signed correlation bound above suffices.

## The low-height prime-5 calculation has a separate normalization

[The first-pair calculation](PrimeFiveLowContour.md) includes an independent external interval check for the original test at \(Q=8,16,32,64,128\) and an alternative calibrated fold for a fixed-height identity. A second supplied note, *Dyadic Nyman Low Height*, considers \(X_n=S_Q/(\sqrt{9000Q}D_Q)\) and its truncated version \(Y_n(T)\) for \(Q=2^n\). Its goal is square summability of \(X_n-Y_n(T_n)\). This allows substantially lower heights than a prescribed power saving in the unnormalized sum. The following is a summary of that external argument.

The normalized physical tail \(E_n\) of the \(Q\)-periodic projection residual has partial sums bounded by \(12/D_{2^N}\) through \(N\). One critical zero bounds \(D_{2^N}^{-1}=O(N+1)\) by folding its Mellin kernel. The centered floor Gram identity yields a coefficient bound \(\sum_{d\ge2}J_2(d)U_Q(d)^2\le12 Q D_Q^2 E_n\). With \(z_d(T)\) the grouped finite signed residues at bump \(d\), Cauchy–Schwarz gives a normalized squared error at most \(137^2 E_n \mathcal B(T)/3000\), where \(\mathcal B(T)=\sum_{d\ge2,d\ne5}|c(d)-z_d(T)|^2/J_2(d)\). The note obtains \(\mathcal B(T)\ll_\eta T^{-1+\eta}\) at suitable regular heights using [Inoue, Proposition 1](https://numdam.org/item/10.5802/jtnb.1162.pdf#page=7) and cancellation in the truncated vertical integrals. Given \(\varepsilon>0\), choose \(\eta\) with \((1+\varepsilon)(1-\eta)>1\). One such height \(T\asymp N^{1+\varepsilon}\) suffices on a whole block \(N\le n<2N\), giving a summable error over dyadic \(N\). The height is of order \((\log Q)^{1+\varepsilon}\). This result uses the normalized error across periods, with no bound claimed for the original relative error at each period.

For a finite amplitude tolerance \(1/n\) the note reports that widening the bumps gives first passing integer heights 22 at \(Q=4096\) and 186 at \(Q=8192\). The original bumps first pass at 132 for \(Q=4096\) and have no passing prefix through 300 for \(Q=8192\). These larger runs are reported by the supplied study and have not been rerun for the geometric prime theorem. A fixed-height divergent normalized energy would suffice for RH by the independent projection estimate. Its divergence is open. These projection results and finite comparisons supply no estimate for the signed correlation of consecutive zero gaps.
