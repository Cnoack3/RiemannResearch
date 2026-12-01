# A direct dyadic transport plan

Fix $d$ angular coordinates and a Lebesgue-generic scale vector $\alpha\in\mathbb R^d$. Draw a labelled occurrence in $U<\gamma\le2U$. The rank-bin construction sends its marked height and phases to $\delta_{1/2}$ times uniform height times product Haar. It gives a primal bound on excess transport cost.

## Which cost is of order $(\log U)^{-2}$?

Write $L=\log U$, $s=(\gamma-U)/U$ and $z_j=\alpha_j\gamma\bmod1$. Let $m_U=\mathbb E|\beta-1/2|$. For a target $(1/2,t,z')$, the sum metric splits exactly into the horizontal displacement, $s-t$, and the nonnegative excess

$$
2(t-s)_++\sum_{j=1}^d\operatorname{dist}_{\mathbb T}(z_j,z_j').
$$

Every plan has expected baseline cost $m_U+\mathbb E s-1/2$. The construction below gives expected excess $O_d(L^{-2})$ at all sufficiently large real $U$ for almost every $\alpha$. It follows by squeezing that

$$
L\{W_1-m_U\}\ \longrightarrow\ \tfrac34-\log2 .
$$

The height constant is positive. For a nonempty prescribed prime set $P$, the checked cosine witness gives an additional lower-limit constant at least $\sum_{p\in P}\log p/(2\pi\sqrt p)>0$. [Prime cosine witness](https://github.com/Cnoack3/RiemannResearch/blob/62e851b475499a65366f552e3714b9e26517b5b2/RiemannResearch/Analysis/DyadicWassersteinPrimeCosine.lean#L245) Thus the generic excess rate is impossible for these prime scales with the same product target. The growing array uses a separate argument. [Exact transport decomposition and upper-bound criterion](https://github.com/Cnoack3/RiemannResearch/blob/62e851b475499a65366f552e3714b9e26517b5b2/RiemannResearch/Analysis/ActualDyadicJointLaws.lean#L222) · [Compact Orbit, fixed-prime lower constants](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/proofs/dyadic-wasserstein.html#explicit-additive-lower-constants)

## Send each bin to its empirical rank interval

Take the unique integer $n$ with $256^n\le U<256^{n+1}$. Partition $(0,1]$ into $G=(n+1)^2\asymp L^2$ bins of width $1/G$. If bin $b$ ends at $r_b$, let $q_b$ be the fraction of all labels at height at most $r_b$. Set $q_0=0$. A nonempty bin has mass $w_b=q_b-q_{b-1}$ and is sent to a uniform $t$ on $(q_{b-1},q_b]$, conditionally independent of the angular correction. Empty bins have no mass. Ties stay in the same bin. The rank theorem gives $q_b\le r_b+A/U$. Thus $2(t-s)_+\le2/G+2A/U$ for every transported occurrence. The rank intervals partition uniform height with their exact empirical weights. [Checked rank estimate](https://github.com/Cnoack3/RiemannResearch/blob/62e851b475499a65366f552e3714b9e26517b5b2/RiemannResearch/Analysis/ActualDyadicJointLaws.lean#L355)

## Smooth the angles and couple the residual

Use the normalized square of the Fejér kernel in each coordinate, with $J=1+\lfloor G/2\rfloor$. Its highest frequency is $2(J-1)\le(n+1)^2$. This positive Jackson kernel integrates to one, has Fourier coefficients of absolute value at most one, and has first geodesic moment $O(J^{-1})$. Indeed, squaring the Fejér bound and normalizing its mass, of order $J$, gives the majorant $C\min(J,J^{-3}|x|^{-4})$ in a centered period. Add independent kernel noise to each empirical angular vector. The expected angular travel is $O_d(1/J)$.

In a nonempty bin, call the smoothed conditional angular density $f_b$ with respect to Haar $m$. Keep $h_b=\min(f_b,1)$ on the diagonal. Put $r_b'=1-\int h_b\,dm$. If $r_b'>0$, use the residual measure
$$
\frac{(f_b-h_b)m\ \otimes\ (1-h_b)m}{r_b'}.
$$
Its two marginals give exactly the missing parts of $f_bm$ and $m$; if $r_b'=0$, the diagonal already carries the whole law. The angular transport for this correction costs at most $(d/2)r_b'$ with the sum geodesic metric. Explicitly, at a smoothed point $z$ with $f_b(z)>0$, retain it with probability $h_b(z)/f_b(z)$. Otherwise draw from $(1-h_b)m/r_b'$. This realizes the correction on the original occurrence sample. Because the final angle is Haar conditionally on each bin and the rank height is independently uniform in its interval, summing the bin laws gives exactly uniform height times Haar.

## Sum the Fourier error over the bins

Let $N_U=N(2U)-N(U)\asymp UL$. Expand $w_b(f_b-1)$ in its finite Fourier cube. Its nonzero coefficients are the kernel coefficients times the raw bin character sums, divided by $N_U$. For almost every fixed scale vector, the repository bounds each raw sum simultaneously at every pair of real bin endpoints by $4\cdot128^n$. There are $O_d((n+1)^{2d})$ modes. Thus
$$
\sum_b w_b r_b'
  =\tfrac12\sum_b w_b\|f_b-1\|_{L^1(m)}
  \ll_d \frac{G(n+1)^{2d}128^n}{N_U}=o_d(L^{-2}).
$$
The estimate pays the bin probability once and needs no lower bound on the number of occurrences in an individual bin. Since $L\asymp n$ and $128^n/256^n=2^{-n}$, the exponential factor absorbs every fixed polynomial. Adding upward travel, angular noise, and residual transport proves the stated rate. [All-real Fourier grid and bin bounds](https://github.com/Cnoack3/RiemannResearch/blob/62e851b475499a65366f552e3714b9e26517b5b2/RiemannResearch/Analysis/DyadicJointGaussianModes.lean)

This coupling addresses the metric joint law for generic scales. The signed-law endpoint asks for a first-order limit of each prescribed smooth periodic test with its angular and height bias. Its arithmetic quantifiers and observables are different. [Signed and metric declarations](https://github.com/Cnoack3/RiemannResearch/blob/62e851b475499a65366f552e3714b9e26517b5b2/RiemannResearch/Analysis/ActualDyadicJointLaws.lean#L31)

## Lean statements for the primal construction

[ActualDyadicMetricEndpoint](ActualDyadicMetricEndpoint.lean) proves `ae_actual_primal_excess_bound` for a concrete plan retaining all zero marks and analytic multiplicities. Its two marginals are the dyadic sample law and the product of the critical-line mass, uniform height and normalized Haar. For each dimension there is a constant uniform in the scale vector; for almost every vector the estimates hold at all sufficiently large real heights. The physical bin count is asymptotic in order to $(\log U)^2$. The squared Fejér bandwidth is chosen to stay within the existing Fourier box.

The theorem `ae_actual_wasserstein_excess_bound` places $W_1-[m_U+\mathbb E s-1/2]$ between zero and $C_d/(\log U)^2$. Together with the dyadic height expansion, `actual_metricJointLaw` gives the endpoint limit. The proof estimates the cost of its coupling directly. [Rank plan and exact marginals](DyadicJointPrimalAssembly.lean) · [Finite marked angular samples](DyadicMarkedAtomSmoothing.lean) · [Squared product kernel](PrimePhaseTensorJackson.lean) · [All-height bin residual](DyadicBinSmoothing.lean) · [Transport coordinates](DyadicRangeBinDiscrepancy.lean)
