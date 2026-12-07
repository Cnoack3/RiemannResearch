# A binary pair test for horizontal multiplicity

Let \(t\) be uniform on \([T,2T)\). Write
\[
 L_T=\frac{\log(T/(2\pi))}{2\pi},\qquad
 C_{T,r}=N(t,t+r/L_T],\qquad
 p_T(r)=\Pr(C_{T,r}\ge2),\qquad
 b_{k,T}(r)=\mathbb E\binom{C_{T,r}}k .
\]
The sampling is uniform in physical height. All occurrences are counted with analytic multiplicity. A window starting below \(2T\) can include a zero above \(2T\).

## The binary criterion

For every \(\varepsilon>0\), it suffices to find **one** \(0<r\le1\), held fixed as \(T\) increases, with \(p_T(r)\le\varepsilon r\) for every sufficiently large \(T\). Equivalently,
\[
 \inf_{0<r\le1}\frac{\limsup_{T\to\infty}p_T(r)}r=0 .
\]
The full successive little-o limit implies this condition. Since \(p_T(r)\le1\), removing every upper bound on the witness width would make the test vacuous. With the external fixed-width moment below, the criterion is equivalent to the repository's sparse second-factorial upper bound. This is a sufficiency result for HMH. A family of genuinely distinct positive gaps approaching zero can affect the binary test while leaving exact horizontal multiplicities unchanged.

The conclusion is
\[
 \sum_{0<\tau\le T}m_\tau^2\sim N(0,T],\qquad
 \frac{N_0^s(T)}{N(0,T]}\longrightarrow1,\qquad
 \frac{N_0^s(2T)-N_0^s(T)}{N(T,2T]}\longrightarrow1.
\]
Here \(m_\tau\) counts all occurrence labels at height \(\tau\), and \(N_0^s\) counts zeros that are both simple and on the critical line. These conclusions allow a set of exceptions of density zero.

## Why the binary test controls the second moment

The exact identity \((n-2)\binom n2=3\binom n3\) holds at all nonnegative integers. For \(n\le M\), use \(\binom n2\le\binom M2\mathbf1_{n\ge2}\). For \(n>M\ge2\), use \(n-2\ge M-1\). Integration gives
\[
 p_T(r)\le b_{2,T}(r)
 \le \binom M2 p_T(r)+\frac3{M-1}b_{3,T}(r).
\]
If \(b_{3,T}(r)\le Kr\) uniformly on \(0<r\le1\), choose \(M\) first with \(3K/(M-1)\le\varepsilon/2\). Use the binary premise at tolerance \(\varepsilon/(2\binom M2)\). This gives the required eventual inequality \(b_{2,T}(r)\le\varepsilon r\) at that same width. Conversely, the observed mean tends to \(r\) and the variance is nonnegative. A factorial witness satisfying \(b_{2,T}(r)\le c r\) eventually must obey \(r\le1+2c\). Monotonicity of the pair event permits capping the witness at one with an arbitrarily small adjustment of the tolerance.

## The third moment and the two boundaries

For a tuple of distinct occurrence labels, let \(a\) and \(b\) be its least and greatest ordinates. Its physical starts lie in \([b-h,a)\). Inside a sampling block \([u,v)\) the exact contribution is
\[
 \ell_{u,v}(a,b;h)=\bigl(\min(v,a)-\max(u,b-h)\bigr)_+ .
\]
Summing these lengths and dividing by the block length gives the factorial moment, including for triples of coincident ordinates. All blocks in the finite comparison use a common label cutoff beyond the largest window endpoint.

Let \(H=1/L_T\), with \(H\le T/2\), and let \(0\le r\le1\). A tuple contributing at width \(rH\) has starting length at most \(rH\). Within the enlarged start interval \([T/2,2T)\) its length at width \(2H\) is at least \(H\). Indeed, if \(p=\min(2T,a)\) contributes, then \(p>T\) and \(p>b-rH\). Consequently \(p-H\ge T/2\) and \(p-H\ge b-2H\). Splitting the enlarged interval at \(T\), and using \(L_{T/2}\le L_T\) for large \(T\), gives for each positive order
\[
 b_{k,T}(r)\le r\left(b_{k,T}(2)+\tfrac12 b_{k,T/2}(2)\right).
\]
The factor \(1/2\) is the ratio of the two block lengths. The inequality remains valid for zeros just above \(2T\). To see why the preceding block matters, take three labels at \(T+H/8\) and \(r=1/4\), with \(T\ge2H\). Their clipped overlap in the original block is \(H/8\) at both widths.

**External analytic input.** Fujii's bound, stated by [Arias de Reyna and Rodgers, §5.3, Corollary 35](https://arxiv.org/html/2311.13441v2#S5.SS3), gives a bounded third raw moment for the forward count of length \(A/\log T\) on \([T,2T]\). It suffices to take \(A=8\pi\), since \(2/L_T\le 8\pi/\log T\) eventually. The upper bound on the raw cube implies \(b_{3,T}(2)\le B\) eventually. The finite comparison then gives \(b_{3,T}(r)\le(3B/2)r\), with a common height threshold for every \(r\in[0,1]\). No sine third moment or limiting value of the cubic is used.

## What the signed contour supplies

At prime cutoff two and count threshold one, the two-strike payoff is exactly \(\mathbf1_{C_{T,r}\ge2}\). An additional certified absolute error of at most \(1/6\) in the contour reading leaves that payoff unchanged. Its height average is exactly \(p_T(r)\). The finite first-moment inequality \(p_T(r)\le\mathbb E C_{T,r}/2\) gives height limsup at most \(r/2\) for fixed \(r>0\). The remaining signed estimate is equivalent, under Fujii's bound, to making the average horizontal increment at one arbitrarily small fixed dyadic radius eventually at most \(1+\varepsilon\). The cutoff accuracy and the classical cubic estimate do not prove that estimate.

A unit-intensity comparison process makes the distinction concrete. Shift \(2\mathbb Z\) by a uniform random phase in \([0,2)\) and place two labels at every site. At widths \(0<r\le1\), the count is two with probability \(r/2\) and zero otherwise. Its third factorial moment vanishes, its raw third moment at width two is eight, and its binary pair rate is exactly \(1/2\). This example concerns what follows from decoding and moment bounds alone. It makes no assertion about zeta's other arithmetic identities.

## Lean declarations

| Result | Declaration |
|---|---|
| Exact binomial ratio and finite tail | `choose_two_three_identity`, `choose_two_le_binary_tail`, `dyadic_second_le_binary_tail` |
| Exact payoff average, with evaluation error | `pairProbability_eq_test`, `pairProbability_eq_enclosed_test` |
| Exact label overlap and two-block bound | `dyadicCoefficient_mul_eq_overlap_sum`, `dyadicCoefficient_le_two_blocks` |
| Fujii raw input and uniform linear scaling | `fixedWidthThird_of_fujii`, `thirdCoefficient_linear` |
| Unconditional first-moment upper rate | `binaryUpperRate_le_half` |
| Fixed-width upper rate and equivalences | `sparseBinary_iff_inf_limsup`, `sparseBinary_iff_sparseSecond`, `sparseBinary_iff_horizontal` |
| HMH and both density-one conclusions | `hmh_and_density_of_sparse_binary`, `hmh_and_density_of_binary_rate` |

The base theorem and contour decoder are in [commit 77a4f399](https://github.com/Cnoack3/RiemannResearch/commit/77a4f399d2450179c666c595ce0ef419aaa41dc9). The draft introduces no RH, GUE, or PCC premise. Fujii's external analytic result and the open binary estimate are separate hypotheses in the Lean development.
