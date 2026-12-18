# Common ordinate ensembles and the twin-prime margin

## What is proved

The common ensemble uses every positive-ordinate zeta-zero occurrence up to one height $T$, with the same weight for every site. Under RH there is a constant $L\ge1$ such that at height $Lx^3$, for every sufficiently large real $x$, all overlap tests on all subsets of $(x,2x]$ recover the true answer simultaneously. The constant is existential. The proof permits multiplicities. Simplicity is needed only to identify the occurrence average with the unweighted average over distinct heights.

The exact signed inequality for the two prime supports on unbounded windows remains open. At this chosen height **the inequality is equivalent to infinitely many twin primes** under RH. For the prime supports alone, $T_x=x^3/\log x$ suffices. At that height the observed cross term exceeds the disjoint cap up to any fixed positive additive error eventually. Removing the error would settle the problem.

| Lean file | Main declarations |
| --- | --- |
| [CommonOrdinateGram](CommonOrdinateGram.lean) | **entry_cos**, **distinct_entry**, **ensemble_gram_energy**, **cross_waves**, **entry_limit_of_lt** |
| [CommonOverlap](CommonOverlap.lean) | **price_exact**, **price_exclusion_iff**, **forced_family**, **joint_height_cut_le** |
| [CommonEnsembleCut](CommonEnsembleCut.lean) | **shifted_cross_exact**, **exchange**, **oscillation_test**, **cross_error**, **cross_gt_iff_overlap**, **eventually_common_cutoff_of_RH** |
| [CommonPrimeWindow](CommonPrimeWindow.lean) | **aligned_card**, **unbounded_twins_of_ensemble_margin**, **unbounded_iff_margin** |
| [CommonMovingCutoff](CommonMovingCutoff.lean) | **uniform_window_entry**, **cubic_tests**, **cubic_margin_iff** |
| [CommonSparseMargin](CommonSparseMargin.lean) | **sparse_cross**, **sparse_height**, **prime_accuracy**, **near_margin**, **prime_wave_iff** |

The namespace is `RiemannResearch.Analysis.OneOrdinate.Common`. The proofs extend the [previous modular cuts](TwinBlockCut.md). The last two sections of this note are paper arguments.

## The observable and its competitors

Let $N=N(T)>0$ count positive occurrences, and set
$$
 G_T(r,s)=N^{-1}\sum_{0<\gamma\le T}\cos(\gamma(\log r-\log s)).
$$
Its quadratic form on $u$ is the average of $|\sum_r u_r r^{i\gamma}|^2$. The normalized diagonal is exactly one. For the complex ordinate average $Z(u)=N^{-1}\sum_\gamma m_\gamma e^{iu\gamma}$ over distinct positive heights with multiplicities $m_\gamma$,
$$
 |Z(u)|^2=N^{-2}\left(\sum_\gamma m_\gamma^2+
 \sum_{\gamma\ne\gamma'}m_\gamma m_{\gamma'}\cos(u(\gamma-\gamma'))\right).
$$
Under simplicity the first normalized term is $1/N$. The second term remains signed. This elementary expansion gives no positive lower bound for the cross term below.

For $x\ge3$ let $U$ index the upper endpoints of complete pairs $\{6j-1,6j+1\}$ in the window. Write
$$
 A=\{r\in U:r-2\text{ prime}\},\qquad B=\{s\in U:s\text{ prime}\},
 \qquad a=|A|,\quad k=|B|,\quad I=|B\cap A|.
$$
The lower prime at $p$ is evaluated at frequency $\log(p+2)$. The resulting diagonal counts exactly the internal twins. To count all starts add the outgoing boundary bit sum of **internal_boundary** in [TwinBlockCut](TwinBlockCut.lean).

Put $P_A(t)=\sum_{r\in A}r^{it}$ and define $P_B$ likewise. For $g_s=\sum_{r\in A}G_T(r,s)$ and $v_s=g_s-1_A(s)$,
$$
 C_T(A,B)=N^{-1}\sum_\gamma\Re(P_A(\gamma)\overline{P_B(\gamma)})
 =\sum_{s\in B}g_s=I+\sum_{s\in B}v_s .
$$
For each $b$ maximize the **whole** score over $Y\subseteq U$ with $|Y|=k,\ |Y\cap A|\le b$. If this family is empty, the budget is excluded by counting. Otherwise the maximum is attained and equals
$$
 \Psi_b=\min_{t\in\mathbb R,\ z\ge0}
 \left[kt+bz+\sum_{s\in U\setminus A}(g_s-t)_+
                 +\sum_{s\in U\cap A}(g_s-t-z)_+\right].
$$
Retain the best $b$ sites of $U\cap A$ and all sites outside $A$, then sum the largest $k$ remaining scores. Force extra sites by subtracting their count and overlap and adding their signed score. First check that neither residual allowance becomes negative. A common mixture of heights can be optimized once across all heights. Its maximum is at most the mixture of the separate maxima because the competitor must be the same set throughout.

The strict test is $C_T(A,B)>\Psi_b$. Under $I\le b$ the observed $B$ is itself feasible, so separation implies $I>b$ at **any** height. This direction needs no RH. For $b=0$, the competitor is the best $k$ sites outside $A$.

## Why one height works

If $v_s$ lies in any interval of length $d$ on $U$, then dropping the common sites yields
$$
 C_T(A,Y)-C_T(A,B)\le |Y\cap A|-I+|Y\setminus B|d .
$$
Thus $\min(k,|U|-k)d<1$ suffices for equivalence of separation and $I>b$ for all $b$. This is insensitive to an arbitrary common offset in the off-diagonal columns. If $|G_T(r,s)|\le\delta$ for distinct sites, one can take $d=2a\delta$. The separate absolute recovery bound is
$$
 |C_T(A,B)-I|\le (ak-I)\delta.
$$

The fixed-window proof uses count-normalized Landau convergence and RH. The moving-window proof instead starts from [the uniform rational Landau estimate](ActualUniformRationalLandau.lean). Order the sites as $x<m<n\le2x$. Since $m\nmid n$, the arithmetic main term vanishes. Also $1/\log(n/m)\le n/(n-m)\le 2x$. Under RH the Landau sum equals the ordinate sum. For large $T$ and $\log T\le4x$, the uniform error is $O(x\log T)$. After count normalization this gives $\delta\le Kx/T$. Take $T=(8K+1)x^3$ and use $|U|\le2x$. This choice makes $2|U|^2\delta<1$, independently of both support sets.

For distinct-height normalization, RH together with multiplicity one on the cutoff makes the occurrence-to-height map injective. The proof of **distinct_entry** uses this exactly once. Neither the moving bound nor the strict test uses a zero spacing or simplicity estimate.

## What can be shown independently for the prime supports

The Chebyshev upper bound in Mathlib gives $a,k\le Cx/\log x$ for all large $x$. The injection for $A$ sends $r$ to $r-2$. Only the size of a competitor is used, so it can contain arbitrary composite sites. Under RH, **sparse_cross** gives for every $x$ sufficiently large, every $T\ge x$ with $\log T\le4x$, and every $Y\subseteq U$ of size $k$,
$$
 \big| C_T(A,Y)-|Y\cap A| \big|\le \frac{D x^3}{T\log^2 x}.
$$
For any $\varepsilon>0$ the right side is below $\varepsilon$ throughout $L_\varepsilon x^3/\log^2 x\le T\le x^3$ once $x$ is sufficiently large. In particular at the prescribed height $T_x=x^3/\log x$ the error is $O(1/\log x)$. For every disjoint competitor,
$$
 C_{T_x}(A,B)-C_{T_x}(A,Y)\ge -2D/\log x .
$$
This one-sided bound follows by discarding the nonnegative integer $I$. The theorem **near_margin** gives the resulting eventual strict bound by $-\varepsilon$ for every $\varepsilon>0$, independently of whether the window contains a twin. When budget zero is feasible, this includes its maximizing competitor.

The theorem **prime_wave_iff** removes the entire competing cut from the question. Under RH,
$$
 \boxed{\text{unbounded twins}\quad\Longleftrightarrow\quad
  C_{x^3/\log x}(A,B)>\tfrac12\quad\text{for arbitrarily large }x.}
$$
Indeed a twin contributes at least one on the diagonal, while every disjoint optimizer scores below one half eventually. The question is now a lower bound for a specified oscillatory average. In particular, establishing merely $C_{T_x}>0$ without control against the residual would still allow $I=0$.

## A shorter height from signed cancellation (paper proof only)

Here is a way to improve the height without seeking a sharper entrywise Landau estimate. Under RH, for $T\ge x\ge 3$ with $T$ sufficiently large, on the integer sites of $(x,2x]$ one has
$$
 \|G_T-\mathrm{Id}\|_{\ell^2\to\ell^2}\ll x/T .
$$
All implicit constants are absolute. Restricting to any subset preserves this estimate.

**Proof.** Work with the unnormalized off-diagonal matrix and set its diagonal to zero at every step. Symmetrize over both signs of the ordinates, giving twice the original cosine sum. Smooth the sharp cutoff using
$$
 h_T=\mathbf1_{[-T,T]} * (\pi^{-1/2}e^{-t^2}),\qquad
 \widehat h_T(\xi)=2e^{-\xi^2/4}\sin(T\xi)/\xi
$$
in angular frequency, with the continuous value at zero. The replacement costs $O(\log(T+3))$ per entry. Indeed the difference decays like a Gaussian in the distance to the nearer endpoint, and each unit interval at height $t$ contains $O(\log(|t|+3))$ occurrences by [Riemann–von Mangoldt](https://arxiv.org/abs/2107.06506). This costs $O(x\log T)$ in operator norm.

For $u=\log(r/s)\ne0$, use the [Guinand–Weil formula, Carneiro and Chirre, Lemma 4](https://arxiv.org/pdf/1702.04099#page=9) with $f(t)=h_T(t)\cos(ut)$, rescaling its Fourier convention. The hypotheses hold since for fixed $T$ the test is entire and rapidly decreasing in each fixed horizontal strip. RH puts the zero arguments on the real line. The pole terms at $\pm i/2$ are uniformly bounded since $|u|\le\log 2$ and the translated Gaussian has uniformly bounded integral there.

* The prime-power terms involve the translates $\widehat h_T(\log n\pm u)$ with weights $\Lambda(n)/\sqrt n$. For $n\ge3$ the absolute sum is uniformly bounded by Gaussian decay in $\log(n/2)$ and a denominator bounded away from zero.
* For $n=2$ the entrywise bound is $O(x/(2r-s)+x/(2s-r))$ by $\log v\ge(v-1)/v$ for $v\ge1$. Both denominators are positive. The matrix $1/(2r-s)$ is a restriction of the discrete Hilbert transform $1/(i-j)$ to rows $2r$ and columns $s$, of norm at most $\pi$. Indeed on the circle the bounded function $i(\pi-\theta)$ for $0<\theta<2\pi$ has Fourier coefficients $1/n$ for $n\ne0$ and zero mean. Apply Parseval. The transpose has the same norm. Entrywise domination by these positive matrices suffices by testing against absolute values of both vectors. This part costs $O(x)$.
* For the archimedean term put $D(t)=\Re(\Gamma'/\Gamma)(1/4+it/2)-\log\pi$. Stirling's estimates give $D(t)=O(\log(|t|+3))$ and $D'(t)=O((1+|t|)^{-1})$. Hence $\|(h_TD)'\|_1\ll\log T$ by the two endpoint Gaussians in $h_T'$ and the decay of $h_T$ outside $[-T,T]$. Integrate the cosine against $h_TD$ by parts. Uniformly in $t$, the matrix $\sin(tu)/u$ off the diagonal has norm $O(x)$. It is a difference of diagonal unitary conjugates of the matrix $1/u$, divided by $2i$. The latter has entries $r/(r-s)+O(1)$ by the mean value theorem on the dyadic interval. Use the same discrete Hilbert transform bound and the row and column sum bound on the error.

Thus the unnormalized off-diagonal norm is $O(x\log T)$. Dividing by $2N(T)\gg T\log T$ proves the assertion.

For any competitor of size $k$, Cauchy–Schwarz now gives
$$
 \big|C_T(A,B)-C_T(A,Y)-(I-|A\cap Y|)\big|
 \ll (x/T)\sqrt{2a|Y\setminus B|}.
$$
The saving is for the signed difference against a common assignment. For prime supports, $a,k\ll x/\log x$ by Chebyshev's bound. At $T=x^2$ the error is $O(1/\log x)$, simultaneously for every competitor. Even $T=Cx^2/\log x$ with a sufficiently large constant works for unit-gap recovery. At $T=\tau x$ for fixed $\tau\ge1$ the bound is only $O_\tau(x/\log x)$, too large even on the expected twin-count scale. None of these upper bounds provides the missing sign.

## Testing independent positivity (paper argument)

At any height, if $A\cap B=\varnothing$, then $B$ itself is one of the disjoint competitors. No mixture, including a signed one, can produce strict separation in that case. This observation alone does not preclude proving the strict inequality by an independent estimate of the actual prime waves.

Here is a more specific obstruction to estimates using only marginal counts. Fix any finite list of congruence moduli, and take $Q$ a common multiple of them and $6$. Keep the actual $A$, all actual ordinates and hence every column score at every height. For all sufficiently large $x$ there exists an alternative upper set $B'$ disjoint from $A$ satisfying all the following conditions.

* It has the same size as $B$ in each class modulo $Q$.
* It differs from $B$ by a matching which moves each upper site by less than $2QR$ for a fixed $R$ independent of $x$.
* In each residue class every prefix count changes by at most $2R$.

To construct it, take a squarefree $R$ coprime to $Q$ with $\varphi(R)/R<1/4$, using divergence of the sum of prime reciprocals. The sites of $U$ in each nonempty class modulo $Q$ form an arithmetic progression with step $Q$. For large $x$, partition it into blocks of $R$ terms, attaching any final remainder to the preceding block. Each block contains at least $R$ and fewer than $2R$ terms. As $Q$ is invertible modulo $R$, each block contains at most $2\varphi(R)$ sites where $r-2$ is coprime to $R$, and at most $2\varphi(R)$ where $r$ is coprime to $R$. All primes involved exceed $R$. Thus the actual lower and upper populations in this block have sum less than $R$. Place the required number of upper marks outside $A$ in that block and match within the block. This proves all three properties. The prefix claim follows since only one partial block can contribute.

The synthetic $B'$ need not consist of primes. It shows precisely what information is lost if one retains only those marginal conditions and bounds for the common kernel. It defeats strict separation at **all** heights simultaneously. A proof for the actual $B$ must use additional arithmetic information.

For a finite list of heights write $g_i$ for the column scores and $q_i=C_{T_i}(A,B)$. For a feasible budget set
$$
 P_b=\{y\in[0,1]^U:\ \sum_s y_s=k,\ \sum_{s\in A} y_s\le b\}.
$$
Its extreme points are integral. Two fractional entries in the same group allow opposite perturbations. If there is just one in each group, tightness of the second constraint is impossible by integrality of $b$, and opposite perturbations again work. A lone fractional coordinate contradicts integrality of $k$. Finite minimax therefore gives
$$
 \max_{\eta\in\Delta}\left[\sum_i\eta_i q_i-
    \Psi_b\Big(\sum_i\eta_i g_i\Big)\right]
 =\min_{y\in P_b}\max_i (q_i-g_i\cdot y),
$$
where $\Delta$ is the probability simplex and $\Psi_b(g)$ denotes the cap for scores $g$. Thus mixing succeeds exactly when every fractional competitor is beaten at some height. With signed coefficients of $\ell^1$ norm at most one the right side is the minimum $\ell^\infty$ distance from the observation vector to the attainable score vectors. This describes the obstruction even when no single integral competitor matches all observations. Establishing a strictly positive value for the actual prime waves on unbounded windows remains open.
