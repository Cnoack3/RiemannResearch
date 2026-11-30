# Dyadic zeta ordinates at a prescribed real angular scale

Fix any real α ≠ 0. For positive ordinates U < γ ≤ 2U of actual zeta zeros ρ = β+iγ, counted with multiplicity, set L = log U, N_U = N(2U)−N(U), s = (γ−U)/U and x = {αγ}. The empirical probability on [0,1] × [0,1] × (ℝ/ℤ) is μ_U. Its comparison law is ν = δ_{1/2} ⊗ ds ⊗ dx. Use absolute distance in each real coordinate, unit-circumference geodesic distance on the circle and their sum on the product. All limits below are unconditional mathematical deductions. The dyadic prime-coordinate Lean interface and its separately supplied hypotheses are documented in [the previous joint transport note](../WASSERSTEIN_DYADIC_FIRST_MOMENTS_20261125.md).

## Sharp order for one arbitrary prescribed scale

For every fixed α ≠ 0,
\[
 (3/4-\log 2+o(1))/L \ \le\ W_1(\mu_U,\nu)\ \ll_\alpha\ 1/L .
\]
The upper bound includes the real part and the relative height. It holds at any prescribed scale, including exceptional scales in the metric interval theorem. The lower bound follows solely from the relative height and applies even if the angular marginal has smaller discrepancy.

Here are details of the upper bound. In a unit-Lipschitz real test subtract its value at a fixed anchor, so its sup norm is bounded by the diameter of the product. Replacing β by 1/2 costs at most Σ|β−1/2|. By zero reflection and Selberg's uniform one-quarter density bound, the unnormalized number in the dyadic window with |β−1/2|>v is at most CUL exp(−Lv/4). Thus for 0≤B≤L/8,
\[
 \sum_{U<\gamma\le2U}|\beta-1/2|e^{B|\beta-1/2|}
 \le CUL\int_0^\infty(1+Bv)e^{-(L/4-B)v}dv\ll U .
\]
The same estimate at B=0 handles the first-coordinate replacement. [Ford–Zaharescu, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

Write f(s,x) for the restriction to β=1/2. Convolve it only in x with the nonnegative, normalized Jackson kernel of degree at most H. Its geodesic first moment is O(1/H). For instance take the square of the degree-(m−1) Fejér kernel divided by its integral, with m=⌊H/2⌋+1. The Fejér kernel is O(min(m,1/(m||x||²))) and is ≫m on |x|≤1/(4m). These bounds give the claimed first moment and degree. The approximation P(s,x)=Σ_{|k|≤H} b_k(s) e^{2πikx} incurs O(N_U/H). Every b_k has sup norm and Lipschitz constant O(1) in s. Because the convolution is positive, the angular derivative of P has sup norm at most one. A Laurent polynomial of degree ≤H and sup norm M on the unit circle has modulus ≤M max(|z|,1/|z|)^H; apply the maximum principle to z^H times the polynomial and use the reciprocal variable outside the circle. Applying this to the angular derivative and integrating in imaginary height therefore bounds the cost of replacing γ by γ−i(β−1/2) in the angular argument by O_α(Σ|β−1/2| exp(2π|α|H|β−1/2|)). The relative-height argument stays real. Choose H=⌊c_α L⌋ with 0<2π|α|c_α<1/8. Both costs are O_α(U).

It remains to sum the complexified modes. By conjugation and the symmetry ρ↦1−conj(ρ) at each positive ordinate it suffices to consider X_k=exp(2π|α| k), 1≤k≤H. For U≤t≤2U, the uniform Landau formula of Ford–Zaharescu, divided by √X_k, bounds the cumulative mode by
\[
 \left|\sum_{0<\gamma\le t}X_k^{\rho-1/2}\right|
 \ll_\alpha U(1+k)e^{-\pi|\alpha|k}+\sqrt{X_k}\log^2(2UX_k)
                   +\frac{\log(4U)}{\sqrt{X_k}\log X_k}.
\]
Indeed the nearest-prime-power term has magnitude at most tΛ(n_{X_k})/(2π√X_k), and Λ(n_{X_k})≪log(2X_k) since the nearest prime power is ≤2X_k. This is valid arbitrarily close to a resonance. It requires no Diophantine separation for α. The differences of cumulative sums over (U,t] obey twice the same envelope. Abel summation against b_k((t−U)/U) costs a factor at most its sup norm plus its total variation, uniformly bounded. Summation in k gives O_α(U): the first envelope is summable after division by U, and the others total o(U) since X_H≤U^{1/8}. [Ford–Zaharescu, Lemma 1](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

The zero mode uses only Riemann–von Mangoldt. Against any bounded Lipschitz b_0, the Stieltjes error from its smooth main term is O(L). The smooth height density is proportional to L−log(2π)+log(1+s). Its deviation from uniform costs O(U) unnormalized. Dividing all errors by N_U ≍ UL and applying compact Kantorovich–Rubinstein duality proves the upper bound. For the lower bound use the test s. Its empirical mean exceeds 1/2 by
\[
 \frac{3/4-\log2}{L-\log(2\pi)+2\log2-1}+O(1/U),
\]
because ∫₀¹(s−1/2)log(1+s)ds=3/4−log 2. This also verifies the stated normalization.

## A signed first-order law for smooth joint tests

Write g_α for the Ford–Zaharescu circle density (for negative α reflect the positive-scale density). It vanishes unless |α|=a log p/(2πq) for a prime p and coprime positive integers a,q. For every C¹ test F on the full compact product, periodic in x, let f(s,x)=F(1/2,s,x), and let m=2log 2−1. Then
\[
 \lim_{U\to\infty}\frac{1}{U}\left(
   \sum_{U<\gamma\le2U} F(\beta,s,\{\alpha\gamma\})
      -N_U\int_0^1\int_0^1 f(s,x)\,dx\,ds\right)
  =\int_0^1\int_0^1 f(s,x)\left(g_\alpha(x)+
      \frac{\log(1+s)-m}{2\pi}\right)dx\,ds .
\]
Thus the bias in this test class is the sum of the resonant angular bias and the universal relative-height bias. Reflection cancels the signed first-order horizontal displacement exactly. Indeed pair β at each height with 1−β, including multiplicity. For |β−1/2|≤η, the Taylor error after the linear term is at most |β−1/2| times the modulus of continuity of ∂_βF at η. The larger displacements cost o_η(U) by Selberg's density bound for each fixed η>0. First send U to infinity and then η to zero.

On the critical slice first take f(s,x)=b(s)e^{2πikx} with b smooth. For k≠0 the cumulative character sum is t ∫e^{2πikx}g_α(x)dx+o(t), by the fixed-mode theorem of Ford–Zaharescu. Partial summation from U to 2U gives U(∫b)(∫e^{2πikx}g_α)+o(U); the cumulative o(t) is uniformly o(U) on this dyad. For k=0 the explicit smooth height density above gives (U/(2π))∫b(s)(log(1+s)−m)ds+O_b(L). Finite sums of these tests are dense in C¹ of the height–circle cylinder in C¹ norm (smooth extension in the interval coordinate, mollification, then angular Fourier truncation). The proved W₁ bound and N_U/U ≍ L give an operator norm bound independent of U on C¹ tests. Density yields the displayed limit. [Ford–Zaharescu, Theorem 1 and Corollary 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

Neither the transport norm nor this C¹ limit controls the supremum over discontinuous angular interval tests at the signed U scale. The [metric interval theorem](MetricZetaOrdinateIntervalDiscrepancy.md) treats sharp intervals for almost every scale. The present argument treats any single prescribed scale and keeps both of the real zero coordinates.
