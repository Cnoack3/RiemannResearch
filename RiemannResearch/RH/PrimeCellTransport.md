# Prime cells, Fourier uniqueness, and the Mellin count law

**Conclusion.** The proposed operator admits a normalization that transports
orthogonal projections. The same operation fails to transport the sine law.
Even after pointwise normalization there is a two-point discrepancy on the
Fourier side. On the Mellin side the unscaled finite prime laws have counts
tending to infinity in probability on each fixed positive-measure window.
This leaves microscopic GUE for randomly translated zeta zeros open.

## 1. What the zero ordinates determine

[OrdinateFourierRigidity.lean](../Analysis/OrdinateFourierRigidity.lean)
uses RH and simplicity of the nontrivial zeros. All other results below
on prime-cell normalization and the finite laws are unconditional.

Suppose an entire function $f$ satisfies $|f(z)|\le C\exp(L|z|)$ and
$f(\gamma)=0$ at all positive ordinates. If $f(a)\ne0$, apply the
[Jensen bound](../Analysis/LiCriterionImport/Hadamard/ZeroCounting.lean)
to $g(z)=f(a+z)$ at radius $4T$. For $T>\max(1,|a|)$ the shifted
ordinates through $T$ are all in the disk of radius $2T$. RH and
simplicity make the occurrence-to-ordinate map injective. Hence

$$
 N(T)\log 2\ \le\ \log C+5LT-\log |f(a)|,\qquad C\ge1 .
$$

This contradicts the project's $N(T)\gg T\log T$. This is `entire_unique`.
In `samples_unique` take a measure $\mu$ supported almost everywhere
on $[-B,B]$, a density $b\in L^1(\mu)$, and any fixed real $k\ne0$.
Apply that theorem to

$$
 f(z)=\int b(u)e^{-ikzu}\,d\mu(u).
$$

The bound follows from $|f(z)|\le\|b\|_1e^{B|k||z|}$. Fourier
uniqueness now gives $b=0$ almost everywhere if all the samples vanish.
In particular `unit_band` proves the triviality of the $L^2(0,1)$
annihilator at $k=2\pi$. By Hilbert space duality, the exponentials
$e_\gamma(u)=e^{2\pi i\gamma u}$ are total. The estimate uses the original
heights. It supplies neither a uniform lower frame bound nor any gap statistics.

## 2. Normalize the given operator on its support

Use $I_n=(1/(n+1),1/n]$, $w_n=|I_n|=1/[n(n+1)]$ and $g_p(n)=\{n/p\}$.
For $H=\ell^2(\mathbb N_{\ge1},w)$ let
$V=\overline{\operatorname{span}}\{g_p:p\text{ prime}\}$. The formula is

$$
 Ah=\sum_p g_p\int_{I_p}h(u)\,du .
$$

Let $e_p=\mathbf1_{I_p}/\sqrt{w_p}$ and $E$ be their closed span. The
coefficients $x_p=\langle e_p,h\rangle$ are square summable. Since
$\sum_p \|\sqrt{w_p}g_p\|^2\le\sum_p w_p\le1/2$, Cauchy-Schwarz gives
absolute convergence in $H$ and boundedness. The map kills $E^\perp$,
including the entire first cell. On $E$ it is injective, by the exact readout

$$
 D_p Ah=\sqrt{w_p}x_p,\qquad
 D_p f=f(1)-f(p)+f(p-1).
$$

Indeed $D_p g_q=\mathbf1_{p=q}$ for primes, by taking a first difference.
The Lean implementation `read_original` uses the equivalent continuous
Möbius coefficient functional. In these coordinates $A$ has dense range
in $V$. The columns have norms tending to zero, so no bounded
postcomposition can map all of them to unit vectors.

Use ordered Gram–Schmidt on $\sqrt{w_p}g_p$, in order of increasing prime.
Write $q_j$ for the orthonormalized columns, starting at $j=0$, and $p_j$
for the corresponding primes. Define

$$
 Uh=\sum_{j\ge0}x_{p_j}q_j,\qquad
 U^*U=P_E,\quad UU^*=P_V,\quad
 U P_{E_N}U^*=P_{V_N}.
$$

Here $E_N$ and $V_N$ use the first $N$ primes. This choice preserves
every prefix. A polar decomposition also gives a partial isometry
with these same two full support projections. It can mix prefixes.
The ordered choice requires no unbounded inverse on arbitrary inputs.

[PrimeCellNormalization.lean](PrimeCellNormalization.lean) checks the literal
real integral on the cells, its coefficient representation `bandA_of_coeff`,
summability and injectivity of `original`, `original_span`, the linear
isometry `transport`, `transport_range`, and `transport_prefix`. Its real
Hilbert coordinates are those of the normalized indicators. The displayed
adjoint identities follow by extending the isometry by zero off $E$
and complexifying. In particular, totality from Section 1 and boundedness
imply that both families $Ae_\gamma$ and $Ue_\gamma$ span $V$ after closure,
where $e_\gamma$ denotes the exponential.
Separately `ordinate_synthesis` proves density of the normalized images
of the project's actual [log-cosine rows](ParetoOrdinateCosineCompleteness.lean)
without assumptions.

In the weak form `dual_rigidity`, take a real $w\in V$ and define
$b_w(u)=\langle w,g_p\rangle$ on $I_p$ for primes and zero elsewhere.
This is the adjoint density, bounded by $\|w\|$. The actual Fourier
readings at the positive ordinates are

$$
 \int_0^1 b_w(u)e^{-2\pi i\gamma u}\,du
 =\sum_p \langle w,g_p\rangle
 \frac{e^{-2\pi i\gamma/(p+1)}-e^{-2\pi i\gamma/p}}{2\pi i\gamma}.
$$

The equality follows by integrating each constant cell. The sum is
absolutely convergent since the integral on each cell is bounded in
modulus by $w_p\|w\|$. If all these readings vanish, `unit_band` gives
$b_w=0$ almost everywhere. Every cell has positive measure, so $w$ is
orthogonal to every $g_p$ and therefore zero. The Lean theorem uses
the integral version and checks the cell values and the final implication.

## 3. Fourier obstruction even after diagonal normalization

Take the Fourier band $(0,1]$. Its projection kernel is the sine kernel
up to a phase. At separation one the sine kernel vanishes. For a frequency
$x$ put

$$
 b_j(x)=\int_{I_{p_j}}e^{2\pi i x u}\,du,\qquad
 K_E(x,y)=\sum_j\frac{b_j(x)\overline{b_j(y)}}{w_{p_j}}.
$$

This is the Gram kernel of the images of the waves under any partial
isometry with initial space $E$ (using the convention linear in the first
entry). It is also the Fourier projection kernel on the prime-cell
subspace, up to conjugation. Each summand is bounded by $w_{p_j}$,
so the kernel is continuous by uniform convergence and the diagonal is
at most $1/2$ everywhere. A pointwise rescaling to diagonal one does
not restore the missing correlation. Indeed

$$
 \Im K_E(1,0)=\sum_p\int_{I_p}\sin(2\pi u)\,du
 \ge \int_{1/3}^{1/2}\sin(2\pi u)\,du=\frac1{4\pi}.
$$

All remaining summands are nonnegative. Put $d_x=K_E(x,x)$.
Both $d_0,d_1$ are positive, so

$$
 1-\frac{|K_E(1,0)|^2}{d_1d_0}
 \le 1-\frac1{4\pi^2}<1 .
$$

The left side is the determinant with unit diagonal. Any phases cancel.
By continuity the discrepancy with the sine determinant holds on a
neighborhood of the pair. This addresses the almost-everywhere nature
of correlation densities. We need no assumption that the pointwise
rescaling defines a DPP. [PrimeCellFourier.lean](PrimeCellFourier.lean)
checks the kernel formulas at zero and on the diagonal, the bound
`mass_half`, `separation_one` and `normalized_pair_deficit`.

## 4. Mellin obstruction in the actual finite laws

For angular frequency $t$, set $s=1/2+it$, use $d\nu=dt/(2\pi)$ and write

$$
 \mathcal M g_p(t)=\int_1^\infty g_p(\lfloor x\rfloor)x^{-s-1}\,dx
 =\frac{\zeta(s)}s(p^{-1}-p^{-s}).
$$

The [arithmetic identity](ParetoAtomMellinSignature.lean) and
[Plancherel identity](ParetoMellinIsometry.lean) hold for the actual
generators. Write $\phi_j=\mathcal M q_j$. The projection law at rank
$N$ has kernel $K_N(t,u)=\sum_{j<N}\phi_j(t)\overline{\phi_j(u)}$.
Its labeled probability density is $\det[K_N(t_i,t_j)]/N!$ relative
to $\nu^N$. Rotating the orthonormal basis within the same prime
prefix leaves this law invariant.

[PrimeCellMellinLaw.lean](PrimeCellMellinLaw.lean) checks orthonormality,
the actual probability measure `primeLaw`, and the following conclusions.

* At a critical-line zero, the canonical finite diagonal vanishes
  (`vanish_at_zero`). Values on a null set alone do not distinguish laws.
* Otherwise $K_N(t,t)\to\infty$ (`prime_diagonal_atTop`). If the diagonal
  were bounded, the real and imaginary parts of Mellin evaluation would
  each have a Riesz representative on the prime span. But
  $v_p=\sqrt p\,g_p$ is weakly null, and the exact modulus estimate in
  [PrimeMellinWindowMass](PrimeMellinWindowMass.lean) gives
  $\big||\mathcal M v_p(t)|-|\zeta(s)/s|\big|\le p^{-1/2}|\zeta(s)/s|$.
* For every fixed measurable $I$ of positive $\nu$-measure, monotone
  convergence gives $\int_I K_N(t,t)\,d\nu(t)\to\infty$ (`prime_trace_atTop`).
  Thus on a bounded interval of positive length the full projection
  cannot be locally trace class. A locally trace-class compression
  would bound all these finite subprojection traces.
* For the count $X_N(I)$, the generating function is the product of the
  Bernoulli generating functions for the eigenvalues of the compression
  (`count_pgf`). In particular `prime_bounded_count_tendsto_zero` proves
  $\mathbb P(X_N(I)\le m)\to0$ for each fixed $m$. The proof bounds this
  probability by $2^m\exp(-\mathbb E X_N(I)/2)$. The probability of an
  empty window thus tends to zero. For a unit-intensity sine process on
  an interval of length $0<\ell<1$, it is at least $1-\ell$ by Markov's
  inequality. See [Hough, Krishnapur, Peres and Virág](https://arxiv.org/abs/math/0503110)
  for the general determinantal count theorem.

## 5. What is missing for GUE

An isometry transports the subspace. A point-process observable also
uses multiplication by spatial test functions. Nothing above identifies
these observables for the arithmetic zeros and for a normalized Mellin
projection. The fixed-window comparison fails as shown above.

For a possible microscopic comparison, let $Y$ be uniform on $[T,2T]$
and $Z_T=\sum_\gamma\delta_{(\gamma-Y)\log(T/(2\pi))/(2\pi)}$. For a
candidate centered and rescaled finite Mellin kernel $L_{N,T,Y}$ on
Lebesgue coordinates one could seek, for every nonnegative continuous
compactly supported $f$, the two estimates

$$
 \left|\mathbb E e^{-Z_T(f)}-\mathbb E\det(I-M_h L_{N,T,Y}M_h)\right|=o(1),
 \qquad
 \mathbb E\|M_h(L_{N,T,Y}-K_{\sin})M_h\|_1=o(1),
 \qquad h=\sqrt{1-e^{-f}} .
$$

Here $M_h$ is multiplication by $h$, the norm is trace norm, and
$N=N(T)$. They would suffice by continuity of the Fredholm determinant
and boundedness of these Laplace functionals. Neither estimate is proved
here. In particular the Fourier uniqueness theorem cannot supply the
first, which concerns statistical weights. These are sufficient conditions for this particular comparison.
