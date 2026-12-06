# The unconditional prime number theorem and the cubic Möbius trial

The prime number theorem states that if $\pi(x)$ counts the primes $p\le x$, then
as $x\to\infty$,

$$
\frac{\pi(x)\log x}{x}\longrightarrow 1.
$$

The [Lean statement `pi_alt'`](NumberTheory/PrimeNumberTheorem/Consequences.lean#L920) uses
$\pi(\lfloor x\rfloor)$ for real $x$. The proof in this repository is adapted from the
[PNT+ formalization](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/a5154676af9aa3095150ee410cdda80555aa0642/PrimeNumberTheoremAnd/Consequences.lean).
Neither this statement nor the application below assumes RH, GUE, or pair correlation.

## The form used in the Möbius trial

Let $\mu$ denote the Möbius function. The arithmetic input is the classical limit

$$
m(N)=\sum_{d=1}^{N}\frac{\mu(d)}d\longrightarrow0.
$$

The local [`mobiusReciprocalSum_tendsto_zero`](NumberTheory/PrimeNumberTheorem/MobiusReciprocal.lean)
gets this inclusive integer sum from [`mu_pnt_alt`](NumberTheory/PrimeNumberTheorem/Consequences.lean#L2418)
by evaluating the latter at $x=N+1$. For the classical equivalence with the prime number
theorem, see [Tao, *A remark on partial sums involving the Möbius function*, equation (1)](https://arxiv.org/abs/0908.4323).

For $M(N)=\sum_{d=1}^{N}\mu(d)$ and $N\ge1$, [finite summation by parts](NumberTheory/MobiusReciprocalSum.lean)
gives the exact identity

$$
\frac{M(N)}N=m(N)-\frac1N\sum_{k=0}^{N-1}m(k),\qquad m(0)=0.
$$

Both terms on the right tend to zero. Thus the single arithmetic input supplies
$M(N)=o(N)$ as well.

## The verified consequence for the cubic trial

Write $h_y$ for the canonical Möbius row at cutoff $y$ and $e_y=\mathbf1-h_y$ for its
residual in the Pareto Hilbert space. The [single-row theorem](RH/CanonicalMobiusErrorEnergy.lean)
gives $\|e_y\|^2/y\to0$. For the weighted cubic trial $v_N$, define

$$
A_N=\sum_{N<j<N^3}\frac{(1-v_N(j))^2}{j(j+1)},\qquad
d_N=\max_{N\le y\le N^2}\frac{\|e_y\|^2}{y}\quad(N\ge1).
$$

The maximum $d_N$ tends to zero because every cutoff in it is at least $N$.
[`interior_le_row_envelope` and `interior_div_index_tendsto_zero`](RH/BurnolCubicRowTruncation.lean)
give

$$
0\le A_N\le4N d_N,\qquad \frac{A_N}{N}\longrightarrow0.
$$

This is the RiemannResearch application of the classical theorem. The factor $N$
in the bound leaves open whether $A_N$ itself tends to zero along any unbounded
sequence. The [signed row correlation criterion](CUBIC_MOBIUS_ROW_CORRELATIONS.md)
states exactly what would settle that question.

## Verification

The [September 2026 publication](https://github.com/Cnoack3/RiemannResearch/commit/e841611e50f744ce1c070f41e9b8258587bfae16) introduced the classical Möbius cancellation result in the repository. The cubic interior estimate was published in December 2026.

The complete project passed Bazel at [`d7ec33bb`](https://github.com/Cnoack3/RiemannResearch/commit/d7ec33bb97164a0b184bce7e065126a2fb6fcd5f).
A separate Lean check at that revision audited `pi_alt'`, `mu_pnt_alt`,
`mobiusReciprocalSum_tendsto_zero`, `canonicalMobiusHilbert_error_sublinear`, and
`interior_div_index_tendsto_zero`. Each reported only `propext`, `Classical.choice`,
and `Quot.sound`. The retained verification job is `job_Oh1k0aHcXZq3JHgWa2ZLSurmS2iqdVd1`.
