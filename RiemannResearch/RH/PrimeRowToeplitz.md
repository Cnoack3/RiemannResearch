# A finite Toeplitz test in one prime row

Fix a height $H$. Write $N=N(0,H)$ for the number of actual zeros with
$0<\gamma\le H$, counting analytic multiplicity. Keep the row count $n$
and row $j$ fixed. Let $p_r$ be the $m=n^3$ primes in the central part of
that row, and write $L_r=\log p_r$. The complete signed contour with lower
edge at $1$, inclusive upper edge $H$ and frequency $u$ is
[the repository's marked prime prefix](../Analysis/LandauPrimeCountingWindow.lean).
Its real part, averaged over the row at frequencies $kL_r$, is

$$
a_k=\frac1m\sum_{r=0}^{m-1}
\operatorname{Re}\operatorname{markedPrimePrefix}(1,H,kL_r)
=\frac1m\sum_r\sum_{0<\gamma\le H}
\cosh\big(k(\beta-\tfrac12)L_r\big)\cos(k\gamma L_r).
$$

The sum over zeros counts occurrences. The factor $\cosh$ uses horizontal
reflection of the actual prefix. The complete rectangle includes its
horizontal edges. An ordinate at the upper height is retained by the
right-hand limit. We have $a_0=N$, $a_{-k}=a_k$, and $a_1$ is the
[existing row contour](../Analysis/ReflectedPrimeRowContour.lean).

## The finite statement

Put $K=4mN$ and form $T=(a_{j-k})_{0\le j,k<K}$. Then

$$
T\succeq 0\quad\Longleftrightarrow\quad
\beta=\tfrac12\text{ for every occurrence at }0<\gamma\le H.
$$

For a nonempty prefix the matrix needs the values $a_0,\ldots,a_{K-1}$.
For an empty prefix $K=0$ and both conditions hold. The scale $\log 3$
alone is enough, giving $K=4N$ and harmonics at $k\log 3$. Taking all
heights gives an equivalent formulation of RH. Each height has a finite
matrix, and the number of required harmonics grows with the zero count.
A proof of positivity for these arithmetic contours at unbounded heights
is still missing. The finite test does not require a sampled Airy limit.

## What the quadratic form measures

For one prime and one zero put $u=(\beta-\tfrac12)L_r$ and $v=\gamma L_r$.
The four nodes $z_{s,t}=\exp(su+itv)$ for $s,t\in\{1,-1\}$ are paired by
$z_{s,t}\mapsto z_{-s,t}=1/\overline{z_{s,t}}$. If
$P(z)=\sum_{j<K} c_j z^j$, the contribution of this label to the quadratic
form equals

$$
\frac14\sum_{s,t=\pm1}
\operatorname{Re}\Big[P(z_{s,t})\overline{P(z_{-s,t})}\Big].
$$

Indeed $z_{s,t}^{\,j}\overline{z_{-s,t}^{\,k}}
=\exp((j-k)(su+itv))$. Averaging over the two signs gives the product of
the hyperbolic cosine and cosine defining the moment. When $u=0$, every
pair coincides and the displayed form averages squared moduli.

For the converse, prescribe $P(z)=\log|z|$ on the union of **all distinct
nodes** contributed by the row and the prefix. There are at most $K$
nodes, so Lagrange interpolation gives a polynomial of degree $<K$ for a
nonempty set. Repeated nodes receive the same value even if their prime
or zero labels differ. The values in each pair are $su$ and $-su$.
The resulting vector satisfies the exact identity

$$
c^*Tc=-\left(\frac1m\sum_r L_r^2\right)
\sum_{0<\gamma\le H}(\beta-\tfrac12)^2.
$$

The scale factor is strictly positive. Any single horizontal defect
therefore contradicts positive semidefiniteness. The proof does not
assume simplicity, distinct phases or rational independence. The
witness is used to prove the equivalence. Computing the contour entries
on the arithmetic side does not require the witness coefficients.

## What an approximation can certify

The square identity uses an **unnormalized** coefficient vector. A close
pair of nodes can force large interpolating coefficients. There is no
uniform lower bound here for the magnitude of a negative eigenvalue.
In the critical case at most $2mN$ nodes are distinct, and the Gram
matrix of size $4mN$ is singular whenever $N>0$. Tiny negative
eigenvalues in floating-point arithmetic therefore need error analysis.

For a symmetric approximate matrix $\widetilde T$ whose entrywise error
is at most $\eta$, a direct estimate gives
$|c^*(T-\widetilde T)c|\le\eta\|c\|_1^2\le K\eta\|c\|_2^2$.
An upper bound strictly below zero for the exact form at one vector
would certify failure of criticality in this prefix. The inequality
$\widetilde T\succeq-K\eta I$ for approximations with arbitrarily small
certified $\eta$ would imply $T\succeq0$ by passage to the limit at this
fixed height. A single test at a positive tolerance leaves defects of
sufficiently small size unresolved. These observations about numerical
tolerances are separate from the exact Lean theorem.

## Sources and proofs

- [FiniteReflectedToeplitz.lean](../Analysis/FiniteReflectedToeplitz.lean)
  gives the polynomial identity, interpolation witness and positivity
  criterion for an arbitrary finite family with strictly positive weights.
- [PrimeRowToeplitz.lean](../Analysis/PrimeRowToeplitz.lean)
  applies the criterion to complete row contours. The declarations
  `sampledContourToeplitz_energy_witness`,
  `primeRowToeplitz_positive_iff_critical` and
  `primeThreeToeplitz_positive_iff_RH` specify the exact conclusions.
- [Mathlib's Lagrange interpolation](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/LinearAlgebra/Lagrange.lean)
  supplies the evaluation and degree bounds used in the proof.
- [Chapter 5 of *Toeplitz Matrices and Operators*](https://www.cambridge.org/core/books/abs/toeplitz-matrices-and-operators/toeplitz-matrices-moments-spectra-asymptotics/9944443BA4C7305190F77E1CAC95FD85)
  treats the trigonometric moment problem and positive Toeplitz matrices.
  The finite paired-node argument above supplies the converse specific
  to the reflected exponential moments.
- [Ford and Zaharescu (2005)](https://doi.org/10.1515/crll.2005.2005.579.145)
  provides background for the Landau contour method.
  [Their preprint](https://arxiv.org/abs/math/0405459) gives the
  relevant explicit formula in Lemma 1. The finite positivity test here
  follows from the repository's exact contour identity and interpolation.
