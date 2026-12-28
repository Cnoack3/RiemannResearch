# Which signed character terms can cause a crossing?

Mixed TP-06, continuing paper-4473. The [Lean module](Analysis/DirichletCrossTerms.lean)
uses the height-one window and notation of the
[original reduction](THEOREM_CATALOG_DIRICHLET_HEIGHT_ONE_20261227.md).
The namespace is `RiemannResearch.Analysis.DirichletCrossTerms`.

**Status.** At the stated degree we can remove every tuple with a repeated
character without changing the answer to the threshold test on sufficiently
large blocks. The remaining signed sum must reach 1 on arbitrarily large
blocks to prove TP-06. That lower bound is open.

## The characters and the hypotheses

Use $L=\log X$, $R=3L/8-2$, $M=\lfloor e^{7L/4}\rfloor$, and a prime
$q>2M$ with $\log(4q)\le3L$. Set $N=\varphi(q)$ and
$d=2\lceil3L\rceil$. Write $Z_\chi$ for the actual height-one sum with
multiplicity and $b_n$ for the real Fourier weight of paper-4473.
Use the signed summands

$$
c_\chi(n)=
\frac{\Re\big[(\overline{\chi(-n)}-\overline{\chi(n)})Z_\chi\big]}
{N b_n\log n},\qquad r_n=\sum_\chi c_\chi(n).
$$

Even characters contribute zero. For this even $d$, the moment in the
original question is exactly

$$
P_d=\sum_{X<n\le 2X}(4/3)^d r_n^d r_{n+2}^d.
$$

Dirichlet GRH enters through the count of zeros with multiplicities and
the tail control of the preceding module. As in paper-4473,
`bandFormula` includes the window-specific Guinand–Weil identity for
odd characters, the modulus restrictions and coverage of the extended
block. It is a hypothesis in the formal result. Its application to these
windows is explained in the previous paper. The cofinal equivalence
also needs such a level on every sufficiently large block.

## Uniform control of one contribution

`inside`, `low_bound` and `control` use the actual zeros. The height-one
taper has absolute value at most one on the low slice, so
$|Z_\chi|\le K\log(4q)$ uniformly. Calibration with that same $K$ gives
$K\log(4q)/\cosh^2 R\le b_n\log n/16$. Consequently

$$
|c_\chi(n)|\le A=\frac{\cosh^2 R}{8N}.
$$

Calibration with the tail constant also gives
$|r_n-\Lambda(n)/\log n|\le 1/16$. These two estimates apply together
on $(X,2X+2]$.

## Removing arbitrary ordered pairs

For each $n$ fix any set $B_n$ of at most $2N$ ordered character pairs.
No independence or uniformity of the choice is required. Write

$$
C_n=\sum_{(\chi,\psi)\notin B_n}c_\chi(n)c_\psi(n+2),\quad
D_n=\sum_{(\chi,\psi)\in B_n}c_\chi(n)c_\psi(n+2).
$$

`split_pairs`, `sparse_bound`, `level_room` and `graph_cost` give

$$
r_n r_{n+2}=C_n+D_n,\qquad
|D_n|\le |B_n|A^2\le\frac{\cosh^4 R}{32N}
\le \eta=\frac1{32X^{1/4}} .
$$

Indeed $e^{L/4}\cosh^4 R\le N$ for $L\ge8$ at this level. This covers
the diagonal and the inverse-character pairing together.
Once $\eta\le1/512$, `signed_gap` gives the separation below.

| Arithmetic case | Bound on the signed sum |
| --- | --- |
| Both endpoints prime | $C_n\ge449/512$ |
| At least one composite | $|C_n|\le307/512$ |

The first bound follows from $(15/16)^2-\eta$. The second uses
$(17/16)(9/16)+\eta$, including prime powers. Thus $C_n>3/4$ exactly at
twin starts. For $S_d=\sum_n (4|C_n|/3)^d$, `moment_error` and `robust_moment`
also control the effect of exponentiation,

$$
|S_d-P_d|\le[(1+2\eta)^d-1]\,[P_d+X(2/3)^d].
$$

The two tests $S_d\ge1$ and $P_d\ge1$ agree when $X(4/5)^d<1$.
Pairwise exclusions in each factor still permit repetitions across factors.

## Removing every repetition across all positions

Define a fully signed statistic with $m=2d$ ordered slots,

$$
F_d=(4/3)^d\!\!\sum_{X<n\le2X}
\sum_{\substack{\chi_1,\ldots,\chi_{2d}\\ \text{pairwise distinct}}}
\prod_{j=1}^d c_{\chi_j}(n)
\prod_{j=d+1}^{2d} c_{\chi_j}(n+2).
$$

The distinctness refers to the characters themselves. A nonreal
character and its distinct conjugate can both occur. There is no
absolute value around this expression or its summands.
`distinctMoment` evaluates the ordered sum after dividing each row by
$s_n=\max(1/2,|r_n|)$ and restoring the same factors outside the sum.

For a list $w$ of rows $f_j$, let $I(w,U)$ denote the injective sum on
the available indices $U$. Separating terms by the position occupied by
$i\in U$ gives the exact identity

$$
I(w,U)-I(w,U\setminus\{i\})=
\sum_j f_j(i)\, I(w\setminus j,U\setminus\{i\}).
$$

Here $w\setminus j$ deletes position $j$ exactly once. The normalized
rows satisfy $|\sum_i f_j(i)|\le1$ and $|f_j(i)|\le t=2A$.
`erase_expansion` and `distinct_error` use induction on the remaining
number of positions. At most $m$ missing indices change a signed row
sum by at most $mt$. The formula above bounds the effect of deleting
one more index by $2mt$ as long as shorter injective sums are bounded by 2.
After summing over the first index the new error is at most
$2m(t+Nt^2)$. Thus the total error is bounded by
$\lambda=2m^2(t+Nt^2)$, and $\lambda\le1$ supplies the bound 2
needed in the induction. The estimate uses cancellation before taking
absolute values.

Restoring the multipliers costs at most the original term plus $(4/5)^d$
per site. If a floor $1/2$ is used, the other row is at most $17/16$,
and $(4/3)(1/2)(17/16)<4/5$. The Lean results
`collision_error` and `penalty_estimate` yield

$$
\boxed{\quad |F_d-P_d|\le \lambda[P_d+X(4/5)^d],
\qquad \lambda\le \frac{5d^2}{2X^{1/4}}.\quad}
$$

This controls the **signed total** of all tuples having at least one
repetition. It gives no bound of that size on the sum of their absolute
values. For the chosen degree, both $\lambda$ and $X(4/5)^d$ tend to zero.
The Lean proof uses explicit conservative bounds of $1/4$ for both
quantities for all sufficiently large $X$.

## Exact remaining statement

If there is a twin start then $P_d\ge(75/64)^d\ge2$ eventually and
$F_d\ge 2-(2+1/4)/4=23/16$ by the lower affine bound.
If there is none, $P_d\le 1/4$ and $F_d\le3/8$.
Thus `distinct_iff` and `cofinal_distinct` reduce the problem to

$$
\forall B\ \exists X\ge B,\ q\text{ admissible},\qquad F_d(X,q)\ge1.
$$

The estimate rules out repeated characters as the sole source of a
crossing. The genuinely distinct sum still contains both signs. Neither
the absolute error bound nor positive semidefiniteness proves that this
sum crosses 1.

The separate [CRT lower bound](Analysis/TwinCRTWindow.lean) does not
supply the missing strictness. Under its lift estimate it gives
$R_X\ge-S-\mathrm{saving}(X)/2$. Its exact identity $R_X=T_X+\mathrm{offZero}_X$
permits $T_X=0$ at that precision. The CRT test requires both primes
inside the block, while the moment here counts starting points.
