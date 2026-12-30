# Shift two in the actual zeta spectrum

[Lean declarations](Analysis/ShiftTwoRigidity.lean) in `RiemannResearch.Analysis.ShiftTwoBias`.

Source is the user-provided *Prime powers, zeta ordinates and the twin-prime surplus*
(27 December 2026), pp. 9, 16–20, 28 and 30–31. The spectral readings in
the Lean distance theorem use the existing Guinand band. The analytic
comparison with the paper's distinct-index sum is given separately below.

## Established in Lean

On $W_X=(X,2X+2]$ let $u$ be one minus the Guinand reading, set to zero
at perfect powers. Let $v(n)=1_{\mathbb P}(n)\log n$ and
$U_X=\sum_{W_X}(u-v)^2$. Write $P_X$ for the log-weighted twin mass
with starts in $I_X=(X,2X]$.

For any real height floor $H$, let $D_X(H)$ be the infimum of
$\sum_{W_X}(u-z)^2$ over finite real Mellin syntheses from the actual
positive zeta ordinates above $H$ subject to $z(n)z(n+2)=0$ on $I_X$.
Both endpoints are values of one column.

* `avoiding_midpoint` writes **every** vector of readings on $W_X$ as
  the midpoint of two avoiding syntheses from the same actual tail.
  Split the indices into $0,1$ and $2,3$ modulo four, then double the
  retained entries in each part. This rules out a convex separator in
  the vector of values alone. The synthetic columns need not preserve
  the Guinand amplitudes or satisfy prime progression estimates.
* `feasible_eq` proves the entire set of feasible losses is independent
  of $H$ by interpolation at the distinct nodes $\log n$. This is unconditional.
* `removed_le_mass` and `distance_upper` use a competing column that
  deletes the starting endpoints of all twin edges. For every $t>0$,
  $$tD_X(H)\le (t+1)U_X+t(t+1)P_X.$$
  The difference in the rowwise quadratic estimate is the square
  $((u-v)-t(v-z))^2$.
* Under RH, `reading_error` and `distance_gap` give a single $C$ with
  $|u-v|\le C/X$ and $U_X\le 2C^2/X$ for large $X$.
  If the block is empty then $0\le D_X(H)\le 2C^2/X$.
  A twin forces $D_X(H)\ge(\log X-C/X)^2$, since every feasible
  column must vanish at one of its two endpoints. All bounds are uniform in $H$.
* `unit_test` and `unit_test_cofinal` use the fixed threshold $D_X(H)>1$.
  It detects an occupied block exactly for all sufficiently large $X$.
* `distance_limsup` gives a dichotomy for every sequence $H_X$ under RH.
  The extended limsup is zero for finitely many twins and positive infinity
  for infinitely many. No GRH, simplicity or pair-correlation hypothesis enters.
* `excess_limsup` gives the same dichotomy for any $E_X$ with $E_X-P_X\to0$.
  `excess_iff_distance` equates both extended limsups and identifies
  strict positivity with the unbounded-prime statement.

## Conditional research reduction

For the statistic $E_X=\mathcal O_X-\mathcal B_X$ the Lean comparison
takes the vanishing absolute error as an explicit input. On paper it follows
from (K)–(L). The Guinand band used for $D_X(H)$ is a different spectral
reading. No identification of the two kernels is assumed.

**Open in Lean.** Prove the analytic comparison for the paper's specific
weight and distinct-index statistic.

**Open arithmetic step.** Show $D_X(H_X)$ exceeds a fixed positive
constant on arbitrarily large blocks under RH and Dirichlet GRH.
Changing the height floor cannot establish this. On a twin-free block
the prime log vector itself is an admissible interpolation target.
The results here do not close TP-06.

## An analytic refinement for the paper's actual weights

This part is a paper argument only. Use the notation of (I)–(L), allow
$A=4X$ or $8X$, and use all signed zero occurrences. Set
$M_j=\int_{-1}^1 u^j\theta(u)\,du$. For $n\in W_X$, put
$Z_n(A)=-2\pi\sqrt n\sum_\gamma w_A(\gamma)n^{i\gamma}$.
The gamma correction is positive and has the exact formula

$$
e_n(A)=Z_n(A)-\Lambda(n)
=2\pi\sum_{k\ge1}n^{-2k}w_A(-ia_k),\qquad a_k=1/2+2k.
$$

Indeed the digamma expansion on p. 18 applies to the single weight
$w_A$ at frequency $\log n$. Let $W=\widehat w_A$.
The constant term vanishes because $W(\log n)=0$. The cosine term
contributes only $W(\log n-u)$ for $u>0$. Its support is separated
from zero. The interchange before this restriction follows from
$|1-\cos(tu)|\le t^2u^2/2$ near zero and Schwartz decay.
Expanding the kernel on the support and using Fourier inversion gives

$$
\int_\mathbb R w_A(t)\Omega(t)n^{it}\,dt
=-2\pi\sum_{k\ge0} n^{-a_k} w_A(-ia_k).
$$

The $k=0$ term vanishes. Insert the result into (I) before truncation.
For $k\ge1$ the remaining factors are positive because

$$
w_A(-ia_k)=\frac{a_k^2-1/4}{4\pi A^3}
\int_{-1}^1 u^2\theta(u)\cosh(a_k u/A)\,du .
$$

The first term gives $e_n(A)=3 M_2 A^{-3}n^{-2}+O_\theta(X^{-7})$
uniformly. The Taylor remainder in the $k=1$ integral is $O(A^{-2})$,
and the remaining series is bounded by a constant times
$A^{-3}\sum_{k\ge2} k^2(e^{2/A}/n^2)^k=O(X^{-7})$.

For $J_X$ as on p. 17, write $E_X(A)=\sum_{n\in J_X}(O_n(A)-B_n(A))$.
Both endpoints are free of proper powers, so the exact remainder is

$$
E_X(A)-P_X=\sum_{n\in J_X}
\{\Lambda(n)e_{n+2}(A)+\Lambda(n+2)e_n(A)+e_n(A)e_{n+2}(A)\}.
$$

For each mixed term, partial summation of the RH prime number estimate
gives $1/(2X)+O(X^{-3/2}\log^2 X)$ for the sum of the prime logs
weighted by the opposite endpoint's inverse square. Translating by two
costs $O(X^{-2}\log X)$ including endpoints. Excluding $O(\sqrt X\log X)$
power rows costs $O(X^{-3/2}\log^2 X)$. Thus

$$
E_X(4X)=P_X+\frac{3M_2}{64X^4}
+O_\theta(X^{-9/2}\log^2 X).
$$

In particular, an eventually positive difference is consistent with
the empty-block case. Its limsup can still be zero.

## A two-width lower bound using only distinct indices

At $A=4X$, write $a=\Lambda(n)$, $b=\Lambda(n+2)$ and
$F_n=8O_n(2A)-O_n(A)$. Here both $O_n$ are the raw sums over
distinct occurrences from p. 18, with no diagonal subtraction.
The cosh integral shows $0<8w_{2A}(-ia_k)\le w_A(-ia_k)$.
Consequently $8e_n(2A)\le e_n(A)$ and $64B_n(2A)\le B_n(A)$.
Set $u=e_n(A)$, $v=e_{n+2}(A)$, and use primes for their values at
$2A$. Expanding both products gives the exact deficit

$$
7ab-F_n=a(v-8v')+b(u-8u')+uv-8u'v'+B_n(A)-8B_n(2A).
$$

Every contribution is nonnegative, with total at least
$7(uv+B_n(A))/8$. The upper bound is $av+bu+uv+B_n(A)$, which is
bounded uniformly in $X,n$ by (L) and the single-weight estimate.
Thus for some $0<c<C$ depending only on the fixed test,

$$
c\le 7ab-F_n\le C .
$$

Cutting both lists at $X^{1+\delta}$ changes each side by
$O_{\theta,\delta,K}(X^{-K})$ for every fixed $K$. Indeed the tail
bound on p. 16 applies at both widths. For the index diagonal use
$O_M(X A^{-1}\log(2H)(H/A)^{1-2M})$ as on p. 30.
The same two-sided inequality therefore holds with adjusted constants
for all sufficiently large $X$. On $J_X$ a nonpair has $F_n\le-c$
and a pair has $F_n\ge 7\log^2 X-C>0$. It follows that

$$
0\le P_X-\frac17\sum_{n\in J_X}\max(F_n,0)
\le \frac C7\Delta(X).
$$

This bound provides a signed test with no explicit gamma-factor subtraction.
It does not prove that the sum of positive parts is nonzero cofinally.
`dilation_deficit`, `dilation_bounds` and `dilation_block` verify the
algebra in Lean, with the contraction or row hypotheses displayed. The analytic identification above is on paper.

## Two widths after the diagonal correction

[ShiftTwoWidths.lean](Analysis/ShiftTwoWidths.lean) is in
`RiemannResearch.Analysis.ShiftTwoBias`. Source is the user-provided two-width
proposal, in the conventions of (I)–(L) above.

### Finite identities and conditional research reduction

* `twoWidth` takes the two corrected surpluses in order of increasing width.
  `center_factor` and `center_sum` express the finite all-index kernel in real
  cosine and sine products. The sine product vanishes for the symmetric list
  with even weights. Indices are occurrences and repeated heights are allowed.
* `cosh_contraction`, `sixth_coefficient`, `corrected_deficit`, `corrected_margin`
  `corrected_remainder`, and `corrected_block` give the hyperbolic inequality, rational
  normalization and row algebra with its exact remainder. `cutoff_stability`
  bounds the effect of errors at both widths.
* `scaled_deficit_limit` assembles the mixed-sum, scaled remainder and
  truncation limits. `sixth_sign`, `eventual_sixth_sign` and `sixth_cofinal`
  turn a strictly positive limit of $X^6(P_X-R_X)$ into a strict signed test and
  the equivalence of cofinal positivity with unbounded twin starts.

### Paper proof of the analytic inputs

Set $A=4X$, $R_X=(8 E_X(2A)-E_X(A))/7$. In the notation above, each corrected
row uses the product of endpoint readings. Its signed kernel is

$$
 4\pi^2 r_n\sum_{i,j}
 \frac{8 K_{2A}(c_{ij},D_{ij})-K_A(c_{ij},D_{ij})}{7}
 \cos(D_{ij}\log r_n-c_{ij}d_n),
 \qquad K_A(c,D)=w_A(c+D/2)w_A(c-D/2).
$$

Use $r_n=\sqrt{n(n+2)}$, $d_n=\log(1+2/n)$, $c=(\gamma_i+\gamma_j)/2$
and $D=\gamma_i-\gamma_j$. The index diagonal equals $-B_n$, so the sum includes
it exactly once. For $m\in W_X$ write $\Delta_m=e_m(A)-8e_m(2A)$. The gamma
series above replaces $\cosh t$ by $\cosh t-\cosh(t/2)$ with $t=a_ku/A$.
Its expansion is $3t^2/8$ plus a nonnegative remainder bounded by
$t^4 e^{|t|}/24$. The $k=1$ factor is $3(3/8)(5/2)^2=225/32$.
For $k\ge2$ bound the difference by $t^2 e^{|t|}/2$. Their sum is
$O_\theta(A^{-5}\sum_{k\ge2} k^4(e^{2/A}/m^2)^k)=O_\theta(X^{-9})$.
The $k=1$ remainder is $O_\theta(A^{-7}m^{-2})$. Hence

$$
 0\le\rho_m:=\Delta_m-\frac{225 M_4}{32 A^5m^2}\ll_\theta X^{-9}.
$$

Let $a=\Lambda(n)$, $b=\Lambda(n+2)$ and $u,v,u',v'$ be the endpoint
errors as above. Then the full row $R_n$ satisfies

$$
 ab-R_n=\frac{a\Delta_{n+2}+b\Delta_n+uv-8u'v'}7
 \ge uv/8\gg_\theta X^{-10}.
$$

It is also $O_\theta(X^{-7}\log X)$. With
$S_X=\sum_{J_X}(a/(n+2)^2+b/n^2)$ this gives

$$
 P_X-R_X=\frac{225M_4}{224 A^5}S_X+
 \frac17\sum_{J_X}(a\rho_{n+2}+b\rho_n+uv-8u'v').
$$

The last sum is nonnegative and $O_\theta(X^{-8})$ by the prime number
estimate. The same RH partial summation as for the single width gives
$S_X=1/X+O(X^{-3/2}\log^2 X)$. Thus

$$
 R_X=P_X-\frac{225 M_4}{229376 X^6}+O_\theta(X^{-13/2}\log^2X).
$$

For $H=X^{1+\delta}$, fixed $\delta>0$, the unit-interval zero count and
Schwartz decay give an endpoint tail
$\tau\ll_{\theta,M}\sqrt X\log(2H)(H/B)^{1-M}$ at either width $B=A,2A$.
The product error is $O_\theta(\tau\log X+\tau^2)$. Retaining the full
$B_n$ while truncating only the distinct-index list adds the signed omitted
diagonal, bounded by $O_{\theta,M}((X/B)\log(2H)(H/B)^{1-2M})$.
Choosing $\delta(M-1)>K+3/2$ gives $O_{\theta,\delta,K}(X^{-K})$ after
summing. Taking $\delta(M-1)>11$ gives $o(X^{-10})$ per row. Each large
eligible row, and each large block, is strictly positive exactly when
occupied and strictly negative otherwise.

References for the explicit formula, gamma kernel, zero count and RH estimate
are Carneiro–Chandee–Milinovich, [Lemma 5](https://arxiv.org/abs/1309.1526),
[DLMF 5.9.16](https://dlmf.nist.gov/5.9.E16), Kedlaya,
[Analytic Number Theory, Lemma 9.4](https://kskedlaya.org/ant/chap-von-mangoldt.html)
and Montgomery–Vaughan, *Multiplicative Number Theory I*, Theorem 13.1.

**Open in Lean.** Specialize the gamma series, remainder, mixed-sum and cutoff
bounds to the actual weights and zeros. The finite algebra and implications
do not supply those analytic hypotheses.

**Open arithmetic step.** With $a_n,b_n$ the two prime log vectors on all
of $I_X$, let $\Pi$ average on classes modulo the largest primorial
$q\le X^{1/4}$. Then $P_X=M_X+C_X$ exactly with
$M_X=\langle\Pi a,\Pi b\rangle$,
$C_X=\langle a-\Pi a,b-\Pi b\rangle$. Dirichlet GRH gives
$M_X\sim 2X\prod_{2<p\mid q}(1-(p-1)^{-2})$ by the uniform progression
estimate and CRT. It remains to prove $C_X>-M_X+(P_X-R_X)$ cofinally.
The leading term of $M_X$ alone cannot establish that strict comparison.
