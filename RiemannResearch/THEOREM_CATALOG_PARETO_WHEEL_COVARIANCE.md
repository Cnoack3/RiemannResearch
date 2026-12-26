# Pareto inversion and signed covariance at shift two

[Lean module](Analysis/ParetoWheelCovariance.lean) in
`RiemannResearch.Analysis.ParetoWheelCovariance`, for Mixed Research
TP-02 paper-221, progress note 2261, and the TP-05 dyadic limit.

## Established finite identities and bounds

* `centered_inverse` uses the Pareto jump with the proper-power mask.
  Each coefficient of the cross transform recovers the product of the
  two centered prime bits. `zero_eval` and `count_split` express the total
  signed product and restore the first-order terms exactly.
* `cell_split` and `split` separate the signed product of class totals
  divided by the class size from the within-class differences. Empty cells
  contribute zero. `fine_invariant` removes arbitrary class-constant shifts
  from the second term.
* `coarse_budget`, `coarse_le`, `count_budget`, `model_budget` and
  `total_model_budget` bound the signed projection using one-row squared
  errors or energies. The last bound uses a free nonnegative parameter.

## Conditional research reduction

`limit_iff` is an equivalence for an arbitrary sequence of finite sets,
positive moduli, admissible Pareto cutoffs and nonnegative weights.
The scaled marginal limit and vanishing scaled sum of projected row
energies are hypotheses. The final within-class limit remains open.
For the specific arithmetic application below, the two input estimates
are given on paper, not formalized. In particular there is no Lean theorem
here deriving the twin-prime asymptotic from RH or GRH.

## Analytic application on paper

Let X be integral, L = log X, and I = (X,2X] on the integers. Write
P_j(n) = 1 if n+j is prime, and zero otherwise, j = 0,2. Use RH and GRH
for Dirichlet L-functions. Set S = 2 times the twin-prime constant.
Take any B = B(X) tending to infinity with B ≤ L. Define

    Y = X/(LB),   W = largest primorial ≤ B^(1/4),   K = floor(sqrt B).
    D = {Q integer in [Y,2Y] with W dividing Q}.

For Q in D let H = ceil(X/Q) and let a range over residues mod Q.
Use only the good classes with (a(a+2),Q)=1. Every twin is retained,
since 2Y < X eventually. Each cell J_a in I has m_a = X/Q + O(1)
entries. In particular m_a is between H−1 and H. Let

    Z_j(a,r) = sum over n in J_a of P_j(n) e(r n/(QH)),
    e(t) = exp(2πit).

The following estimates hold as X tends to infinity. The average over
D of the absolute discrepancy of the zero mode from S X/L² is o(X/L²).
Even the average of the sum of the absolute contributions at
0 < |r| ≤ K is o(X/L²). Each mode contribution is
H^(-1) sum over good a of Z_0(a,r) conjugate(Z_2(a,r)).
No averaging in the shift or in X is used. There is also an exact
decomposition into *all* H modes, since n,m in one cell and QH dividing
n−m imply n=m. The high modes must still cancel.

### One-row estimate

First replace QH by X inside the phases, writing Z'_j for the resulting
sums and M_j(r) for the corresponding sum over I. For each j and r
with |r| ≤ K,

    sum_{Y≤Q≤2Y} sum_{a: (a+j,Q)=1}
        |Z'_j(a,r) − M_j(r)/φ(Q)|²  ≪  Y X/L.                  (1)

Here and below the implicit constants can be taken independent of B.
To see this, use character orthogonality on units, translating a by j.
The prime variables p=n+j all exceed 2Y, so a nonprincipal character
induced by a primitive character of conductor d gives exactly the same
sum as that primitive character. Its weight summed over Q is at most

    sum_{Y≤kd≤2Y} 1/φ(kd) ≪ 1/φ(d).

Indeed φ(kd) ≥ φ(k)φ(d), and sum_{U≤k≤2U} 1/φ(k) ≪ 1 for U≥1/2,
by expanding k/φ(k) = sum_{b|k} μ²(b)/φ(b) and using convergence of
sum_b μ²(b)/(bφ(b)). For 1<d≤L^4, the GRH bound for the nonprincipal
log-weighted prime sum is O(sqrt(X) L²) at the relevant endpoints
and throughout the interval. Partial summation with
e(r(p−j)/X)/log p gives O((1+|r|) sqrt(X) L). Squaring, summing with
weight 1/φ(d), and using K²≤L costs O(X L^7), which is o(Y X/L).
For D₀<d≤2D₀ above this range, the multiplicative large sieve on the
prime indicator times the phase costs

    ≪ (X/D₀ + D₀) X/L

including the 1/φ(d) weight. The dyadic sum is O(Y X/L) since
Y≥X/L². This proves (1).

The GRH estimate used here is the bound for θ(x,χ) in the proof of
[Proposition 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65D8AFB7DE3386CEC8EF0ED4288C369B/S0008414X00005897a.pdf/character-sums-to-smooth-moduli-are-small.pdf).
For the multiplicative large sieve see
[Ford, Theorem 6.8](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf).

### Projection and low modes

Divide (1) by |D| ≍ Y/W, use nonnegativity to restrict to D and good
classes, then weight by 1/H ≪ 1/(LB). Summing over |r|≤K gives an
average squared error O((1+K)W/B · X/L²) = o(X/L²).
Replacing X by QH in the phases adds an error of size O(|r|/H) per
prime, since 0≤QH−X<Q. By Cauchy in each cell, the added squared
error after weighting and summation is O(K³ X/(H² L)) = o(X/L²)
uniformly, since H ≍ LB.

Let g_Q be the number of good classes. By CRT,

    S_Q = Q g_Q / φ(Q)² = 2 product_{p|Q,p>2} (1−1/(p−1)²) → S

uniformly because W divides Q and W grows. At r=0, M_j(0) ∼ X/L
by the prime number theorem. At nonzero integer |r|≤K, M_j(r) ≪ X/L²:
partial summation using RH gives the integral with density 1/log(t+j)
and error O((1+|r|) sqrt(X) L), and the constant density 1/L integrates
to zero. Therefore the squared model energy on good classes, normalized
by 1/H, is (S+o(1))X/L² at zero and O(K X/L^4) in total away from zero.
Cauchy over Q, a and r proves both stated estimates for the products.

For an explicit selection independent of joint pair counts, minimize
the sum of the two normalized one-row squared errors over D, breaking
ties by the smaller Q. Its cost is at most the mean. The same conclusions
hold for this selection. The set of Q whose cost exceeds the square
root of the normalized mean times X/L² has relative size o(1).


### Sparse modes anywhere in the spectrum

One can in fact replace −K,…,K by any set of distinct integers chosen
before Q, containing 0, with cardinality o(B/W) and |r| ≤ LB/5.
This allows high as well as low modes. For example one may take the
union of −K,…,K and a translated block of K frequencies centered at
floor(LB/6). The set must be fixed for the modulus average.

Here is the adjustment needed for variable phases. In (1), truncate the
prime sequence to any prefix of I. The proof is uniform in the endpoint:
the large sieve still uses length X, and the small-conductor cost is now
O(X L^10) since |r| ≤ L². Denote the prefix discrepancy by E_a(s) at
n≤sX, 1≤s≤2. The Q-dependent phase correction e(δ n/X) has
δ=r(X/(QH)−1), with |δ| ≤ |r|/H ≤ 2/5. Partial summation bounds the
square of the corrected discrepancy by a universal constant times

    |E_a(2)|² + integral from 1 to 2 of |E_a(s)|² ds.

Consequently (1) still holds with Z_j itself and its corresponding
Q-dependent total in place of M_j(r). Normalized summed error over
the chosen modes is O(cardinality · W/B · X/L²). For r≠0 the
corrected prime total is O(X/L²) uniformly. Indeed the integral of
e((r+δ)t/X) over I has size O(X |δ|/|r|) = O(X/H),
and the density replacement and RH errors remain O(X/L²).
As the number of modes is O(L), the nonzero model energies total
o(X/L²). Apply the same Cauchy argument. The selected Q can depend on
the packet. This does not give control of the sum over all packets.

### Relation to the Lean reduction and paper 2261

For the initial low-frequency packet and its selected Q take I in the Lean theorem to consist of the good
cells only, N=2X+2, w=L²/X and class-constant centers
c_j(a) = M_j(0)/(m_a φ(Q)). Finitely many initial X may be replaced
by empty sets and Q=1. The projected row energies are exactly the
zero-mode squared errors with weights 1/m_a instead of 1/H. These
weights differ by a relative O(1/H). The model product tends to S
after scaling, and the mixed linear errors tend to zero by Cauchy.
This gives the two inputs to `limit_iff` on paper.

For each X the remaining fine term is exactly

    sum_{good a} (1/(2m_a)) sum_{n,m in J_a}
          (P_0(n)−P_0(m))(P_2(n)−P_2(m)).

It is also the sum of the nonconstant cross-products in the ordinary
unitary discrete Fourier transforms on the individual cells of sizes
m_a. By the preceding estimates it differs from the original covariance
of paper 2261 by o(X/L²): both equal the actual dyadic twin count minus
S X/L² up to that error. This changes centers only at the level of the
total estimate. The original readings are not asserted to coincide
pointwise with the Pareto bits. Paper 2261 uses the uniform jump error,
proper-power removal and Siegel–Walfisz on its small primorial.

Equivalently one may keep the common padded length H and test only
K < r < H−K in the signed Fourier sum. The discrepancy between the
two versions is o(X/L²), including the change in zero-mode denominators.

**Open.** Prove this last signed sum is o(X/L²) without assuming the
target or a comparable fixed-shift estimate. Individual energy control
does not suffice. No independence of prime marks has been invoked.
