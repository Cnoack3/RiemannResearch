# The alternating sum at gap two, grouped by reduced denominator

The input is the real alternating mode from [paper 2287](PARETO_WHEEL_ALTERNATING_MODE.md).
The signed estimate below is partial. It evaluates a profile with an unknown
common coefficient. Neither the profile error bound nor the arithmetic
hypotheses are asserted to be formalized.

## Statement on paper

Assume RH and GRH for Dirichlet L-functions. Put L = log X,
H = 2 floor(L/32), W = product of the primes up to H, U = X/H,
V = (1 + L⁻⁴)U. Average uniformly over multiples Q of W in [U,V].
Let I be the integers in (X,2X], P_j(n) the prime bit of n+j for
j = 0,2, and e(t) = exp(2πit). Write

    A_j(t) = Σ_{n in I} P_j(n) e(nt),
    I₀ = ∫_X^{2X} dt/(log t log(t+2)),
    S = 2 ∏_{p>2} (1−1/(p−1)²),   R = X/L²,
    Δ = N_X − S I₀,   N_X = Σ_{n in I}P₀(n)P₂(n).

For even M let B(M) be the alternating signed product of paper 2287
summed over the classes modulo M. Orthogonality gives

    B(M) = (1/M) Σ_{0≤l<2M, l odd} A₀(l/(2M)) conjugate(A₂(l/(2M))).

Indeed the odd-frequency kernel vanishes unless M divides the difference
of the indices, then equals (−1) raised to their difference divided by M.
For odd d let b_d be the average contribution to B(Q) of the terms
with gcd(l,2Q)=d, including the factor 1/Q. These sums are real by
conjugation. Set ρ_d = E_Q [1_{d|Q} φ(2Q/d)/Q], interpreting the term as
zero unless d divides Q. Set both sequences to zero for even d. Then

    Σ_d ρ_d = 1,     Σ_d b_d = E_Q B(Q),
    Σ_d |b_d − ρ_d Δ| ≪ R/(H log H).                            (1)

The sum is over positive d and is finite for each X. In particular
ρ₁ ≍ 1/log H, so

    E_Q B(Q) = b₁/ρ₁ + O(R/H).

This is an equivalence at the required scale. It is not enough to
prove b₁ = O(R/log H). That estimate is already a consequence of
(1) and the upper-bound sieve. The open target is b₁ = o(R/log H).

## Divisibility transform

For odd s define

    F_s = E_Q [1_{s|Q} B(Q/s)/s],    G_s = E_Q [1_{s|Q}/s].

Extend by zero at even s. Writing l=sj shows that F_s sums b_d over
multiples d of s, and likewise G_s sums ρ_d. Thus Möbius inversion
and the triangle inequality give

    Σ_d |b_d − ρ_d Δ| ≤ Σ_s τ(s)|F_s − G_s Δ|,                   (2)

where τ counts divisors. This cost is retained throughout.

## Large s

Uniformly for every even M ≤ V, |B(M)| ≪ X L². To see this,
group odd numerators by reduced denominator r. Then 4 divides r,
so the principal additive sum over units is μ(r)=0. For large X all
the primes counted exceed 2V. Expand the row on unit classes in
Dirichlet characters modulo r (the translation by j only contributes
a phase). Under GRH each nonprincipal prime sum on the shifted interval
is O(√X L) by partial summation. Character orthogonality gives

    Σ_{a mod r}* |A_j(a/r)|²
      ≤ (max nonprincipal prime sum squared) · Σχ |τ_r(χ)|² / φ(r)
      ≪ φ(r) X L²,

where the Gauss sums satisfy Σχ |τ_r(χ)|² = φ(r)² by Parseval, including
imprimitive characters. The reduced numerator counts sum to M. Apply
Cauchy to the two rows and divide by M.

Take D=exp(10(log L)²) and δ=1/log L. For each Q,

    Σ_{s|Q,s>D} τ(s)/s ≤ D^(−δ) ∏_{p|Q}(1−p^(−1+δ))^(−2)
                        ≪ L^(−10)(log L)^O(1).

For p≤L² use p^δ≤exp(2) and the prime harmonic sum, treating bounded
primes separately. Above L² use that Q has O(L) prime factors.
This handles s>D in (2), even with the elementary |Δ|≪X.

## Small s and the alternating lattice

For odd s≤D, condition on s|Q. Then t = Q/s is uniform on multiples
of b = W/gcd(W,s) in [U/s,V/s]. The number of such t is
X^(1−1/16+o(1)) by the prime number theorem. In particular b is even.
Put Z=Hs. For |k|<Z let

    I_k(t) = ∫_{x in (X,2X], x−kt in (X,2X]}
               dx/(log x log(x−kt+2)).

The k=0 term of B(t) is N_X exactly. For k≠0, average the count
of P₀(n)P₂(n−kt) over t, with both arguments in I. It equals

    S_{|k|b} · average_continuous I_k(t) + O(X^(5/8+o(1))),

where S_m = 2 ∏_{p|m,p odd}(1−1/(p−1)²), and the continuous average is
over [U/s,V/s]. To justify the replacement, for fixed n prime the second
prime runs over a single residue n+2 modulo m=|k|b, in the interval
obtained from the t range, clipped to I+2. A nonunit residue is impossible.
The GRH prime progression error O(√X L) summed over the first primes
and divided by the number of t costs at most X^(5/8+o(1)), since
W ≤ X^(1/8) eventually and k,s = X^o(1). After the change of variables
the main density is |k|/φ(m) times the integral in t. At fixed t,
sum over n in the good classes modulo m by the same progression estimate,
using partial summation against 1/log(n−kt+2) on the clipped interval.
The second error costs O(m√X), and the coefficient of I_k is
m times the good-class count divided by φ(m)², namely S_m.
The O(1) error in the number of t is negligible. The power savings
survive summation over all indicated s and k.

Extend I_k(t) by zero beyond the support, and insert k=0 into the
density sum using coefficient S. For squarefree e coprime to b let
λ_e=μ(e)/φ(e)². Then

    S_{|k|b} = S_b Σ_{e|k,(e,b)=1} λ_e

for nonzero k, with the full convergent series at zero giving S.
All allowed e are odd. Consequently the remaining expression after
subtracting Δ has summands S_b λ_e times

    J_e(t) = Σ_{j in ℤ} (−1)^j I_{ej}(t).

This is the integral, for 0<y≤et, of the product of two alternating
sums on the lattice X+y+i et in (X,2X], with coefficients
1/log(x) and 1/log(x+2). Both are O(1/L) by monotonicity, and when
the lattice has even cardinality both are O(1/L²) by pairing consecutive
terms and bounding the total variation. Thus

    |J_e(t)| ≪ R min(1,e/Z).

For e|s, m=Z/e is even and X≤m et≤(1+L⁻⁴)X. There are at most m
lattice points for each offset and the integral of the count deficit
from m is m et−X. Offsets with odd cardinality therefore have measure
at most X L⁻⁴. This strengthens the last estimate to

    |J_e(t)| ≪ R (e/(Z L²) + L⁻⁴)    for e|s.

If e does not divide s, some prime dividing e exceeds H. Indeed e is
squarefree and every allowed prime ≤H divides s. For T≥H,

    Σ_{e≤T, (e,b)=1, e squarefree, e∤s} e/φ(e)²
        ≪ (s/φ(s)) log(2T/H)/log H.

To verify this, the product over allowed primes up to H of
1+p/(p−1)² is O(s/φ(s)), since each factor differs from (1−1/p)⁻¹
by a relative O(1/p²). Multiply by the product over H<p≤T minus one.
Mertens' product with relative error O(1/log H) bounds the latter
by O(log(2T/H)/log H), including T close to H. Use T=Z for e≤Z
and dyadic T=2^j Z with the extra reciprocal factor O(2^(−j)/Z)
for e>Z. For e|s the same small-prime product estimate holds using
all primes dividing s. The resulting conditional error is

    |E[B(Q/s) | s divides Q] − Δ|
       ≪ R ((s/φ(s)) log(2s)/(Hs log H) + L⁻⁴) + X^(5/8+o(1)).

Multiply by τ(s) Pr(s|Q)/s and sum to D. The series
Σ τ(s)(s/φ(s)) log(2s)/s² converges, and Σ_{s≤D} τ(s)/s ≪ log²(2D).
This proves (1).

## Consequences and the missing estimate

For odd d|Q, W/gcd(W,d) divides 2Q/d. Thus

    φ(2Q/d)/Q ≤ 2 φ(W)/(W φ(d)) ≪ 1/(φ(d) log H).

For d=1 we also have the matching lower bound. Indeed primes above H
dividing Q contribute a bounded loss to the Euler product since
Σ_{p>H,p|Q} 1/p ≤ log Q/(H log H). Hence ρ₁ ≍ 1/log H. Dividing
the d=1 bound in (1) by this weight yields the stated criterion.

By the upper-bound sieve N_X ≪ R, so |Δ| ≪ R. It follows from (1) that

    Σ_{d≤Z} |b_d| ≪ R [ log(2Z)/log H + 1/(H log H) ].

Here Σ_{d≤Z} 1/φ(d) ≪ log(2Z) by expanding d/φ(d) into its divisor sum.
For the other tail take a uniform odd numerator l modulo 2Q. The
conditional law of gcd(l,2Q) has masses φ(2Q/d)/Q. Let η = 1/log H.
Its η-moment is bounded uniformly in Q. By CRT its factors at odd
p|Q are

    1 + Σ_{k=1}^{v_p(Q)} (p^{kη}−p^{(k−1)η})/p^k.

For p≤H the excess is O(η log p / p), with bounded sum by Mertens.
For p>H the sum of excesses is O(Σ_{p>H,p|Q} p^{η−1}) = O(1/log H).
Consequently Σ_{d>H^A} ρ_d ≪ exp(−A), and the same tail for |b_d| is
O(R exp(−A) + R/(H log H)). Thus the whole signed contribution outside

    exp(√(log H)) < d ≤ H^(log log H)

is o(R) even after taking absolute values of the individual averages.
No estimate of absolute values *before* averaging Q is asserted.

The issue is coherent addition. Inequality (1) implies

    | Σ_d |b_d| − |Δ| | ≪ R/(H log H).

No improvement from summing exact layers without first controlling the
common bias can be inferred from these estimates. For example, taking
abstract values b_d = ρ_d R satisfies the profile with zero error, and
every individual term is o(R), while the sum is R. This is an algebraic
obstruction to that inference, not an example of a prime sequence.

## Two terms hidden by the alternating error in paper 2287

Keep the original sharp window [U,V] and the exact finite product S_W.
Write f_j(x) = 1/log(x+j), D_j = f_j(X)−f_j(2X). Then

    E_Q B(Q) = N_X − S_W I₀
               + S_W [ X D₀ D₂/(4H) + X/(2L⁶) ] + O(X/L⁷).       (3)

The first correction is positive and asymptotic, before multiplication
by S_W, to 4(log 2)² X/L⁵. The second comes from the shortened last
cell. In particular, simply changing O(X/L⁵) to o(X/L⁵) with the same
center would be false.

For s=1, all contributing nonzero k have |k|<H, so S_{|k|W}=S_W exactly.
The small-s calculation, before inserting S at zero, thus gives
N_X − S_W I₀ plus S_W times the uniform continuous average of J₁(t),
with error X^(5/8+o(1)). Write t=U(1+δ), 0≤δ≤L⁻⁴, and define full rows

    A_j(y,t) = Σ_{0≤i<H} (−1)^i f_j(X+y+it),   0<y≤t.

Each is O(L⁻²) by pairing. Since Hδ<1, exactly the offsets
t−Xδ < y ≤ t lose the last site. On this set the two rows each gain
f_j(X+y+(H−1)t)=1/L+O(L⁻²). The product increases by
1/L²+O(L⁻³). This adds Xδ/L²+O(X/L⁷) to the integral. Rescale y=ut
in the full rows for 0<u≤1. Replacing t by U moves every sample by
at most Xδ, changing each full sum by O(Hδ/L²) from the derivative
bound. The integral of the full product changes by O(Xδ/L⁴).

At t=U, the y-mean of A_j equals D_j/2+O(1/(H²L²)).
Indeed each pair, about c=X+(2i+1)U, has mean
U⁻¹∫₀^U(f_j(c−v)−f_j(c+v))dv, differing from
(f_j(c−U)−f_j(c+U))/2 by O(U³/(X³L²)) by Taylor's theorem.
These endpoint drops telescope. Each row oscillates by O(1/(HL²))
since a paired derivative is O(U/(X²L²)). Its product mean therefore
differs from D₀ D₂/4 by O(1/(H²L⁴)), by subtracting the two means.
Multiply by U, then average δ, whose mean is L⁻⁴/2. This proves (3).

## Power saving after an explicit deterministic correction

We can remove more of the off-diagonal error without changing the
original sharp average. Write M for the number of sampled Q, take
D₀=√(X/W), and use the same finite Möbius transform as in (2).
For odd s≤D₀, b=W/gcd(W,s), define

    K_s = (1/(s b M)) Σ_{0<|k|<Hs} (−1)^k S_{|k|b} ∫_{U/s}^{V/s} I_k(t) dt.

Take K_s=0 at even or larger indices. Put κ_d = Σ_l μ(l) K_{dl}.
Then

    Σ_d |b_d − ρ_d N_X − κ_d| ≤ X^(17/32+o(1)).                 (4)

In particular κ_d+ρ_d S I₀ is a correction for (1) involving
integrals and local factors only. Formula (4) estimates the off-diagonal
part with a power saving. The diagonal coefficient has not shrunk.

Here is a proof with all powers of log X absorbed in X^o(1).
It suffices by (2) to estimate Σ_s τ(s)|F_s−G_s N_X−K_s|.
The estimate on B from the large-s argument gives a tail
X^(1+o(1))/D₀ since Σ_{s|Q}τ(s) ≤ τ(Q)² = X^o(1).

For s≤D₀ write g=gcd(W,s), J=[U/s,V/s], ε=s/(4D₀).
In the t-average first replace 1_J by a smooth cutoff on J,
identically one outside the two inner edge strips of width ε|J|,
between zero and one, with derivative bounds O((ε|J|)^(−j))
through order two. For the actual sum over t∈bℤ this discards at most
O(ε|J|/b+1) terms. Make this change on B(t)−N_X as a whole.
Its absolute value is X^(1+o(1)). For the integral in K_s the same
bound holds for the full signed integrand: insert S I₀, expand in e
as above, and use the alternating lattice estimate and Σ_e |λ_e|≪1.
The combined cost over s is at most

    X^(1+o(1)) Σ_{s≤D₀} τ(s)/s (ε g/s + 1/M)
      ≤ X^(1+o(1)) (1/D₀ + 1/M).

Indeed Σ_{s≤D₀} τ(s) gcd(W,s)/s ≤ X^o(1) by summing over divisors of
W, using τ(s)≤X^o(1). Also M=X^(1+o(1))/W.

For a nonzero shift k set m=|k|b≤H D₀ W<X, h=|k||J|. The smooth weight
on pairs (x,y) is the cutoff evaluated at (x−y)/k. It has edge
variations O(1) and mixed derivative of L¹ norm O(X/(εh)) on I²,
since the derivatives live on two strips of width εh in the
difference variable. For the row j in residue a modulo m let E_{j,a}
be the prime counting measure at positions x with x+j prime and
x≡a, minus 1_{(a+j,m)=1} f_j(x) dx/φ(m), restricted to I.
The vector of prefix masses has ℓ² norm at most X^(1/2+o(1)):
apply Parseval to the character expansion on the units after translating
by j, using GRH and RH for the principal error.

Pair the two rows on the same residue. The two main measures contribute
exactly the smoothed integral with factor S_m/b before division by sM,
since the change of variables supplies |k|. For two error measures
the sum over residues of their rectangular prefix products is
O(X^(1+o(1))) by Cauchy. Integrating by parts once in each coordinate,
including the sides and corner, thus costs at most

    X^(1+o(1)) (1 + X/(εh)).

For a linear term one needs the sum of E_{j,a} over good residues.
Its prefix mass is X^(1/2+o(1)). Indeed inclusion-exclusion of
gcd(p±2,m)=1 for the prime p leaves one class modulo each divisor
of m, empty on nonunit classes and controlled by GRH on unit classes.
The main terms agree because uniform measure on units modulo m pushes
forward to uniform measure on units modulo each divisor. The inner
convolution with f_{2−j} 1_I has supremum plus variation O(h/L) by
translation and the kernel L¹ bound h. Thus one integration by parts
costs X^(1/2+o(1)) h/m, using 1/φ(m)≤X^o(1)/m.

Sum the two-error bound over 0<|k|<Hs and divide by M. The result is
at most X^o(1) W s/ε, using Σ_{k≤Hs}1/k≤X^o(1). For linear errors it
is at most X^(1/2+o(1)) g since h/m=|J|/b. Now multiply by τ(s)/s
and sum. The total, including smoothing and truncation, is

    X^o(1) (W D₀ + √X + X/D₀ + X/M) ≤ X^(17/32+o(1)),

as W=X^(1/16+o(1)). This proves (4).

## Lean scope

[ParetoAlternatingLayers.lean](Analysis/ParetoAlternatingLayers.lean)
contains the following declarations in
`RiemannResearch.Analysis.ParetoAlternatingLayers`.

* Established finite identities: `row_split`, `alternating_split` and
  `alternating_twins` keep the true prime diagonal and signed off-diagonal.
  `layers_total` sums the finite Möbius transform to its first input.
  `layers_linear` commutes bias subtraction with this transform.
* Established estimates: `layers_l1` and `profile` give the divisor-weighted
  inequality (2) for finite real sequences. `contrast` bounds tests
  orthogonal to the profile. `one_layer` controls relative recovery.
* Conditional research reduction: `single_layer_iff` requires a positive
  selected mass and an analytic error bound at the relative scale.
  Its arithmetic specialization uses N = floor V, d = 1, x = Δ,
  w = 1/R and F, G as above. Modify finitely many initial indices to
  meet the positivity conditions. Identification of the individual gcd groups,
  the GRH estimates and the sieve inputs above remain analytic arguments
  outside Lean. The sharper primitive cancellation estimate is open.

[ParetoOddHarmonics.lean](Analysis/ParetoOddHarmonics.lean) proves
the following further steps in the same namespace.

* `half_root`, `even_orthogonality` and `odd_kernel` give the
  signed kernel for any primitive 2Q-th root in ℂ. The sum of the odd
  harmonics is Q times the physical alternating product by `odd_fourier`.
  The second factor uses inverse powers. Applying this to the actual
  Pareto inverse in `pareto_odd_twins` isolates the exact dyadic twin
  count and the signed off-diagonal when I=(X,2X] and N=2X+2.
* `alt_even` and `alt_odd` bound monotone rows. `alt_curvature`
  computes the exact second-difference correction and `clipped_product`
  gives a lower bound for deleting the last site of a full even row.
* `mean_identity` and `gap_two_iff` give the exact finite average and
  the limiting equivalence for actual prime bits. The limit of the
  weighted off-diagonal is a hypothesis in Lean, proved on paper above
  for these moduli. The implication needs cancellation of the signed
  average to conclude the twin asymptotic.

[ParetoLogRowIntegral.lean](Analysis/ParetoLogRowIntegral.lean) proves
an unconditional quantitative estimate on the actual logarithmic
model. For X>1, t≥0, H=2n, X≤Ht and X+t+2+Ht≤4X,
`log_drop`, `log_row` and `full_integral` give

    t/(64 log⁴(4X)) ≤ ∫₀ᵗ A₀(y,t) A₂(y,t) dy ≤ t (log 4)²/log⁴ X.

For the proof, each adjacent pair drops by at least
t/(4X log²(4X)) from log(a/b)≤a/b−1 at b=a+t.
The full even row also telescopes from above by monotonicity.
These inequalities show the sharp order of the frozen model term
by taking t=X/H. This lower bound concerns the continuous model,
without a lower bound on any prime count.

The full analytic estimates (1), (3) and (4) are outside Lean.

## Analytic inputs

* [Goldmakher, proof of Proposition 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65D8AFB7DE3386CEC8EF0ED4288C369B/S0008414X00005897a.pdf/character-sums-to-smooth-moduli-are-small.pdf)
  for the GRH bound on the prime sum weighted by a nonprincipal character.
  The principal estimate uses the RH prime number theorem.
* [Tao, Mertens' theorems](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)
  for the prime harmonic and product bounds.
* [Kontorovich, Lecture 24](https://sites.math.rutgers.edu/~alexk/2022S572/Lecture24.pdf)
  for the classical upper bound for the number of twin primes.
