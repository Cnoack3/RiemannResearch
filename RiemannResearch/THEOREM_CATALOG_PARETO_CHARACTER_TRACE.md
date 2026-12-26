# Dense character cancellations and an even primitive test for gap two

This note continues [paper 2471](THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md).
We keep its real test g=g_M, positive-exponent Fourier convention, both signs
of the zero ordinates and all multiplicities. Assume RH, GRH and simplicity.
The calculations only require RH and Dirichlet GRH. The surviving signed covariance is open.

## Two cancellations in the original average

Let h=2Q, β_Q=φ(h)/Q and ρ=E_Q β_Q. Use D(a)=D_Q(a) as in paper 2471,
so the phase at gap two is e(a/Q), with e(t)=exp(2πit). Split D into
D₊ and D₋, by the parity χ(−1)=+1 or −1 of the character. The conclusions
for a fixed M are

    D₊(a) conjugate(D₋(a)) + D₋(a) conjugate(D₊(a)) = 0,              (6)
    T₊ − T₋ = o_M(1),     2T₊ = 2T₋ + o_M(1) = T_M + o_M(1),         (7)

where T₊,T₋ use |D₊|², |D₋|² in the original normalized average.
Here and below o_M(1) means convergence to zero as X grows with M fixed.
The two orientations in (6) are combined. No cancellation claim for a
single orientation is needed. The proof of (6) is exact for each unit a.
The proof of (7) uses averaging over the moduli.

Conjugation of a primitive L-function maps its zero ordinates to the
negatives of those for the conjugate character, preserving multiplicity.
Reality of g then gives Z_{χ⁻¹}=conjugate(Z_χ). For the Gauss sum
τ(χ⁻¹), conjugation gives χ(−1) τ(χ). Consequently D(−a)=conjugate(D(a)).
The even part is real and the odd part purely imaginary. This proves (6)
and shows why it is enough for (7) to bound the signed reflected product

    E_Q Q⁻¹ Σ_{a mod 2Q}* e(±a/Q) D(a)² = o_M(ρ)                    (8)

for both signs. Indeed 2|D₊|²−|D|²=(D(a)²+D(−a)²)/2, and the analogous
odd difference has the opposite sign. The square in (8) has no conjugation.

## Why the reflected product is small

Use w, P(a), c=1/32 and the two-sided smooth cutoff of paper 2471.
Equation (4) there replaces D by −P. The L² norm bounds in the same
note control the error of a square by Cauchy as well as that of an
absolute square. In the physical expression for P(a)², the congruence
is now n+m+σ=kt with σ=+2 or −2, t=Q/s for odd s|Q. The k=0 term
vanishes because n,m≥X^(1−c). This is where the new estimate gains
information over the absolute square.

More precisely, Möbius expansion gives the average of

    Σ_{s|Q, s odd} μ(s)/s Σ_k (−1)^k
       Σ_{n+m+σ=kQ/s} Λ(n)Λ(m)w(n)w(m).

For s>exp(20(log L)²) use exactly the large-divisor bound in 2471:
the absolute value of a complex square equals the squared norm.
For smaller s put b=W/gcd(W,s). For each nonzero contributing k, the
second progression now has residue −n−σ modulo |k|b. Reflection does
not change the number of residues for which both sites are units.
Partial summation in that progression, then in the first progression,
gives the same coefficient S_{|k|b} and the integral

    I_k^σ(t) = ∫ w(x)w(kt−σ−x) dx.

The variation and support bounds in 2471 are unchanged, including the
power savings after summation over k. Inserting the model k=0 term
also adds zero. Expand S_{|k|b} over odd e as in 2471. For a=et the
completed sum Σ_j (−1)^j I_{ej}^σ(t) is the integral on 0<y≤a of

    [Σ_i (−1)^i w(y+ia)] [Σ_l (−1)^l w(la−σ−y)].

This follows by writing x=y+ia and l=j−i. Reduce −σ−y modulo a to
(0,a], incurring only an overall sign in the second row. This map
preserves length. Cauchy bounds the absolute integral by the integral
of the square of the first row. The tail-variation argument of 2471
therefore gives arbitrary inverse powers of log H for e≤√H and O_g(1)
otherwise. The absolute Euler tail is O(H^(−1/4)). Summing the errors
with 1/s and dividing by ρ still gives o_M(1). This proves (8) and (7).


## A second cancellation on a positive-density subfamily

Here is a selection without an artificial contrast coefficient: each ordered
pair is either included or omitted. In the original Q-average take the
subfamily with exactly one factor of 3 and exactly one factor of 5. It
has limiting relative density 8/15. Use the local characters χ₃,ψ₃,χ₅,ψ₅ at
3 and 5. Write 1 for the principal character and η_p for the quadratic
one. Take the disjoint union of these two conditions:

* χ₃=ψ₃=1, and χ₅ is any nonprincipal character.
* χ₃=ψ₃=η₃, and χ₅=η₅.

Leave ψ₅ and the remaining local characters free. This selects one
quarter of the ordered pairs in the full character matrix. We count
the principal label in the indexing set, with its zero Gauss coefficient.
The combined signed contribution is o_M(1) after normalizing within
this subfamily. It includes same-parity pairs.

Here is the arithmetic check. Fourier inversion on each local unit group
turns the character selection into a kernel on the two arithmetic sites.
At an odd prime p write κ_p(d)=1 for p|d, and −1/(p−1) otherwise.
This is the mean over units of a primitive phase at d. Keeping local
labels α,β on the two sides inserts

    (p−1)⁻² Σ_{r,s mod p}* conjugate(α(r)) β(s) κ_p(rn−sm+2).

Indeed multiplying a by r on one side multiplies the character term by
α(r). CRT scaling of the additive phase by a unit has no effect on κ_p.
Summing over β sets s=1. The global zero relation (4) of 2471 applies
to the restricted character sums because dropping labels contracts
the coefficient ℓ² norm. Locally we work only on unit sites. The
nonunit terms are negligible by the estimates of 2471, also after
projection (the local operations are bounded finite averages).

On the true twin diagonal m=n+2 the p=3 principal-principal entry is
−1/8. Indeed both individual unit exponential averages are −1/2, and
the average of the phase at 2 is also −1/2. Keeping the principal
label on one side only, summing over the other, gives 1/4 on the
diagonal. The unrestricted diagonal is 1. Subtraction shows the
η₃,η₃ entry is 1−1/4−1/4−1/8=3/8. At p=5 any one nonprincipal row
with all columns has diagonal value 5/16: in the single average over r,
the kernel is 1 at r=1 and −1/4 elsewhere, independently of the
admissible site. Thus the selected kernel F(n,m) modulo 15 has

    F(n,n+2) = (−1/8)·3·(5/16) + (3/8)·(5/16) = 0

at every admissible n. It is extended by zero off the units.

For completeness, let Q=15q, (q,15)=1. In the normalized unit average
the remaining phase kernel is the primitive Ramanujan mean at
n−m+2 modulo 2q, times F. The factor β_Q is (φ(15)/15)β_q. Expand
the remaining mean times β_q by odd s|q, as in 2471. For large s, each
local kernel is a fixed linear combination of periodic weight factors
on n and m. Expand them in additive characters modulo 15. A translated
numerator j/(2t)+a/15, t=q/s, j odd, has reduced denominator divisible
by 4. For each reduced denominator coming from j/(2t), the shifted
frequencies are distinct primitive samples at a denominator enlarged
by a factor dividing 15, by coprimality. The same GRH mean-square
bound therefore holds with only a constant loss, followed by Cauchy
and the Rankin tail bound.

For s small fix t=q/s. It runs over multiples of
b=(W/15)/gcd(W/15,s) on the scaled interval with (t,15)=1. Split t
by residues mod 15. For each k≠0 the two-progression calculation now
uses modulus 15|k|b. Its extra local factor at p=3 or 5 for each
product term in F is

    p/(p−1)² · average_{u mod p}* Σ_{n mod p} F_p(n,n+2−ku),

where F_p is extended by zero. The formula follows by counting allowed
residues modulo p and lifting them to the whole p-part of 15|k|b.
The average depends only on whether p divides k. Rounding each class
of t has a power-saving cost. The rest of the coefficient is
S_{|k|b} with the factors at 3 and 5 omitted. Thus the total local
factor at 15 is a linear combination of 1_{d|k} for d|15. At k=0
it vanishes by the pointwise diagonal computation. The completed
alternating integrals are those of 2471 with periods edt instead of
et, with d≤15 odd. They obey the same estimates. No unknown diagonal
needs to be subtracted. This proves the claimed cancellation.

## Reduction to even primitive characters with primitive quotient

One can go further by changing the modulus sample. This does not delete
the imprimitive terms from the original average. Instead the following
new average recovers the *same* discrepancy, for each fixed M.

Put Y=L⁸. Use all Q in [U,V] divisible by W² and by no prime in
(H,Y]. Write E' for their uniform average, ρ'=E'β_Q, and T' for the
corresponding normalized trace. Then

    T'_M = T_M + o_M(1),     2T'₊ = T_M + o_M(1).                     (9)

Here are details to justify the change in sampling. First average over
multiples of W²d for any squarefree product d of at most J=⌈log L⌉
primes from (H,Y]. Equations (3) and (5) of 2471 and the reflected
estimate (8) hold with this averaging and its own normalization,
uniformly in d. Indeed W²d≤X^(1/8+o(1)) by the prime number theorem
and Y^J=X^o(1). In the small-divisor argument use

    b=W²d/gcd(W²d,s),     M_s≥X^(7/8−o(1)),     m≤X^(1/8+c+o(1)).

The first progression error from 2471, summed over k and s, has
exponent at most −1/2+1/8+7c/2+o(1)<−1/4. The second has exponent
at most −1/2+1/8+7c/2+o(1) as well. The omitted prime powers and
rounding errors are smaller. The Euler expansion uses only primes
dividing b, irrespective of their exponents. All large-divisor and
individual L-function estimates are unchanged. Uniformly β_Q is
comparable to 1/log H. In fact primes beyond H that divide Q change
the wheel product by a relative O(L/(H log H)) at most.

Now start with the W²-multiples and exclude the medium primes by
inclusion-exclusion through degree J−1. If ω counts those dividing Q,
the absolute remainder is bounded pointwise by binomial(ω,J).
For each allowed d the divisibility probability is
1/d+O(X^(−7/8+o(1))). By Mertens' theorem the medium prime reciprocal
sum is bounded by an absolute C, so the expected absolute remainder is

    ≤ C^J/J! + X^(−7/8+o(1)) = o(L^(−A))    for every fixed A.

The sum of the probabilities used before the remainder is bounded by
exp(C)+o(1). The surviving proportion among W²-multiples tends to
1/8, by the Mertens product. The individual unnormalized trace and
reflected product cost O_M(L²) by the zero count and Parseval. Apply
the truncation to the unnormalized difference of the trace and
β_Q[ν_X(g²)−S∫g²], and separately to the reflected product. The
bracket is bounded by the upper sieve. The uniform errors thus remain
o_M(1/log H). Division by the surviving proportion and ρ' proves (9).

Use v_χ=τ_h(conjugate χ)Z_χ/φ(h) as in 2471, with v_principal=0.
Define E_M by taking the normalized average E' with weights β_Q/ρ'
of the following restricted sum:

    Σ_{χ,ψ} v_χ conjugate(v_ψ) G_Q(χ,ψ),
    G_Q(χ,ψ) = mean_{a mod h}* e(a/Q) χ(a) conjugate(ψ(a)),
    χ(−1)=ψ(−1)=1, cond(χ)=cond(ψ)=2Q, cond(χ conjugate ψ)=Q.

For fixed M,

    2 E_M = T_M + o_M(1),      limsup_X |b₁/(ρR) − 2 E_M| ≤ C_K/M.    (10)

In (10) the constant depends only on the smoothing kernel of 2471.
To prove this, every prime p dividing Q just once exceeds Y. For the
other primes the local Gauss sum vanishes unless the local character
has full conductor, by summation over fibers. At p exactly dividing
Q the principal label contributes 1 to the local squared Gauss
mass (p−1)². By CRT and Parseval the squared norm of the imprimitive
part of v is at most

    O_M(L² Σ_{p∥Q} (p−1)⁻²) = O_M(L³/Y²).

Here and below p∥Q denotes exponent exactly one. The full vector has
norm O_M(L). The phase is unitary, so removing this part on both sides
costs o_M(1) by Cauchy.

The quotient must descend to Q by fiber orthogonality. At a prime
power exactly dividing Q with exponent at least two, the local
primitive additive phase already has only full-conductor multiplicative
frequencies. At p∥Q remove its mean −1/(p−1). The product of these
centered phases implements exactly the restriction on the quotient,
without changing the surviving entries. By telescoping, the supremum
norm of the change to the multiplier is bounded by

    ∏_{p∥Q}(1+1/(p−1)) − 1 ≪ L/Y.

Multiplication by the energy O_M(L²) gives o_M(1). This proves (10)
from (9) and (1) of 2471. Every retained entry has magnitude
√Q/φ(Q), by the primitive Gauss formula at Q.

The remaining problem is lim_{M→∞} limsup_{X→∞} |E_M|=0.
By (10) this is equivalent to b₁=o(X/(L² log H)), and hence to the
gap-two asymptotic by the dyadic count identity of paper 2471. There is
no interchange of limits here. The simplification to exact conductors
and one parity does not bound the surviving phases. Neither a count of
simple zeros nor the diagonal energy controls this signed sum.

## Lean coverage and sources

The proofs below extend the earlier finite results in
[ParetoPrimitiveGap](Analysis/ParetoPrimitiveGap.lean).

* [ParetoCharacterTrace](Analysis/ParetoCharacterTrace.lean) uses actual
  Dirichlet characters on ZMod h and the standard additive character.
  The row is φ(h) times the normalized row. `recover` and
  `pareto_recover` prove the unit character expansion, including finite
  real-weighted Pareto Mangoldt moments. `inv_conj`, `add_conj`,
  `tau_conj`, `reflect`, `parity_projection`, `sign_square`,
  `signed_sector`, `mixed_cancel`, `even_recovery`, `odd_recovery`
  and `moments_conj` give (6) and the exact reflected identities
  under the stated conjugacy condition, and verify the condition for
  arithmetic moments. `orth`, `char_dot`, `tau_energy`,
  `row_parseval` and `row_error` give the two orthogonalities, exact
  Gauss mass and the dimension-free mean-square transfer. Divide
  `row_error` by φ(h)³ for the normalized mean square.
* [ParetoDyadicSmoothing](Analysis/ParetoDyadicSmoothing.lean) proves
  the Lebesgue smoothing estimate used at the end of 2471. For a
  probability law μ with finite absolute first moment and M>0 set
  g(x)=∫f(x−y/M)dμ(y). Theorems `translate`, `smooth_l1` and
  `square_budget` prove, respectively, a translation cost ≤4|v|,
  an L¹ error ≤4 E|y|/M and ∫|g²−f²|≤16 E|y|/M, with integrability.
  Take dμ(y)=K(y)dy to match 2471. The last integral is against
  Lebesgue measure, not the prime-pair measure.

See the analytic references in [2471](THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md).
The change of sampling also uses the prime number theorem and Mertens'
sum and product theorems. The explicit formula, its zero symmetries,
the sieve and progression estimates, (7)–(10) and the selection at 3 and
5 are paper arguments. The remaining signed cancellation and the
Hardy–Littlewood asymptotic at gap two remain open.
