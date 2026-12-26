# A fixed-height Dirichlet-zero test for the primitive gap-two mode

This extends [the alternating-layer argument](THEOREM_CATALOG_PARETO_ALTERNATING_LAYERS.md).
The signed correlation between distinct characters below remains open.
The estimates and equivalence in this note are paper arguments. See the
last section for the narrower Lean scope.

## The criterion

Take RH and Dirichlet GRH. Simplicity may also be assumed. Multiplicities
are retained, so no separation hypothesis or simplicity estimate is needed.
Use the same L=log X, H=2 floor(L/32), W=∏_{p≤H}p, U=X/H, V=U(1+L⁻⁴),
and take the uniform average over multiples Q of W in [U,V].
Put h=2Q, β_Q=φ(h)/Q, ρ=E β_Q ≍ 1/log H, R=X/L², S=2C₂.
Let b₁ be the average of the primitive terms in paper 2352:

    b₁ = E_Q (1/Q) Σ_{a mod h}* A₀(a/h) conjugate(A₂(a/h)),
    A_j(t) = Σ_{X<n≤2X} 1_{n+j prime} exp(2πint).

Choose once and for all a nonnegative even Schwartz kernel K of integral
one whose Fourier transform is smooth and supported in [−1,1]. For
example square the inverse transform of a nonzero real even smooth bump
supported in [−1/2,1/2], then normalize. Use the convention
ĝ(t)=∫g(u)exp(itu)du. For each positive integer M set

    f(u)=exp(u/2) 1_{0<u≤log 2},   K_M(u)=M K(Mu),   g_M=K_M*f.

Here M is the maximum absolute height and is fixed during the X limit. For nonprincipal χ
modulo h let χ* be its primitive inducer, and define

    Z_χ = Σ_{L(1/2+iγ,χ*)=0, |γ|≤M} exp(iγ log X) ĝ_M(γ).
    D_Q(a) = (1/φ(h)) Σ_{χ≠χ₀ mod h} τ_h(conjugate χ) χ(a) Z_χ,
    τ_h(χ) = Σ_{r mod h}* χ(r) exp(2πir/h).
    T_M = E_Q [β_Q (1/φ(h)) Σ_{a mod h}* exp(2πia/Q) |D_Q(a)|²] / ρ.

Here a star on a sum means unit residues. Include both signs of the ordinate, counting zeros with
multiplicity. The exponential has a positive sign in both definitions.
The phase 2a/h=a/Q tests the integer shift +2.

For a constant C depending only on the initial kernel,

    limsup_{X→∞} | b₁/(ρR) − T_M | ≤ C/M.                            (1)

Consequently the requested estimate follows exactly when

    lim_{M→∞} limsup_{X→∞} |T_M| = 0.                                (2)

This does not assert that a single fixed band suffices. Uniformity in
growing height is not needed. In (2) one may discard all self-pairs of
characters and all pairs involving a small conductor, as quantified below.

## A weighted primitive identity

Fix any real Schwartz g with smooth compactly supported Fourier transform.
Take c=1/32. Let η be a smooth cutoff, equal to 1 on [−c/2,c/2] and
supported inside (−c,c). Define

    w(x)=x^(−1/2) g(log(x/X)) η(log(x/X)/L)  for x>0, zero otherwise,
    P(a)=Σ_n Λ(n) w(n) exp(2πian/h),
    ν_X=Σ_{p,p+2 prime} (log p log(p+2)/√(p(p+2))) δ_{log(p/X)}.

All sums defining P are finite. We claim

    E_Q (1/Q) Σ_{a mod h}* exp(2πia/Q) |P(a)|²
         = ρ [ν_X(g²) − S ∫ g²] + o_g(ρ).                          (3)

Write B(t) for the sum over odd numerators mod 2t divided by t, using
the same test w and the phase for gap two at that modulus. Odd harmonic
orthogonality gives the signed physical sum over n−m+2=kt with sign
(−1)^k and weights Λ(n)w(n)Λ(m)w(m). Möbius inversion gives the left
side of (3) as E_Q Σ_{s|Q, s odd} μ(s)B(Q/s)/s. All t=Q/s are even.
The k=0 weight is therefore exactly ρ times the actual weighted
prime-power pair sum, because Σ_{s|Q, s odd} μ(s)/s=β_Q.

On each unit interval in log coordinates ν_X has uniformly bounded
mass by the upper-bound sieve for two linear forms. Endpoints near
small primes cause no problem. The replacement of the weighted diagonal
by ν_X(g²) costs o(1). Indeed proper powers contribute at most
X^((1+c)/2−1+c+o(1)), and at prime sites one can remove η and replace
log((p+2)/X) by log(p/X) using Schwartz tails and the derivative bound.
Also ∫w(x)w(x+2)dx=∫g²+o(1) by the same substitution and estimates.

Large divisors. If t≤V is even, |B(t)|≪_g L⁴. To see this, group the
odd numerators by their reduced denominator r. Then 4|r, so the sum
of a primitive additive character over units vanishes by pairing a with
a+r/2. On the units apply character Parseval. For nonprincipal χ,
the RH and GRH bound on the twisted Chebyshev sum and partial summation
give |Σχ(n)Λ(n)w(n)|≪_g L². Indeed √x cancels the inverse square root,
and the integrated derivative after the log substitution costs
O_g(∫(|g|+|g′|)). The mean square over primitive numerators is bounded
by the square of this maximum, by Σ_χ |τ_r(χ)|²=φ(r)². Nonunits are
powers of primes dividing r, with total weighted size ≪ X^(−(1−c)/2)L².
The primitive numerator counts sum to t. The same argument with h
shows that removing nonunits costs o(ρ) in (3).

Take D=exp(20(log L)²). The Rankin bound from the preceding note with
exponent 1/log L gives Σ_{s|Q,s>D}1/s ≪ L⁻²⁰(log L)^O(1) uniformly.
This handles the tail, also after removal of the bounded diagonal.

Small divisors. Condition on s|Q, for s odd and s≤D. Then t=Q/s
runs through multiples of b=W/gcd(W,s) on J=[U/s,V/s], of number
M_s=X^(15/16+o(1)). For k≠0, |k|≤X^(c+o(1)), put m=|k|b and

    I_k(t)=∫ w(x) w(x+2−kt) dx,
    S_m=2 ∏_{p|m, p>2} (1−(p−1)⁻²).

The conditional average of the k-th prime-power pair sum, before its
sign, is S_m times the continuous average of I_k(t) over J, with a
power-saving error. Here are details to account for the enlarged support.

Let A=X^(1−c), B=X^(1+c). Both the supremum and total variation of w are
O_g(A^(−1/2)). On [A,B] a nonunit modulo m with nonzero Mangoldt weight
is a proper prime power since m≤X^(1/16+c+o(1))<A. Omitting all pairs
involving such a power costs at most B^(1/2+o(1))/A per k and t.
For a fixed lower prime power n with n and n+2 units, the upper argument
visits n+2 modulo m in n+2−kJ. GRH partial summation gives the integral
of w divided by φ(m), with error O_g(√(B/A)L²). After summing n
and dividing by M_s the error is ≪ B^(3/2)L³/(A M_s). Change variables
to t in that integral, giving the factor |k|/φ(m). At fixed t the
sum over the lower sites in each good class is replaced by I_k(t)/φ(m)
with error O_g(√B L²/A). After continuous averaging, the coefficient
is m times the good-class count divided by φ(m)², namely S_m. This
second error is ≪ m√B L²/A. Replacing M_s by |J|/b in the main term
costs O_g(1/M_s), by Cauchy and ∫w²≪1. These errors sum to O_g(X^(-1/4))
over the indicated s and k, with room to spare.

Alternation. Insert the zero shift with coefficient S, not S_b. Expanding
the local factors makes the resulting signed sum

    S_b Σ_{(e,b)=1} μ(e)/φ(e)² · J_e(t),
    J_e(t) = Σ_{j∈ℤ} (−1)^j I_{ej}(t).

Indeed e must be odd, and at k=0 the full Euler product gives S.
For a=et, the last sum equals the integral over 0<y≤a of the product of
the two alternating rows w(y+ia) and w(y+ia+2), with i running over
the integers. For a≥2 the negative indices of the second row give
zero since w vanishes on (−∞,2]. For y>0 the variation of w on
[y,∞) is, for every fixed N,

    ≪_{g,N} y^(−1/2) (1+|log(y/X)|)^(−N).

Integrate |w′| from y to infinity, setting x=y exp(v) and absorbing
(1+v)^N into exp(−v/2). An alternating sum is bounded by this variation,
by pairing adjacent sites. For the second row use y+2. Integrating the
squares up to a and a+2 respectively bounds |J_e| by O_g(1), and
by O_{g,N}((log H)^(−N)) for e≤√H, as t≤2X/H. The complementary
absolute Euler tail is ≪ H^(−1/4), since Σ_e √e/φ(e)² converges.
This argument bounds all inserted sums by an arbitrary inverse power
of log H. The loss Σ_{s≤D}1/s=O((log L)²) is harmless. Removing the
inserted density at zero and restoring the exact diagonal proves (3).

## From the Pareto weight to a bounded strip of zeros

For nonprincipal χ mod h write Cχ=Σ_n χ(n)Λ(n)w(n).
Replacing χ by its primitive inducer costs O(A^(−1/2)L²). Mellin
inversion and the explicit formula for the primitive logarithmic
derivative give, for every fixed N,

    Cχ = −Σ_{γ of χ*} exp(iγL) ĝ(γ) + O_{g,N}(L^(−N)).              (4)

Details of the truncation matter here. Apply the contour shift first to
the smooth compactly supported w, not to the uncut Mellin packet.
With G_X(u)=g(u)η(u/L), its Mellin transform is

    W_X(s) = X^(s−1/2) ∫ G_X(u) exp((s−1/2)u)du.

Shift the integral of −L′/L(s,χ*) W_X(s) from 2 to −1/2. There is
no pole at 1. The possible trivial zero at 0 contributes at most
O_g(X^(−(1−c)/2)). On the left line the functional equation,
absolute convergence at 3/2 and the gamma logarithmic derivative
bound cost O(log(h(2+|t|))). Two integrations by parts bound the
transform there by O_g(X^(−1+c)(1+|t|)^(−2)). Thus this line,
which accounts for the dual contribution, is negligible. As usual the
horizontal contours may be taken a distance ≫1/log(h(2+|t|)) from
zero ordinates, using the unit-interval zero count and the local
partial fraction expansion, followed by rapid Mellin decay.
Under GRH the remaining residues use the ordinary Fourier transform
of G_X. The L¹ norms of g−G_X and its first two derivatives are
O_{g,N}(L^(−N)) for every N. The unit-interval zero count
O(log(h(2+|t|))) absorbs the resulting inverse-square Fourier tail
at the cost of one power of L. This proves (4), uniformly in χ. For
g=g_M the transform of g itself vanishes outside [−M,M].

On units, character inversion gives
P(a)=Σχ τ_h(conjugate χ)χ(a) Cχ/φ(h) after removal of the nonunits.
The principal additive sum is exactly zero since 4|h. By character
Parseval and the Gauss sum square identity, the normalized ℓ² error
after replacing P by −D_Q is O_{M,N}(L^(−N)). Each of the two row
norms is O_M(L), by (4) and the zero count. Cauchy, with the phase
left inside the original bilinear expression, now gives from (3)

    T_M = ν_X(g_M²) − S ∫ g_M² + o_M(1).                            (5)

## Returning to the actual dyadic count

The limsup error in (1) is quantitative, even though M stays fixed as
X grows. First, ∫ f²=1, and ν_X(f²)=N_X/R+O(1/L) by comparing the
logs on (X,2X] and applying the upper-bound sieve. The unweighted
primitive estimate of the preceding note gives
b₁/(ρR)=N_X/R−S+o(1).

For each fixed bounded log interval J of length at most one,

    limsup_{X→∞} ν_X(J) ≪ |J|,

with an absolute implied constant. Translate the two linear forms to
the left endpoint and use the sieve on an interval of length
Y ≍ X exp(inf J) |J|. Their determinant is still 2. With J fixed and
of positive length, the squared logarithms are absorbed by log² Y.
Singletons have vanishing weight. By upper step sums this gives the
same upper bound with ∫r in place of |J| for any nonnegative Riemann
integrable compactly supported test r. The uniform unit-interval mass
bound allows rapidly decaying tails, by first taking a fixed compact
interval and then expanding it.

Apply this to r=|g_M²−f²|. Translation of f by v costs at most
Var(f)|v| in L¹, so convolution costs at most
Var(f) ∫ |v|K(v)dv / M. The suprema of both functions are bounded
by √2, giving ∫r≪1/M. This proves (1) from (5). The constant in the
limsup estimate is independent of M. The inner cutoff for X need not
be uniform in M. The triangle inequality in both directions gives
the equivalence with (2).

## Only interactions between different large conductors remain

Put v_χ=τ_h(conjugate χ)Z_χ/φ(h), so that D_Q(a)=Σ v_χ χ(a).
The normalized unit-residue energy in the definition of T_M is a
quadratic form with entries

    (1/φ(h)) Σ_{a mod h}* exp(2πia/Q) χ(a) conjugate(ψ(a)).

These entries use character labels, not just the numerical ordinates.
The norm of v is O_M(L). The matrix is a unitary multiplier in the
character basis. Its diagonal is μ(Q)/φ(Q) since the units modulo 2Q
cover those modulo Q twice. Thus the contribution of all terms χ=ψ,
including pairs of different ordinates within a character, is o_M(1).
Simplicity of ζ does not improve this bound: the principal character
was removed exactly. Even if every Dirichlet zero is simple, the
entries with different character labels survive.

One may restrict both conductor sizes to

    cond(χ), cond(ψ) > h/L¹².

Indeed a character induced from conductor r has Gauss sum of magnitude
at most √r by the induced Gauss sum formula (zero unless h/r is
squarefree and coprime to r). There are at most φ(r) such characters.
The squared norm lost is bounded by

    O_M( L² (h/φ(h))² Σ_{d≥L¹²} d⁻² ) = O_M(L⁻¹⁰(log L)²).

Here h/φ(h)≪log L by the wheel construction. Apply Cauchy and the
unitary norm to each omitted cross term.

There is also a restriction on the quotient character. It must descend
to the units modulo Q by orthogonality on the fibers, and one can
retain only

    cond(χ conjugate ψ) > Q / exp(20(log L)²).

To see this, factor the phase into local primitive additive phases e_p
using CRT on Q. For p^ν exactly dividing Q with ν≥2, the average of
e_p along each fiber over units modulo p^(ν−1) is zero. All its local
multiplicative frequencies thus have conductor p^ν. For ν=1 split it
as −1/(p−1) plus e_p+1/(p−1), the latter having zero mean. The piece
of exact conductor Q/d is zero unless d is a product of primes dividing
Q exactly once, and has supremum at most (Q/φ(Q))/d. This follows by
multiplying 1/(p−1) for p|d and at most p/(p−1) at the other primes.
The omitted multiplier therefore has operator norm at most

    (Q/φ(Q)) Σ_{d|Q,d≥D} 1/d ≪ L⁻²⁰ (log L)^O(1).

Multiplying by the energy O_M(L²) proves the assertion. The normalized
Q weights β_Q/ρ sum to one under averaging, so the errors remain small.
One can make another deletion independently of the conductor cutoffs.
Each matrix entry has magnitude at most √Q/φ(Q): it is zero when the
quotient fails to descend and otherwise is an induced Gauss sum divided
by φ(Q). Any collection of ordered pairs with at most √Q/L⁴ partners
per row and per column therefore costs at most

    (Q/φ(Q)) L⁻⁴ ‖v‖² = o_M(1).

This follows by applying 2|v_i v_j|≤|v_i|²+|v_j|² to the deleted
entries. It applies in particular to all conjugate pairs. It applies
also after the previous deletions, since the surviving matrix entries
are unchanged. The localized test (2) still requires cancellation between the two
distinct large-conductor zero sums, with a nontrivial relative character.
No estimate here bounds this last term by o(1).

## Lean coverage

[ParetoPrimitiveGap.lean](Analysis/ParetoPrimitiveGap.lean),
namespace `RiemannResearch.Analysis.ParetoPrimitiveGap`.

* `principal_zero`, `remove_mean` and `regroup` remove the constant mode
  exactly and regroup the Pareto Mangoldt inverse on unit residue classes.
  For (3), choose I to be the positive sites of the compact support
  coprime to h, and N an upper bound on those sites.
* `synthesize`, `split_matrix` and `pareto_matrix` pass a supplied finite
  expansion of the centered residue masses through the primitive trace.
  Character inversion supplies that expansion in the application.
* `energy_difference` and `energy_budget` control replacement of one
  vector by another. `energy_split` distinguishes self terms from
  different labels. `units_sum`, `phase_two` and `flat_self` compute the
  exact unnormalized self multiplier 2μ(Q). `discard_pairs` proves the
  row and column estimate used for sparse deletions.
* `windows_iff` proves the two-limit transfer under an eventual error
  budget tending to zero. For (1) use a slightly larger constant in C/M.
  Restrict X to integer values for the Lean statement. The analytic
  formulae (1), (3), (4), (5), the conductor restrictions and the
  inputs on primes and zeros are paper arguments. Neither (2) nor
  Hardy–Littlewood at gap two has been proved.

## References for analytic inputs

* [Ford, Sieve Methods, theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf)
  for the uniform upper sieve on translated pairs of linear forms.
* [Primitive Characters and Gauss Sums, chapter 9](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf)
  for primitive magnitudes and the induced Gauss sum formula, theorem 10.
* [Notes on Davenport, Dirichlet logarithmic derivatives and the explicit formula](https://w3.impa.br/~goncalves/NotesDavenport.pdf)
  for the functional equation, local zero counts and contour estimates.
* [Goldmakher, proof of proposition 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65D8AFB7DE3386CEC8EF0ED4288C369B/S0008414X00005897a.pdf/character-sums-to-smooth-moduli-are-small.pdf)
  for the nonprincipal GRH prime bound. The extension to prime powers
  follows by summing their weights, and the principal error uses RH.
