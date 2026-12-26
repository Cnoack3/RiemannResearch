# Joint residue and ordinate tests for the ternary phase

This continues [2471](THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md),
[2483](THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md) and
[2490](THEOREM_CATALOG_PARETO_TERNARY_TRACE.md). The results below concern
the actual Dirichlet zeros. Assume RH, Dirichlet GRH and simplicity of the
zeros being counted. Alternatively retain multiplicities everywhere.
The common scalar in the asymptotic remains open.

## A joint asymptotic with one undetermined term

Keep L=log X, H=2 floor(L/32), W=∏_{p≤H}p, U=X/H, V=U(1+L⁻⁴).
Use exactly the auxiliary Q family of 2483, multiples of W² in [U,V]
having no prime factor in (H,L⁸]. Set h=2Q, β_Q=φ(h)/Q and
ρ'=E'β_Q. Use probability weights β_Q/ρ' under the uniform average E'.
Set d=W/2, so d is odd and d divides h/3 for large X.

Partition [U,V] into intervals of lengths between X^(7/8) and 2X^(7/8),
assigning shared endpoints just once. Write B(Q) for the bin and
z(Q)=(Q/W²) mod d. Each triple a,a+h/3,a+2h/3 of units has just one
v=a mod d. Allow any complex test F(B,z,v) with |F|≤1, changing with X.
Use the exact reference mean

    F₀ = E' [(β_Q/ρ') mean_{v mod d}* F(B(Q),z(Q),v)].

There are X^(1/4+o(1)) joint cells. No regularity across them is required.

For a real Schwartz test g with smooth compactly supported transform
ĝ(γ)=∫g(x) exp(iγx)dx, form the even character row D₊ as in 2483.
Write D₊,s for the row with each zero term multiplied by exp(isγ),
so g is replaced by g(x−s). Put ω=exp(2πi/3), e(t)=exp(2πit) and

    u_s(a) = (1/3) Σ_{j=0}² D₊,s(a+jh/3) ω^(−j),
    B_X(F,s) = 2 E' [(β_Q/ρ') mean_{triples a}
                   F(B,z,a mod d) e(a/Q) conjugate(u_s(a) u_{−s}(a))].

The factor two accounts for the even sector. In the zero expansion this
is a twist exp(is(γ−γ')) on ordered pairs in the product of two
complex-linear projections (see below). Define the signed measure

    μ_X = Σ_{p,p+2 prime} log p log(p+2)/√(p(p+2)) δ_{log(p/X)}
          − S dx,        S=2C₂.

For fixed g, throughout |s|≤L/128, and for any N>0,

    B_X(F,s) = F₀ ∫g(x−s)g(x+s) dμ_X(x) + E_X(F,s),                 (13)
    |E_X(F,s)| ≪_{g,N} (1+log H+|s|)^(−N) + L^(−N).

In particular all mean-zero joint tests cancel, uniformly. At s=0 this
is total variation convergence of the signed cell measure to its own
total mass times the reference cell probabilities. It does not give
relative errors for individual rare cells. For F=1 it leaves the mass
itself. For L^ε≤|s|≤L/128, even the uncentered statistic is smaller
than every fixed inverse power of L by the Schwartz overlap bound.

## Exact projection and replacement

All primitive additive Gauss coefficients vanish on labels trivial on
the kernel of reduction from h to h/3, by summing along that kernel.
Equivalently the Gauss row has zero sum on each triple, as can also be
seen by expanding the Gauss sums over unit indices and summing the
additive phases. The rows are real by parity and the zero conjugacy of
2483, including after translation. Hence on a triple

    D₊,s(a+jh/3) = u_s ω^j + conjugate(u_s) ω^(−j).

Multiply the two expansions at s and −s and average with ω^(2j).
This gives conjugate(u_s u_{−s}). In particular the product is invariant
after multiplication by e(a/Q) and change of representative. Equivalently
conjugate(u_s) is the linear projection with weights (1,ω,conjugate(ω))/3.
Use this latter expression before expanding into ordinate pairs. Thus
B_X is exactly twice the weighted unit average of
F e(a/Q) D₊,s(a) D₊,−s(a). No arbitrary replacement of a zero packet
by a vector obeying a sup bound occurs here.

Use the compact cutoff η of 2471 with c=1/32. Put

    w_s(y)=y^(−1/2) g(log(y/X)−s) η(log(y/X)/L)

on the positive axis, zero elsewhere. Replace D₊,s by the negative of
the even part of P_s(a)=Σ Λ(n) w_s(n) e(an/h). The error in the
normalized row L² norm is O_{g,A}(L^(−A)) for every A. Indeed (4) of
2471 applies uniformly here. Outside the plateau |x|≤L/64 the distance
to the translated center is at least L/128. Thus the L¹ costs of the
discarded test and its first two derivatives are rapidly small in L.
The left contour, trivial zero and nonunit bounds there still apply,
as the translated L¹ derivative bounds before cutoff are unchanged.
The zero count gives O_g(L) for the normalized row norms. Cauchy
allows the bounded mask, even when it depends on X and Q. The
principal label is killed since 4|h. The primitive inducer and the
character mod h have identical critical-line zeros, since extra Euler
factors have no zeros there.

## Arithmetic calculation in a single bin and modulus residue

First impose divisibility by W²q₀, where q₀ is a squarefree product of
at most ⌈log L⌉ primes from (H,L⁸]. This auxiliary integer is
X^o(1). Work within
one bin and one fixed z, so the function f(v)=F(B,z,v) is fixed.
Expand the two even parts with signs ε,δ=±1, using phase
εn−δm+2, with overall coefficient 1/2 for each orientation including
the outer factor two. Handle one orientation at a time.

Extend f by zero to nonunits. In the odd-numerator Möbius inversion
of 2471 only squarefree divisors l|Q coprime to 2d remain. Write
T=Q/(ld). For a=l j, group odd j mod 2dT by v=j mod d. On the
lifts j≡j_v mod 2d, j_v odd, averaging e(j(εn−δm+2)/(2dT))
gives zero unless εn−δm+2=kT. If this holds, the phase is

    e(j_v k/(2d)) = (−1)^k e_d(k v / 2),

where e_d(x)=e(x/d) and division by 2 is in ℤ/d. Thus the unnormalized
β_Q-weighted unit average for this orientation equals

    Σ_l μ(l)/l · (1/d) Σ_{v mod d} f(lv) Σ_k (−1)^k e_d(kv/2)
       Σ_{εn−δm+2=kT} Λ(n)Λ(m) w_s(n)w_{−s}(m).                  (14)

The k=0 term for equal signs is the actual shift ±2. Opposite signs
have no k=0 term on the support. In either case the v average at zero
is φ(d)/d times the unit mean of f, independently of l. Also

    (φ(d)/d) Σ_{l|Q,(l,2d)=1} μ(l)/l = β_Q.

Take l≤exp((A+20)(log L)²) first. The larger divisors together cost
O_{g,A}(L^(−A)) for arbitrarily large fixed A. Indeed apply Cauchy
before separating v, with the bounded mask still in the odd-numerator
sum. Its two squared row means are O_g(L⁴) by the primitive-denominator
argument of 2471. Use its Rankin bound with the increased cutoff.
The isolated diagonal is bounded and has the same negligible tail.

Conditional on l|Q, T belongs to one residue class modulo
b=W²q₀/gcd(q₀,l). In fact T=(b/d)j and
(q₀/gcd(q₀,l)) l j ≡ z mod d. This last multiplier is a unit mod d,
and b/d has all prime factors of b. Hence T is divisible by rad(b)
throughout this progression. The number of samples is at least
X^(11/16−o(1)), since the Q step is ld b. Denote it by M_l.

For k≠0 put m₀=|k|b. In the first progression replacement, fixing n,
the other site lies in one class mod m₀. At every prime dividing m₀,
kT is zero mod that prime. The valid lower classes therefore require
n and εn+2 to be units, giving precisely the factor
S_{m₀}=2 ∏_{p|m₀,p>2}(1−(p−1)^(−2)). The two GRH partial summations
of 2471 give this factor times the continuous T-average of

    I_k(T) = ∫ w_s(x) w_{−s}(δ(εx+2−kT)) dx.

For clarity let A₀=X^(1−c), B₀=X^(1+c). The supremum and total
variation of either weight are O_g(A₀^(−1/2)). The first progression
error per k is O_g(B₀^(3/2)L³/(A₀ M_l)). After changing variable
to T, the second progression error is O_g(m₀√B₀ L²/A₀). These use
the GRH error O(√B₀ L²) for each twisted Chebyshev sum, followed
by partial summation, just as in 2471. Rounding and omitted proper
powers cost O_g(1/M_l+B₀^(1/2+o(1))/A₀). Since

    |k| ≤ X^(3/32+o(1)),    m₀ ≤ X^(7/32+o(1)),

the first error summed over k,l is at most X^(−1/64+o(1)), and the
second is smaller. The v sum is already normalized. These estimates
are uniform in the bin, z, q₀, signs, shifts and mask.

## Why summing the residue tests does not lose a factor d

Insert the continuous k=0 term with coefficient S. For this paragraph
T is the continuous averaging variable in its scaled bin. Expand S_{|k|b}
as in 2471, including the inserted term. This gives the coefficient
S_b μ(e)/φ(e)² summed over (e,b)=1, against

    J_{e,v}(T)=Σ_{j∈ℤ} ζ_v^j I_{ej}(T),    ζ_v=−e_d(e v/2).

Here e is a positive integer, odd and coprime to d. Put A=eT.
For either translated weight w define

    R_{w,ζ}(y)=Σ_{i∈ℤ} ζ^i w(y+iA),
    R_{w}(y;P)=Σ_{i∈ℤ} (−1)^i w(y+iP).

Set x=y+iA with 0<y≤A in J. With n=δ(εi−j), the index
j=εi−δn. The resulting integrand is

    R_{w_s,ζ_v^ε}(y) R_{w_{−s},ζ_v^(−δ)}(δ(εy+2)).

The two squared row norms over a period are unchanged by translation
and reflection, since |ζ_v|=1. Cauchy in (y,v) thus bounds
d⁻¹ Σ_v |J_{e,v}| by the product of the square roots of the two
averaged row energies. For either choice of sign the exact identity is

    (1/d) Σ_{v mod d} ∫_0^A |R_{w,ζ_v^±1}(y)|² dy
        = ∫_0^(dA) |R_w(y;dA)|² dy.

Indeed orthogonality keeps precisely pairs of indices equal mod d.
Writing i=r+dj with 0≤r<d gives sign (−1)^r (−1)^j, and the d
translated pieces cover one longer period. This is the step allowing
arbitrary bounded tests, even when individual terms resonate. The
longer period is P=dA=eQ/l, independent of the residue refinement.

For a weight centered at log shift t=±s, its variation above y>0
is, for any R>0,

    ≪_{g,R} y^(−1/2) (1+|log(y/X)−t|)^(−R).

Integrate its derivative as in 2471 with center X exp(t). On 0<y≤P
the negative sites vanish, so the variation bounds the alternating row.
The squared row integral is O_g(1) always. For e≤√H exp(|s|/2), the
farther center X exp(|s|) exceeds P by a factor at least
√H exp(|s|/2)/2. Its row integral is therefore smaller than every
inverse power of 1+log H+|s|. Above this split the total absolute
Euler weight is O(H^(−1/4)exp(−|s|/4)) by Σ_e √e/φ(e)²<∞.
These bounds absorb Σ_l 1/l≪_A (log L)² for the truncated l sum
and the normalization 1/ρ'≪log H.

Removing the inserted term and restoring the actual diagonal in (14)
now gives the unit mean of f times the normalized difference of the
actual and smooth diagonals. The two equal-sign orientations each have
coefficient 1/2. The opposite-sign orientations have neither diagonal.
Proper powers cost a power saving. Translation of a site by 2 and removal
of the cutoff cost O_{g,A}(L^(−A)) by the derivative estimates and
uniform bounded mass of the twin measure on unit log intervals
(two-form upper sieve, as in 2471). The two equal-sign differences
are therefore both ∫g(x−s)g(x+s)dμ_X(x) to this precision.

Finally impose the exclusion of primes in (H,L⁸] as in 2483. In each bin
and z-class, every allowed q₀ has divisibility probability
1/q₀+O(X^(−11/16+o(1))) among W²-multiples, by coprimality to d and
counting one progression. The degree-J remainder, J=⌈log L⌉, is bounded
in expectation by C^J/J!+X^(−11/16+o(1)) using the bounded reciprocal
sum of those primes. This is rapidly small in L, the absolute sum
of the retained probabilities is bounded, and the surviving fraction
tends uniformly to 1/8. The individual unit means are O_g(L²) on the
zero side. Apply the sieve to the difference **before** dividing by
the mean β_Q. Recombine bins and z with their actual β_Q weights.
This proves (13), with no error multiplied by the number of cells.

## What survives at the spacing of individual zeros

Choose a Schwartz function ψ with smooth transform supported in
[−1/128,1/128]. Let K_X(F,y) be the zero-pair expansion of B_X(F,0)
with each ordered pair multiplied by ψ(L(γ−γ'−y)). These are smooth
windows on scale 1/L, not sharp counts of coincident ordinates.
For the transform convention of 2471, Fourier inversion gives

    L K_X(F,y) = (1/(2π)) ∫ ψ̂(−s/L) exp(−isy) B_X(F,s) ds.

Put H_{g,y}(x)=∫ exp(−isy) g(x−s)g(x+s) ds. Then

    L K_X(F,y) = F₀ ψ̂(0)/(2π) ∫ H_{g,y} dμ_X + o_g,ψ(1),           (15)

uniformly in F and real y. Indeed the error in (13) has integral o(1)
on |s|≤L/128. The total variation of μ_X has uniformly bounded mass
per unit interval by the upper sieve. Therefore the integral of
|g(x−s)g(x+s)| against it is rapidly decreasing in |s|, uniformly in X,
by splitting according to which argument has absolute value ≥|s|.
This justifies Fubini, replacing ψ̂(−s/L) by ψ̂(0) and extending the main
integral. In particular K_X(F,y)=O(1/L) for every bounded mask.
It is o(1/L) for every mean-zero mask, or for every ψ with integral zero.

For the original g=g_M, (15) converts the missing estimate to **one
central strip per fixed height**. Choose the initial kernel K as in
2471 with transform strictly positive on (−1,1), by taking the initial
bump positive in the interior. Choose ψ̂(0) nonzero. Then

    K_X(1,0)=o_M(1/L) for each fixed positive integer M              (16)

is equivalent to the dyadic gap-two asymptotic. Indeed the change of
variables x−s, x+s gives

    Fourier(H_{g,y})(ξ) = (1/2) ĝ((ξ+y)/2) ĝ((ξ−y)/2).

At y=0 this has no zero on (−2M,2M), since the transform of f is
(2^(1/2+it)−1)/(1/2+it). For any smooth compact-frequency test choose
M large enough to contain its Fourier support strictly inside that
interval. Divide its transform by the transform of H_{g,0} there, and
extend the quotient by zero. The resulting inverse transform is a
Schwartz function. Convolving with it transfers the limit in (15)
to that test, because integrating H_{g,0}(x−t) against μ_X equals
integrating H_{g,0} against μ_{X exp(t)}, uniformly bounded in X,t.
Dominated convergence applies for each fixed t. Smooth Fourier cutoffs
then give the result for every Schwartz test by convergence in Schwartz
norm and the uniform interval bound. Positivity of the original twin
measure gives the result for exp(x) on 0<x≤log 2 by upper and lower
smooth approximations. The integral against the twin measure before
subtracting S dx is L² N_X/X + O(1/L) as in 2471.

Conversely the full dyadic asymptotic gives the cumulative asymptotic
by summing dyadic intervals with the upper sieve for the tail. Hence
it gives the correct limit on every fixed log interval by subtraction
and partial summation. Approximation and the same tail bound apply to
H_{g,0}. This proves the converse. Here X ranges over real scales.
For integer scales alone, the signed integrals of fixed smooth tests
change by O_g(1/X) under rounding X, by their derivative and the unit
interval bound. This gives the same deconvolution argument.

## A Gaussian version with just one remaining scalar

One can instead take g(x)=exp(−x²/2) and sum over all ordinates. Its
transform is √(2π) exp(−γ²/2). Absolute convergence and the O(L) row
bound follow from the unit-interval zero count and Gauss Parseval.
The contour argument for (13) only uses Schwartz decay when no hard
height cutoff is requested. Equivalently truncate at √(20 log L).
The omitted row norm is O(L exp(−10 log L+O(√(log L)))) uniformly in s,
so Cauchy gives negligible error even after multiplying by L.
In this version write Δ_X=∫ exp(−x²) dμ_X. Since the translated product
is exactly exp(−x²−s²), (15) becomes

    L K_X(F,y) = F₀ ψ̂(0)/(2√π) exp(−y²/4) Δ_X + o(1).             (17)

In particular the actual ordered zero-pair statistic satisfies

    K_X(F,y) − F₀ exp(−y²/4) K_X(1,0) = o(1/L)

uniformly in the mask and center. If ψ̂(0)≠0 the one missing scalar
estimate K_X(1,0)=o(1/L) is equivalent to Hardy–Littlewood at gap two,
by the same Fourier division since the Gaussian transform never vanishes.
No smallness of Δ_X has been deduced. In particular an O(1/L) bound
cannot be substituted for little-o at this step.

## Verification scope

[ParetoJointPhase.lean](Analysis/ParetoJointPhase.lean) has 18 theorems
in the namespace `RiemannResearch.Analysis.ParetoJointPhase`.

* `additive_dot`, `wave_parseval`, `fold_wave`, `weighted_budget` and
  `orbit_cancel` prove the finite cyclic identities and the bounded-mask
  estimate. In the folding identity take the class index to be ±ei/2
  modulo d and include the alternating sign in the coefficient.
* `bilinear_triple` and `real_triple` compute the projection, including
  the orientation at +2. `root_cycle`, `gauss_cycle` and `even_cycle`
  prove that the actual Gauss row sums to zero on unit triples with
  nonzero step r and r+r+r=0. Here r=h/3.
* `Window.exact_mem` specifies a supplied complete finite critical-line
  list using Mathlib's Dirichlet L-function. Theorems `osc_diff`,
  `sector_eq`, `joint_osc`, `projected_packet`, `joint_triple` and
  `exact_joint` prove the finite two-ordinate factorization and its
  exact triple form. `joint_integral` interchanges a frequency integral
  with this finite paired sum under the stated integrability hypotheses.
  `gaussian_product` proves the translated Gaussian identity.

This is a conditional research reduction. Lean does not construct the
windows, prove zero conjugacy or simplicity, supply the explicit formula,
derive the analytic estimates (13)–(17), or establish the central
little-o. The estimates on primes and zeros use the analytic inputs
and references of [2471](THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md).
The Gaussian deconvolution also follows the approach of Mixed paper 2856.
The full joint phase cancellation and TP-05 remain open.
