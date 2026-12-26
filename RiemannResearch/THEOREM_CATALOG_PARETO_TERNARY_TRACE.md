# What an individual character estimate misses at gap two

Companion to [the even primitive reduction](THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md).
Use the auxiliary family there, Q divisible by W² with no prime factors
in (H,L⁸], h=2Q. In this note all averages over a are normalized over
the units mod h and e(x)=exp(2πix). The examples concern arbitrary
coefficient data. They are **not** L-function zero sets.

## A sharp local bound

Let D be a sum of characters primitive at the 3-part of h. Then

    |mean_a e(a/Q) |D(a)|²| ≤ (1/2) mean_a |D(a)|².                 (11)

Indeed split the units into triples a+jh/3 for j=0,1,2. Each triple
is a multiplicative coset of the kernel for reduction to h/3 since 9|h.
The sum of D on it vanishes by primitivity at 3. Writing ω=e(1/3),
D(a+jh/3)=uω^j+vω^(−j), while the phase changes by ω^(2j).
The local signed mean has magnitude |uv| and the local mean energy
is |u|²+|v|². The loss from taking half the energy is exactly
(|u|−|v|)²/2 before taking the triangle inequality across triples.

This gives a precise target for the actual zero data. Apply the identity
to D₊ from (9) on the auxiliary family, before quotient trimming.
Every nonzero Gauss coefficient is primitive at 3, by cancellation on
the kernel above. Since D₊ is real, v=conjugate(u) and the loss is
identically zero on **every** triple. More explicitly, put

    u_{Q,a}=(1/3) Σ_{j=0}² D₊(a+jh/3) ω^(−j).

The local signed mean is e(a/Q) conjugate(u_{Q,a})². It is independent
of the representative a of the triple. The local mean energy is exactly
2|u_{Q,a}|². Thus (9) yields

    T_M = 2 E'_Q [(β_Q/ρ') mean_{triples a} e(a/Q) conjugate(u_{Q,a})²]
          + o_M(1).

Any further saving from this decomposition requires cancellation of the
complex quantities across triples or moduli, or a sufficiently small
total energy. There is no extra local norm saving in the real sector.

The constant is asymptotically sharp even on the even sector of (10).
Give every even character the input Z=√2 and every odd character zero.
The principal Gauss sum is zero. Character inversion at 1 and −1 gives
D(a)=√2 cos(2πa/h), with mean energy 1 and signed mean 1/2 because
the unit means of e(a/Q) and e(2a/Q) vanish by 9|Q. The two conductor
truncations in (10) cost o(1), also in the energy for the vector
truncation. Thus the character symmetries alone cannot improve (11)
to a bound tending to zero.

## A shared nonnegative array at the prime density

The preceding example has an artificial low mode. The following stronger
test uses one common zero-one array for every modulus at a given X, and
the very same test functions g_M as in paper 2471. It works with either
λ=0 or λ=2. It is an abstract obstruction to proofs using only the
listed controls. In particular it says nothing about whether the joint
analytic identities for the actual zeros suffice.

Put C=W/φ(W), I=[X/√H,X√H] and w(n)=g_M(log(n/X))/√n on I, zero
elsewhere. The interval I is an extra truncation for this construction.
For each sufficiently large X there are bits B_n, supported on the
units modulo W in I, with

    Σ_{X<n≤2X} B_n ∼ X/L,
    Σ_{X<n≤2X−2} B_n B_{n+2} = (λ S + o(1)) X/L².

For χ mod h nonprincipal put

    Zχ = Σ_n (log n) B_n w(n) χ(n).

Take D from these Z by exactly the character formula in paper 2471.
For every fixed M the following hold uniformly in this Q-family:

    Z_{χ⁻¹} = conjugate(Zχ),                 max_{χ≠1}|Zχ| ≪_M L,
    mean_a |D(a)|² = (∫g_M² + o_M(1)) L,
    mean_a e(±a/Q) D(a)² = o_M(1),
    mean_a e(a/Q) |D(a)|² = (λ−1) S ∫g_M² + o_M(1).                (12)

Consequently the signed trace with both labels even and primitive of
conductor 2Q and their quotient primitive of conductor Q is

    (λ−1) (S/2) ∫g_M² + o_M(1).

Indeed the conjugacy and reflected identities give the factor 1/2.
Apply the two truncation estimates from (10) using the stated sup bound.
The examples have the same leading energy and opposite nonzero biases.

## Construction and verification

On the units of W put p_n=C/log n. Distinct admissible pairs {n,n+2}
in I are disjoint, since three sites in progression with step two
cover all classes mod 3. Make these pairs and the remaining singletons
independent blocks. Within a pair use marginals p_n,p_{n+2} and joint
success probability λ p_n p_{n+2}. All four probabilities are
nonnegative for large X. Nonunits have bit zero. The density of starts
of admissible pairs is

    δ = (1/2) ∏_{2<p≤H}(1−2/p),      C²δ = S_W → S.

Here S_W is the finite singular series of 2471. Complete periods modulo
W and the bounded variance of the independent blocks give the two
dyadic counts in probability. The period error O(W) is negligible
since W=X^(1/16+o(1)). For λ=0 the second count vanishes identically.

We give details of the simultaneous estimates. The supremum and total
variation of w are O_M(H^(1/4)/√X) by differentiating on I and including
both jumps. Also Σ w(n)²=∫g_M²+o_M(1) by quadrature and the growing log
window. The same estimate holds for Σ w(n)w(n+2), by translation or
the variation bound. In either sum restricting to the allowed residues
mod W multiplies the main sum by their density, with absolute error
O_M(W√H/X) by partial summation of the periodic discrepancy. Imposing
unit conditions at all additional primes of h removes weighted mass

    ≪_M (√H/X) Σ_{p|h, p>L⁸} (X√H/p+1) ≪_M L^(−6).

The estimate also holds with shifted sites and absolute weights.
These errors absorb the factors C² or CL that occur below.

By Pólya–Vinogradov and partial summation, for nonprincipal characters

    |E Zχ| = C |Σ_n w(n)χ(n)| ≪_M C L H^(−1/4) = o_M(L).

For either real component of Zχ the centered independent blocks have
size O_M(L H^(1/4)/√X) and sum of variances O_M(L). The latter follows
from the single-site bound C log n times w(n)² on W-units and the
inequality (u+v)²≤2u²+2v² within a block. Bernstein's inequality at
a sufficiently large constant times L, then a union bound over O(X²)
labels, gives the asserted maximum with probability tending to one.

Character inversion on the units, with the principal term zero, gives

    D(a)=Σ_{(n,h)=1} B_n (log n) w(n) e(an/h).

Write d(a)=E D(a). For each unit residue r modulo h, the sum of w over
r+hℤ differs from h⁻¹∫w by at most its total variation (compare each
cell with the sample in it). The constant part disappears in d(a)
since the Ramanujan sum c_h(1)=0. Additive Parseval over all frequencies
now bounds the unit mean of |d|² by

    C² h Var(w)² ≪_M C² / √H = o_M(1),

where Var denotes total variation. This deals with the product of the
means in every quadratic expression.

Write R_h(t)=mean_a e(at/h). In the signed absolute square the centered
self terms vanish since R_h(2)=0. The reverse orientation of each pair
vanishes by R_h(4)=0, again using 9|Q. The forward term has R_h(0)=1.
All different blocks have zero covariance. The exact centered contribution
to the expectation of the signed trace is therefore

    (λ−1) C² Σ_{n,n+2 units mod h} w(n) w(n+2).

By periodic averaging above it tends to (λ−1)S∫g_M². For the ordinary
energy only the self terms survive. Their sum is

    Σ_{(n,h)=1} (C log n − C²) w(n)² = L (∫g_M² + o_M(1)).

In the reflected products the remaining arguments of R_h are
2n±2, 2n+2±2 or 2n+4±2. A nonzero value requires divisibility by W
because W² divides h. These restrict n to O(1) residue classes mod W/2.
Their total contribution is O_M(L²√H (X√H/W+1)/X)=o_M(1).

Finally, each of the four quadratic statistics concentrates uniformly
in Q. In a row of its kernel the sum of absolute values of R_h over
I is at most

    (2+|I|/h) Σ_{r mod h} |R_h(r)| ≪ (2+|I|/h) 2^ω(h) = X^o(1).

The complete sum factors by CRT, with absolute sum 2 at each prime
power. Here ω counts distinct prime factors and the subpower bound
follows already from ω(h)!≤h. Changing one independent block changes
at most two rows and columns, at cost X^(−1+o(1)) per block including
the two site weights. There are X^(1+o(1)) blocks. The bounded
differences inequality applied to the real and imaginary parts at
threshold X^(−1/8) gives failure probability at most
4 exp(−X^(3/4+o(1))) for each statistic. The union over Q is harmless.

The assertions thus hold simultaneously for each fixed finite set of
M with probability tending to one. Take a slowly increasing initial
segment by diagonalization, enforcing convergence for its first j
tests to within 1/j once X is sufficiently large for those tests.
This yields a deterministic choice at each X. No random samples or
numerical residue experiments are required.

## Lean scope

[ParetoTernaryTrace](Analysis/ParetoTernaryTrace.lean) proves
`fiber_zero` for characters nontrivial on a specified order-three
generator. Its `phase_square`, `loss`, `half`, `sharp` and `half_sum`
give the finite inequality, equality example and exact squared loss.
In detail, for x+y+z=0, ξ=ω or its conjugate, and
A=|x|²+ξ|y|²+conjugate(ξ)|z|², the identity is

    (|x|²+|y|²+|z|²)² − 4|A|² = 12 (Re(x)Im(y)−Im(x)Re(y))².

In particular the real case above saturates the bound. Theorems
`cov_trace` and `cov_forward` compute the finite covariance sum for any
symmetric kernel supported at separations 0 and 2, retaining the
boundary indicator, then using R(0)=1 and R(2)=R(4)=0. The application
to the modulus fibers, the probabilistic construction, concentration,
conductor truncations and analytic limits are paper arguments.

## Interpretation

The array can vary with X. It does not supply zeros of any L-function
or the Euler product and explicit formula across scales. In particular
the obstruction does not refute the requested implication under RH,
GRH and simplicity. It identifies a specific gap in trying to deduce
the desired cancellation from separate character bounds, the conductor
restrictions, reflection, positivity and the leading diagonal energy.

Inputs include [Pólya–Vinogradov for arbitrary nonprincipal characters](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf),
Bernstein's inequality for independent bounded variables, and
[the bounded differences inequality](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec18-23.pdf).
