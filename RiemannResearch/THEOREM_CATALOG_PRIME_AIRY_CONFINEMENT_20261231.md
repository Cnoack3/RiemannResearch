# Prime Airy confinement, Corollary 7 and strip regularity

## Established finite and moving ranges

The definitions are `PrimeAiryGrid.height`, `grid`, and `cdf` in
`RiemannResearch.RH.Burnol.PrimeAiryGrid`. The paper is C. Noack,
*Prime phases and the Airy sheet*, 15 December 2026, equations (3), (8)
and Corollary 7. The bound uses the actual finite prime cutoff.

- [PrimeAiryMargin](RH/PrimeAiryMargin.lean) proves `height_through_cube`.
  For every s ≥ 3 and j ≤ s³, the height is at most −j^(2/3)/5.
- [PrimeAiryUniformConvergence](RH/PrimeAiryUniformConvergence.lean)
  proves `confined_initial` through s = 503 and `uniform_cdf_certified`
  simultaneously for 3 ≤ s ≤ 503 or 3 ≤ s with n ≤ s³. A single reference
  grid at center 3 on the path 5A bounds all grids satisfying `WindowMargin`.
  For a process with measurable evaluations and almost surely continuous paths,
  the probability statement requires no atom at zero for A(0). The target is
  its actual origin probability, which for the Airy₂ process is F₂(0).

## Conditional research reductions

- `uniform_iff_capacity` identifies full uniform CDF convergence with
  saturation of the normalized legal tail-mean capacity when the origin
  probability is positive. `corollary_seven_of_uniform` gives all three
  conclusions, including the original nested quantifiers in `ScaledCost`.
  `eventually_scaled_of_fixed` proves (14) eventually at each converging
  center. These directions need no cubic left-tail hypothesis.
- [PrimeAiryHeightCorrection](RH/PrimeAiryHeightCorrection.lean) transfers
  the prime-square estimate through the positive part and logarithm.
  The correction has leading coefficient 1/2 and a strictly smaller
  geometric remainder rate.
- Open locally: supply the unbounded-center arithmetic estimate. Growth
  of s with n alone cannot establish the statement at each fixed s.
  Specialization to Airy₂ also requires its law and path properties.
- `confined_iff_blocks` is a fixed-center equivalence. Confinement at
  arbitrarily large centers suffices for capacity one, hence for RH by
  the existing capacity theorem. Both `uniform_of_confinement` and
  `square_correction_of_cofinal` use this implication. The hypothesis is
  substantive. The existing RH estimates also give the converse.
- `corollary_seven_equivalences` proves that each clause is equivalent to
  full uniform convergence. The converse from clause 2 uses `CubicLeft`.
  For clause 3 the capacity is the supremum of the normalized capacities.
  These equivalences do not assert any clause outright.

## Five families in the open critical strip

Here is a mathematical deduction using published intermediate results.
The local Lean coverage is recorded separately below. Write $D=\{z:0<\Re z<1\}$
and use positive orders for zeros and negative orders for poles.

### 1. Dedekind zeta and Riemann zeta

Use [OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*](https://4unitmaths.com/erh-openai.pdf),
Lemma 3.3 and Theorems 5.5 and 5.6, with their notation.
Suppose some number field has a zeta zero in $D$ off the critical line.
Reflection puts one on the right. The lemma supplies a finite Galois
extension of the rationals and regular data with the prime excess (3.4)
for arbitrarily large **fixed** primes $q$ and all sufficiently large $X$.
Choose $q$ above the threshold in Theorem 5.6 and hold it fixed.
Choose the same functionals $H,J$ from Theorem 4.2 and Lemma 4.3 for
both estimates. The geometric construction produces an admissible tensor
family $T$ with

$$
e(T) \ge (\Delta\log q/100)A-o(A),\qquad
A=\lfloor\sqrt{\log m}\rfloor\longrightarrow\infty,\qquad \Delta>0.
$$

The arithmetic estimate, applied to this very family, gives
$\limsup e(T)\le 0$. The lower estimate instead tends to infinity.
This excludes a counterexample over **any** number field, including
non-Galois fields. Specializing to the rationals gives ordinary RH.

### 2. Finite-order Hecke characters

A finite-order character of a number field $F$ factors, by class field
theory, through a finite abelian extension $E/F$. Write $G=\mathrm{Gal}(E/F)$.
The regular representation is the sum of all characters once, so Artin
formalism and reciprocity give

$$
\zeta_E(z)=\prod_{\eta\in\widehat G} L_F(z,\eta).
$$

Hecke continuation gives holomorphy in $D$ for every factor, including the
trivial character whose pole is at 1. Thus the orders add with no negative
terms. A zero of the chosen factor in $D$ forces a zero of $\zeta_E$ there.
Step 1 gives the line assertion.

### 3. Dirichlet characters and deleted Euler factors

Take $F=\mathbb Q$ in step 2, equivalently use the cyclotomic extension
for a primitive character. If $\chi$ modulo $q$ is induced by $\chi^*$
of conductor $f$, then

$$
L(z,\chi)=L(z,\chi^*)\prod_{p\mid q,\ p\nmid f}
  (1-\chi^*(p)p^{-z}).
$$

For any $N>1$, $|u|\le 1$ and $\Re z>0$, one has
$|uN^{-z}|\le N^{-\Re z}<1$. Thus each added factor is a holomorphic
unit there. This includes principal characters induced from conductor 1
and the beta function $L(z,\chi_{-4})$. The same argument applies to any
finite omissions of Hecke or Artin factors, using prime ideal norms and
the eigenvalues of Frobenius on inertia invariants. Finite image ensures
those eigenvalues are roots of unity. The completed functional equation
takes a zero of a primitive character to $1-z$ for the dual. Conjugation
returns $1-\bar z$ for the original character. The omitted local factors
do not affect that symmetry inside $D$.

### 4. Finite-image Artin representations

For a finite Galois extension $E/F$ and a complex representation $V$ of
its group, Brauer induction writes its character as an integral sum of
characters induced from one-dimensional characters of subgroups $H_i$.
Induction of L-functions and abelian reciprocity give

$$
L_F(z,V)=\prod_i L_{E^{H_i}}(z,\eta_i)^{a_i},\qquad a_i\in\mathbb Z .
$$

Every factor is holomorphic and nonzero off the line in $D$ by step 2.
This remains true for a quotient there. Equivalently, the signed order
is $\sum_i a_i\operatorname{ord}_z L_{E^{H_i}}(\cdot,\eta_i)=0$ at each
such point. This locates both zeros and possible poles. The signs on
the line require additional work.

### 5. Why there are no Artin poles on the line

Use [OpenAI, *Artin holomorphy and positive interpolation*](https://github.com/openai/math/tree/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026),
Corollary 3.5 and Section 5. This argument uses the arithmetic inequality
there as a further input. First work over the rationals with finite Galois
group $G$. Put $s_v=1/2+iv$ and let $n_{\rho,v}$ be the signed order at
$s_v$ for an irreducible type $\rho$. On the Hilbert space with squared
norm $\sum |n_{\rho,v}|\Vert X_{\rho,v}\Vert_{HS}^2$, use the continuous form

$$
Q(X)=\tfrac12\sum_{\rho,v}n_{\rho,v}\Vert X_{\rho,v}\Vert_{HS}^2.
$$

Corollary 3.5 and Proposition 5.2 give $Q\ge 0$ on the closed cone of
the interval transforms (5.1). In the recurrence argument, separated
returns to each prescribed translate have bounded gaps. Contributions of
size comparable to $1/t$ therefore have divergent sum. Accumulating
amplitude $B$ costs $O(B)$ in the lower bound. Dividing the form by
$B^2$ makes that cost vanish. The absolute-order tail bound (2.2) gives
the required norm convergence for the interval transforms.

For a nontrivial irreducible $\tau$ of dimension $k$ and an ordinate $v$
of nonzero order, average those transforms over $G$ and $0\le t\le T$
with weight $k+\Re(e^{-ivt}\chi_\tau(g))$. It is nonnegative by unitarity.
The constant term survives only at the trivial type and frequency zero,
absent since $\zeta(1/2)\ne 0$. Character orthogonality selects $\tau$
and its conjugate. Time averaging selects only $v$ and $-v$, respectively.
The limit belongs to the cone and is supported on this conjugate pair.
The coordinates are nonzero because the interval $I=(1,3/2)$ has Mellin
transform $((3/2)^w-1)/w$ nonzero for $\Re w=1/2$. At a coincident
self-conjugate pair the two contributions add. Conjugate orders agree,
so the form on this vector is a **strictly positive multiple** of
$n_{\tau,v}$. Nonnegativity excludes a pole.

Induce a general finite-image representation from $F$ to the rationals.
Induction preserves the completed L-function. Frobenius reciprocity gives
trivial multiplicity $a=\dim V^G$. The continuation and endpoint formulas
of Section 2 now give $[z(z-1)]^a\Lambda_F(z,V)$ entire and nonzero at
both endpoints. In particular the uncompleted function is entire when
$a=0$. In general its only possible pole is at 1, of order $a$ when
$a>0$. The finite omission statement in step 3 concerns the open strip.

## Local Lean scope and independent checks

- [StripEulerOmissions](Analysis/StripEulerOmissions.lean) proves the
  analytic unit bound `localLinear_unit`, preservation under finite
  deletion, inheritance from products with positive exponents and
  `brauer_off_line` for a quotient. `regular_family_with_omissions`
  takes `FieldLines`, a continued Dedekind zeta, the product identity
  and strip analyticity as inputs. It does not construct the class field,
  prove the tensor estimates or prove Artin holomorphy.
- [OpenAIConductors](Analysis/OpenAIConductors.lean) already proves the
  conductor transfer for actual Dirichlet L-functions and the implication
  from field lines to all conductors.
- The [five external targets](https://github.com/openai/math/blob/0a7d702ba75d/lean/docs/384.md)
  have a separate [verification record](https://math.mit.edu/~drew/erh/).
  [Artin holomorphy](https://math.mit.edu/~drew/alpoge-anon-claude/projects/14-l-function-zeros/index.html)
  has a separate check for the Alpöge–Anonymous–Claude proof. These
  projects use Lean 4.34.1. Their proofs are not imported into this
  checkout's Bazel build.

### Open inputs in the local project

- **Open** — prove confinement at arbitrarily large centers or supply a
  checked provider for the all-center prime bound.
- **Open** — instantiate the Airy₂ process with the stated measurability,
  continuity, origin CDF, positivity, absence of an atom and cubic tail.
- **Open** — link a proof of the number-field zero theorem into this
  build and supply the actual Hecke and Artin continuations, factorization
  identities and the separate Artin holomorphy theorem.
