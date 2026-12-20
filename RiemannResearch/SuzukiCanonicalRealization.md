# Suzuki's canonical realization of `TerminalRay` under RH

## Conclusion and scope

Assume the Riemann hypothesis, without assuming that any nontrivial zero is simple. Let

\[
b=\xi(1/2)>0,\qquad Y=e^T>0,
\]

and use Suzuki's determinant-normalized canonical coefficient \(\gamma(a)\) and complementary entire functions \(C_a,D_a\). The required real ray is

\[
\boxed{c_T(a)=\frac{C_a(i e^T)}{b},\qquad
d_T(a)=\frac{D_a(i e^T)}{i b}.}
\]

Both quotients are real. They satisfy the `TerminalRay` equations, their initial values agree with the repository's normalized xi initial data on the domain used by the collision theorem, and their terminal values are

\[
\boxed{c_T(a)\longrightarrow\operatorname{commonProduct}(e^T),
\qquad d_T(a)\longrightarrow0.}
\]

Consequently, Suzuki's construction supplies the analytic realization needed to apply `terminal_collision_floor` at the level of ordinary mathematics. The remaining independent estimate is an upper bound for

\[
W_\gamma(X)=\int_0^X\gamma(a)\exp\!\left(-4\pi e^{2a}-a\right)\,da.
\]

A sufficient target is \(W_\gamma(X)=o(\log X)\). This estimate is not established here. The finite strict comparison and the weaker epsilon formulation are given below.

## Sources and verification status

The baseline source is [commit ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49](https://github.com/Cnoack3/RiemannResearch/commit/ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49). Relevant modules at that commit are:

- [SuzukiTerminalRay.lean](https://github.com/Cnoack3/RiemannResearch/blob/ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49/RiemannResearch/Analysis/SuzukiTerminalRay.lean): the terminal-ray interface, positivity, local integrability, energy identity, reciprocal bound, and collision floor.
- [SuzukiCommonProduct.lean](https://github.com/Cnoack3/RiemannResearch/blob/ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49/RiemannResearch/Analysis/SuzukiCommonProduct.lean): the actual-zero product, labeled-copy logarithmic sum, and convergence of finite products.
- [SuzukiInitialValues.lean](https://github.com/Cnoack3/RiemannResearch/blob/ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49/RiemannResearch/Analysis/SuzukiInitialValues.lean): the real normalized xi function and its explicit estimates.
- [SuzukiProbeDensity.lean](https://github.com/Cnoack3/RiemannResearch/blob/ca143c9e1c1ea93d47369dc8bb85dd8636b5ab49/RiemannResearch/Analysis/SuzukiProbeDensity.lean): the model \(4\pi e^{2a}\) defining the weighted integral.

The external analytic source is Suzuki, [*The Source of the Riemann Xi-Function*, arXiv:2612.17242v1](https://arxiv.org/html/2612.17242v1), especially equations (1.1), (1.10), (1.12), (1.14), (1.15), Theorem 2.1, Theorem 4.4, and Section 7.2.

**Formal status (2026-12-20):** the new modules passed the focused Bazel/BuildBuddy check of `//RiemannResearch/Analysis:SuzukiCoefficientUpper`, including `SuzukiCanonicalRay` and their transitive imports. Job `job_pKPHpKoX76pabuBIzv95NtUoq8mq7NsQ` returned `succeeded`, `verified: true`, in 45.981 server seconds. [BuildBuddy receipt](https://app.buildbuddy.io/invocation/56fe44f3-b92d-4b90-ac06-fa01879d175b). Publication is gated separately by the managed full-project checkpoint. The checked implications retain the external analytic input and the independent coefficient upper estimate in their types.

Suzuki's actual canonical construction and Theorem 4.4 remain external mathematical results. They are not kernel-verified by proving a bridge whose hypotheses package their conclusions. The existing repository declarations preserve their analytic inputs as explicit hypotheses. A successful bridge check verifies the implication from those inputs, including the normalization and algebraic conversion, rather than an unconditional construction of the actual canonical family from RH.

## 1. External input and the parameter convention

The external input consists of the following statements from Suzuki's paper: under RH, the parameter interval is \([0,\infty)\); the coefficient is positive almost everywhere; the complementary functions are real entire, with \(C_a\) even and \(D_a\) odd; their dependence on \(a\) is locally absolutely continuous; and they satisfy

\[
-\partial_a\begin{pmatrix}C_a(z)\\D_a(z)\end{pmatrix}
=zJH(a)\begin{pmatrix}C_a(z)\\D_a(z)\end{pmatrix},
\quad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\quad
H(a)=\operatorname{diag}(\gamma(a)^{-1},\gamma(a)).
\]

The initial pair is \((C_0,D_0)=(A,B)\), where

\[
A(z)=\xi(1/2-iz),\qquad B(z)=i\xi'(1/2-iz).
\]

Theorem 4.4 gives \(C_a\to b p\) and \(D_a\to0\), locally uniformly on \(\mathbb C\), with

\[
p(z)=\prod_{\lambda>0}\left(1-\frac{z^2}{\lambda^2}\right)^{m_\lambda-1}.
\]

This paragraph records the external conclusions being used, rather than reproducing their proof.

Keep the determinant-normalized parameter \(a\) fixed throughout. Every spectral parameter \(Y\) uses the same function \(\gamma(a)\). A separate reparameterization for each probe would not supply the common coefficient required by `terminal_collision_floor`.

The symbols \(a\) and \(T\) have different roles: \(a\) is the canonical evolution variable, while \(T\) selects a fixed spectral parameter \(Y=e^T\). In particular, the ray equations differentiate in \(a\), not in \(T\).

## 2. Real-valuedness and the signs of the equations

Since \(C_a\) is real entire and even,

\[
\overline{C_a(iY)}=C_a(-iY)=C_a(iY).
\]

Thus \(C_a(iY)\) is real. Since \(D_a\) is real entire and odd,

\[
\overline{D_a(iY)}=D_a(-iY)=-D_a(iY),
\]

so \(D_a(iY)\) is purely imaginary. Division by \(ib\) therefore gives a real number. For a formal real-valued definition, use

\[
c_T(a)=\frac{\operatorname{Re} C_a(i e^T)}b,
\qquad
d_T(a)=\frac{\operatorname{Im} D_a(i e^T)}b.
\]

Parity and reality identify these real functions with the displayed complex quotients.

The matrix system expands to

\[
\partial_a C_a(z)=z\gamma(a)D_a(z),\qquad
\partial_a D_a(z)=-z\gamma(a)^{-1}C_a(z).
\]

Substitute \(z=iY\), \(C_a(iY)=b c_T(a)\), and \(D_a(iY)=ib d_T(a)\). The first equation becomes

\[
b c_T'=iY\gamma\,ibd_T=-Y\gamma b d_T.
\]

The second becomes

\[
ib d_T'=-iY\gamma^{-1}b c_T.
\]

After division by the nonzero constants,

\[
\boxed{c_T'=-e^T\gamma d_T,\qquad
d_T'=-\frac{e^T}{\gamma}c_T.}
\]

These identities hold almost everywhere on \((0,\infty)\), exactly as required by `TerminalRay.equations`. On each compact interval \([0,U]\), real and imaginary projections followed by division by a constant preserve absolute continuity. No everywhere differentiability or continuous representative of \(\gamma\) is needed.

For the formal bridge, the derivative conversion can be established directly from real and imaginary projections of the complex equations. This avoids requiring the parity identities inside the calculus proof; parity is used to justify the interpretation as literal quotients.

## 3. Initial normalization

Set \(s=1/2+Y\). Since \(-i(iY)=Y\),

\[
C_0(iY)=\xi(s),\qquad D_0(iY)=i\xi'(s).
\]

Hence

\[
\boxed{c_T(0)=\frac{\xi(1/2+e^T)}{b},\qquad
d_T(0)=\frac{\xi'(1/2+e^T)}{b}.}
\]

The normalizer \(b=\xi(1/2)\) is independent of \(T\). In particular, \(c_T(0)\) is not generally one. There is also no extra factor \(e^T\) in the initial value of \(d_T\): the prime in \(\xi'(s)\) differentiates with respect to \(s\).

The repository defines

\[
\operatorname{normalizedXi}(b,s)
=\frac{\exp(\operatorname{probeLogXi}(s))}{b}.
\]

For \(s>1\), `normalizedXi_formula` identifies this with

\[
\frac1b\frac{s(s-1)}2\pi^{-s/2}\Gamma(s/2)\zeta(s)
=\frac{\xi(s)}b.
\]

This is an identity on the open interval \((1,\infty)\). Its derivative there is therefore \(\xi'(s)/b\). The exact initial conditions required by the floor theorem follow:

\[
c_T(0)=\operatorname{normalizedXi}(b,e^T+1/2),
\]

\[
d_T(0)=\operatorname{deriv}(\operatorname{normalizedXi}(b,\cdot))(e^T+1/2).
\]

The identification with the repository's real logarithmic formula must retain the condition \(e^T+1/2>1\). The probes used in `terminal_collision_floor` have \(T=K+i\) with \(K\ge8\pi\), so they satisfy it automatically. The canonical ray itself can be considered for every real \(T\); the large-\(T\) restriction belongs to the initial-value calibration.

## 4. Identifying `commonProduct` without assuming simplicity

On the imaginary axis,

\[
p(iY)=\prod_{\lambda>0}
\left(1+\frac{Y^2}{\lambda^2}\right)^{m_\lambda-1}.
\]

This product retains exactly the excess multiplicity of each distinct positive ordinate. Under RH, upper-half-plane nontrivial zeros have the form \(\rho=1/2+i\lambda\). The functional equation identifies their multiplicities with the multiplicities of the corresponding positive zeros of \(A\). The prefactor relating xi and zeta is analytic and nonzero at these nontrivial zeros, so their multiplicities agree.

The repository's finite product is

\[
\operatorname{repeatedProduct}(H,Y)
=\prod_{\rho\in\operatorname{cutoff}(H)}
\left(1+\frac{Y^2}{(\Im\rho)^2}\right)^{\operatorname{zeroMult}(\rho)-1}.
\]

Thus under RH these are precisely the positive-ordinate truncations of \(p(iY)\). Counting both conjugate ordinates a second time would incorrectly square the product.

The infinite repository product is constructed through labeled copies. If a distinct zero \(\rho\) has multiplicity \(m\ge1\), then it has \(m\) labels. Each label contributes

\[
\frac{m-1}{m}\log\!\left(1+\frac{Y^2}{(\Im\rho)^2}\right).
\]

Summing its \(m\) contributions gives exactly

\[
(m-1)\log\!\left(1+\frac{Y^2}{(\Im\rho)^2}\right).
\]

This is the purpose of `copyLog`: it distributes the excess exponent among the existing multiplicity labels without adding another factor of \(m\). The definitions are

\[
\operatorname{commonProduct}(Y)
=\exp\!\left(\sum_{c\in\operatorname{PositiveCopies}}\operatorname{copyLog}(Y,c)\right).
\]

The repository already proves summability and

\[
\operatorname{repeatedProduct}(H,Y)
\longrightarrow\operatorname{commonProduct}(Y)
\quad(H\to\infty).
\]

Since the same finite products converge to \(p(iY)\), uniqueness of the limit gives

\[
\boxed{p(iY)=\operatorname{commonProduct}(Y).}
\]

Formally, the external interface exposes convergence of these actual-zero finite products, embedded in the complex numbers, to p(iY). The bridge then uses `repeated_tendsto` and uniqueness of limits. The matching of Suzuki's zero indexing and analytic multiplicities to the actual zeta-zero cutoffs remains part of that external input; it is not supplied by uniqueness of limits alone.

Every factor is at least one, so

\[
\operatorname{commonProduct}(Y)\ge1>0.
\]

In particular, the positive terminal value required by `TerminalRay.limit_pos` is available without simplicity. If a zero has multiplicity at least two, its corresponding factor survives. Replacing this limit by one would discard the information used by the collision theorem.

## 5. Both terminal limits and the complete interface

Evaluate the locally uniform limits from Theorem 4.4 at the fixed point \(iY\), and divide by the fixed nonzero normalizers:

\[
\frac{C_a(iY)}b\longrightarrow p(iY),\qquad
\frac{D_a(iY)}{ib}\longrightarrow0.
\]

Each limit is taken with the spectral value Y fixed. The finite family of probes requires no simultaneous large-a, large-Y limit and no uniform terminal rate in Y.

The product identification gives

\[
\boxed{
\operatorname{TerminalRay}\ T\
  (\operatorname{commonProduct}(e^T))\ c_T\ d_T\ \gamma.
}
\]

The fields are supplied as follows:

| `TerminalRay` field | Mathematical source of the field |
| --- | --- |
| `leftAC`, `rightAC` | Local absolute continuity of the complementary functions, followed by projection and constant normalization |
| `equations` | The imaginary-axis calculation in Section 2 and almost-everywhere positivity of the same \(\gamma\) |
| `limit_pos` | Positivity of `commonProduct` |
| `left_limit` | Theorem 4.4, fixed-point evaluation, normalization, and the product identification |
| `right_limit` | Theorem 4.4, fixed-point evaluation, and normalization |

For a finite family of probes, take \(T_i=K+i\) and choose \(c_i=c_{T_i}\), \(d_i=d_{T_i}\). All of these functions use the same determinant-normalized \(\gamma\). This supplies the `tests` hypothesis of `terminal_collision_floor` together with the initial conditions in Section 3.

The baseline declarations then derive strict positivity of both real components and local integrability of \(\gamma\) and \(\gamma^{-1}\). Those properties need not be inserted a second time as independent hypotheses of the terminal-ray realization.

## 6. Apply the collision floor with all constants retained

Fix a positive-height zero \(\rho\) contained in a finite cutoff and suppose

\[
2\le\operatorname{zeroMult}(\rho).
\]

Define

\[
\kappa_\rho
=\frac{\exp\!\left[-4\left(
\max\{0,\operatorname{xiBudget}(b)+\log((\Im\rho)^2)\}+1
\right)\right]}{20}>0.
\]

With \(K\ge8\pi\), \(N\in\mathbb N\), \(N>0\), and \(K+N\le X\), the instantiated theorem gives

\[
\boxed{
\kappa_\rho\bigl(\log(K+N)-\log K\bigr)
\le W_\gamma(X).
}
\]

In particular,

\[
W_\gamma(K+N)\ge\kappa_\rho\log\frac{K+N}{K}
\qquad(N\ge1).
\]

This is a direct-coefficient lower bound forced by any one repeated zero. It does not require a positive density of repeated zeros.

## 7. The independent upper bound

For a specified zero \(\rho\), a single finite estimate

\[
W_\gamma(K+N)<\kappa_\rho\log\frac{K+N}{K}
\quad\text{for some }N\ge1
\]

contradicts the repeated-zero hypothesis. A zero-independent sufficient condition is

\[
\boxed{\forall\varepsilon>0\ \exists N\ge1:
\quad W_\gamma(K+N)
<\varepsilon\bigl(\log(K+N)-\log K\bigr).}
\]

Apply it with \(\varepsilon=\kappa_\rho\). This formulation is convenient for Lean because the contradiction uses the finite theorem directly and does not require an asymptotic conversion lemma.

A Lean-ready definition is:

```lean
def weightedCoefficientMass (γ : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 X,
    γ t * Real.exp (-probeModel (4 * Real.pi) t - t)

def ArbitrarilySmallWeightedMass (γ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 0 < N ∧
      weightedCoefficientMass γ (K + N) <
        ε * (Real.log (K + N) - Real.log K)
```

The finite contradiction is the order-theoretic consequence of the floor and the strict upper bound. One may then combine multiplicity less than two with the positive multiplicity of a cutoff zero to obtain multiplicity one.

A vanishing liminf of the normalized mass is enough, and the more familiar target

\[
W_\gamma(X)=o(\log X)
\]

is stronger. A fixed positive-constant \(O(\log X)\) estimate does not by itself exclude all repeated zeros, because \(\kappa_\rho\) depends on the height and can be small.

For perspective, either of the following eventual almost-everywhere coefficient estimates would make \(W_\gamma(\infty)\) finite, hence would suffice:

\[
\log\gamma(t)\le(4\pi-\delta)e^{2t}+Ct+C_0,
\qquad\delta>0,
\]

or

\[
\log\gamma(t)\le4\pi e^{2t}+(1-\delta)t+C_0,
\qquad\delta>0.
\]

These are sufficient targets, not estimates proved in this note. An unspecified bound \(\log\gamma=O(e^{2t})\) would need its leading constant resolved before it could be used with this particular weight.

### A sufficient bound for the coefficient primitive

There is also a route through the primitive

\[
m(a)=\int_0^a\gamma(t)\,dt,
\qquad
w(a)=e^{-4\pi e^{2a}-a},
\qquad
q(a)=8\pi e^{2a}+1.
\]

Local integrability gives local absolute continuity of \(m\), with \(m'=\gamma\) almost everywhere and \(m(0)=0\). Since \(w'=-qw\), integration by parts gives the exact finite identity

\[
\boxed{W_\gamma(X)=m(X)w(X)+\int_0^Xq(a)m(a)w(a)\,da.}
\]

The boundary term \(m(X)w(X)\) is retained. An independent eventual estimate

\[
m(a)\le\exp\!\left((4\pi-\delta)e^{2a}+Ca+C_0\right),
\qquad\delta>0,
\]

forces that boundary term to tend to zero and makes the integral on the right converge. Hence it implies \(W_\gamma(\infty)<\infty\) without requiring a pointwise upper bound for \(\gamma\). This identity and its consequence are paper-level deductions in this note, not freshly kernel-checked declarations.

## 8. Why the reciprocal estimates and ray energy do not establish it

The reciprocal tail \(\Delta_a=\int_a^\infty\gamma(t)^{-1}\,dt\) has a strong upper bound in Suzuki's Section 7.2. Its Cauchy–Schwarz consequence concerns a lower bound for \(m_a=\int_0^a\gamma(t)\,dt\). Neither statement is an upper bound for \(W_\gamma\). Suzuki explicitly leaves the corresponding growth upper bounds unresolved near the end of Section 7.2.

The exact finite ray-energy identity is

\[
c_T(u)d_T(u)-c_T(v)d_T(v)
=Y\int_u^v\left(\gamma(t)d_T(t)^2
+\gamma(t)^{-1}c_T(t)^2\right)\,dt.
\]

It provides an upper bound for a direct-coefficient integral weighted by \(d_T^2\). To turn that into the required integral, one needs a lower comparison between \(d_T^2\) and \(\exp(-4\pi e^{2t}-t)\). The terminal statement \(d_T\to0\) contains no such rate.

An explicit abstract ray shows the limitation of this one-ray argument. For \(A>4\pi\), \(L>0\), and \(Y>0\), set

\[
d(t)=e^{-Ae^{2t}},\qquad
c(t)=L\exp\!\left(\frac{Y^2}{4A}e^{-2t}\right),
\]

\[
\gamma(t)=\frac{Yc(t)}{2A}\exp(Ae^{2t}-2t).
\]

Direct differentiation verifies \(c'=-Y\gamma d\), \(d'=-Yc/\gamma\), \(c\to L\), and \(d\to0\). Nevertheless,

\[
\gamma(t)e^{-4\pi e^{2t}-t}
=\frac{Yc(t)}{2A}\exp\!\left((A-4\pi)e^{2t}-3t\right)
\]

grows rapidly. This example does not have the prescribed xi initial data or a common canonical family for every \(Y\). Its role is narrower: positivity, one terminal ray, and the energy identity alone do not imply the independent coefficient upper bound.

## 9. What the formal result certifies

The formal development retains three distinct layers:

1. **External analytic realization.** RH supplies Suzuki's actual functions, common determinant-normalized coefficient, regularity, initial pair, and terminal convergence. This remains external until those arguments are formalized.
2. **Kernel-checked conditional bridge and reduction.** Given precisely stated analytic inputs, prove the imaginary-axis conversion, initial normalization, product-limit uniqueness, construction of `TerminalRay`, and application of `terminal_collision_floor`.
3. **Independent open estimate.** Prove the weighted upper bound for the actual coefficient, without assuming simplicity or an equivalent multiplicity conclusion. The finite comparison then rules out a repeated positive-height zero; symmetry supplies the corresponding conclusion for its conjugate.

The mathematical realization in this note closes the identification and normalization questions using Suzuki's external theorem under RH. It does not prove simplicity, and it does not turn that external theorem into a Lean theorem merely by putting its conclusions in a structure.

## Formal declarations

The implementation is split by responsibility:

- [SuzukiCanonicalRay.lean](Analysis/SuzukiCanonicalRay.lean) contains the external interface, literal quotient identities, real calculus conversion, initial normalization and terminal-ray assembly.
- [SuzukiCoefficientUpper.lean](Analysis/SuzukiCoefficientUpper.lean) contains the common-family floor and the independent upper-bound contradiction.

| Declaration | Checked conclusion |
| --- | --- |
| imaginary_product_eq | Identifies the complex limit of the same finite products with commonProduct |
| imaginary_equations | Converts the two complex ODEs to the normalized real ODEs |
| normalizedXi_deriv_of_real_formula | Differentiates the half-line normalization identity |
| ExternalSuzukiData.left_quotient, right_quotient | Identifies the real projections with the requested complex quotients |
| ExternalSuzukiData.terminalRay | Assembles every TerminalRay field from the explicit external interface |
| ExternalSuzukiData.initial_normalization, rayFamily | Supplies normalized initial data and one common coefficient for all required probes |
| family_collision_floor | Specializes terminal_collision_floor with the exact coefficient and weight |
| simple_of_weighted_lt | Excludes a repeated zero from one finite strict upper bound |
| simple_of_arbitrarilySmallWeightedMass | Gives positive-height simplicity from arbitrarily small normalized weighted mass |
| ExternalSuzukiData.simple_of_weighted_upper | Combines the canonical bridge and the independent upper input |

The external interface does not itself identify an abstract xi function with an existing formal definition at 1/2 or prove the actual zero-index matching from RH. Those are part of constructing the actual provider. No domain-specific axiom or proof placeholder is added. Standard axiom reports concern the implication with its hypotheses and do not establish the hypotheses.
