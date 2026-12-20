# Perfect-square masking of the signed shift-two vote

## Result and verification boundary

The square-only mask removes all positive leakage when the partner bound is at
most the cube of the logarithmic deficit threshold. In particular it works with

\[
M=m^6,\qquad t=D=m^2,\qquad u=B=m^3,\qquad L=\log m,\qquad m\ge2.
\]

It removes no genuine twin row. The finite identities and the conditional
positivity-to-twins reduction require neither RH nor simplicity. A provider of
positive signed mass on unbounded windows remains open.

Source: the user-provided argument and the exact correction in
[commit d0e5010bfb0efd54a34f72998e845408850cd3ca](https://github.com/Cnoack3/RiemannResearch/commit/d0e5010bfb0efd54a34f72998e845408850cd3ca).
The starting declarations are logVote_cost_exact, logVote_cost_truncated, and
unique_square_of_deficit in [TwinSignedRough.lean](TwinSignedRough.lean).

Formal declarations are in [TwinSquareMask.lean](TwinSquareMask.lean) and
[TwinSquareMaskExpansion.lean](TwinSquareMaskExpansion.lean), and
[TwinSquareMaskOptimization.lean](TwinSquareMaskOptimization.lean), with the reusable
deficit and pure-square classification lemmas in TwinSignedRough.
The full outer inclusion-exclusion formula, the reindexed explicit prime-root
correction, and the asymptotic square-mask error bound below are paper-level
derivations. They are not represented as kernel-checked declarations.
The exact finite progression expansion with the outer sieve retained is formalized.

## 1. Definitions and hypotheses

Write \(\mathcal P_x=\{p\text{ prime}:x<p\le2x\}\), \(n=p+2\), and

\[
H_u(n)=\sum_{\substack{q\le u\\q\ {\rm prime}\\q\mid n}}\log(u/q),
\qquad E_z(n)=\mathbf1_{\{\operatorname{hits}(z,p)=0\}}.
\]

Thus \(E_z(n)=1\) precisely when \(n\) has no prime divisor at most \(z\).
Only distinct prime divisors are charged. Put

\[
V_y(p)=\frac12 E_z(n)y(p)(1-\mu(n))
          \left(1-\frac{H_u(n)}L\right),\qquad
A_y=2\sum_{p\in\mathcal P_x}V_y(p),
\]

\[
\operatorname{cost}(V_y)=
\sum_{p\in\mathcal P_x}\max\{V_y(p)-\mathbf1_{\{n\ {\rm prime}\}},0\}.
\]

The general square-mask range is

\[
2\le t<u,\qquad n\le M\le t^3,\qquad
0<L\le\log(u/t),\qquad 0\le y(p)\le1.
\tag{1}
\]

The existing negative-composite charge hypothesis follows automatically:

\[
3\log u-\log n\ge3\log(u/t)\ge L.
\tag{2}
\]

The auxiliary correction cutoff \(B\) only needs \(M\le B^2\), and the exact
truncation can use \(D=t\). The outer sieve cutoff \(z\) is independent of \(t\).

## 2. Positive leakage is a pure prime square

A strict charge deficit forces all prime factors past the threshold:

\[
H_u(n)<L\le\log(u/t),\quad a\mid n,\quad a\ {\rm prime}
\quad\Longrightarrow\quad a>t.
\tag{3}
\]

Indeed, \(a\le t\) would give
\(H_u(n)\ge\log(u/a)\ge\log(u/t)\ge L\).
This is factorCharge_deficit_rough.

The existing positive-square argument shows that positive excess of \(V_y(p)\)
implies \(\mu(n)=0\), a prime square \(q^2\mid n\), and \(H_u(n)<L\).
The alternatives \(\mu(n)=1\) and a prime partner cannot leak.
For a squarefree composite with \(\mu(n)=-1\), the existing lower bound
\(H_u(n)\ge3\log u-\log n\ge L\) makes the vote nonpositive.

Write \(n=q^2k\). Equation (3) gives \(q>t\). If \(k>1\), its least prime factor
also exceeds \(t\), so \(k>t\). Equivalently, cofactor_of_deficit gives either
\(k\) prime with \(k>t\), or \(q\mid k\), which also implies \(k>t\). Hence

\[
n=q^2k>t^3\ge M,
\]

a contradiction. Therefore

\[
\boxed{\operatorname{excess}(V_y,p)>0
\ \Longrightarrow\ n=q^2,\quad q\ {\rm prime},\quad t<q\le B.}
\tag{4}
\]

This is logVote_excess_pure_square; it does not require primality of the
first member \(p\).

## 3. How the requested exact correction declarations combine

Let \(C(D)=\operatorname{squareDebit}(x,z,u,B,D,L,y)\). Then

\[
2L\,\operatorname{cost}(V_y)=C(B)
\tag{5}
\]

by logVote_cost_exact. Since \(M\le D^2t\) at \(D=t\), the zero-remainder clause
of logVote_cost_truncated gives

\[
2L\,\operatorname{cost}(V_y)=C(t).
\tag{6}
\]

This specialization is logVote_cost_cubic_exact.

If a correction term has \(q\le t\), its charge is at least \(L\), so its positive
payment is zero. The definition of \(C(t)\) therefore leaves only the terms with
\(q^2=n\). Consequently

\[
C(B)=C(t)=C_{\rm pure}.
\tag{7}
\]

unique_square_of_deficit ensures that a positive row is never charged to two
distinct prime-square divisors. At the cubic threshold the unique divisor is
the entire partner's square root.

For the requested parameters, a pure square with \(q\le m^3=u\) has
\(H_u(q^2)=\log(u/q)\), and therefore

\[
\boxed{
C_{\rm pure}=
\sum_{\substack{
q\ {\rm prime},\ m^2<q\le m^3\\
q^2-2\in\mathcal P_x\\
E_z(q^2)=1}}
y(q^2-2)\log(q/m^2).
}
\tag{8}
\]

The prime-row and sieve conditions in this sum must be retained.
For general maximal \(L=\log(u/t)\), the prime-root weight is
\(y(q^2-2)\min\{L,\max(\log(q/t),0)\}\).

## 4. The mask, zero cost, and preservation of twins

Define

\[
\chi_\square(n)=\mathbf1_{\{n\text{ is not a perfect square}\}},
\qquad y^\square(p)=\chi_\square(p+2)y(p).
\]

This tests being a perfect square, not being squarefree. Nonsquares with repeated
prime factors remain. The mask commutes with the log reading and the complete
vote. Equation (4) applied to \(y^\square\) now gives

\[
\boxed{\operatorname{cost}(V_{y^\square})=0.}
\tag{9}
\]

The declarations squareMask_excess_zero and squareMask_cost_zero give the
row and summed versions. sixth_power_squareMask_cost_zero verifies the
specified \(m^6,m^3,\log m\) substitution.

A prime cannot be a perfect square, so

\[
y^\square(p)=y(p)\quad\text{if }p+2\text{ is prime}.
\tag{10}
\]

Thus the mask itself removes no genuine twin and leaves its existing vote
unchanged. To identify the vote with its full base weight, also require

\[
p+2>\max(z,u).
\]

Then \(E_z=1\), \(H_u=0\), and \(\mu(p+2)=-1\), giving

\[
V_{y^\square}(p)=y(p).
\tag{11}
\]

An explicit compatible sequence of windows is

\[
x_m=(m^6-2)/2,\qquad z\le m^3.
\]

Every partner in such a window satisfies \(m^3<p+2\le m^6\) for \(m\ge2\).
These windows are unbounded and preserve the full weight of every twin in them.

## 5. Preserve the signed square correction

Write \(A^\square=A_{y^\square}\), \(A=A_y\), and

\[
J_\square=
\sum_{\substack{p\in\mathcal P_x\\E_z(n)=1\\n\ {\rm square}}}
y(p)\bigl(H_u(n)-L\bigr)_+.
\]

Because \(\mu(n)=0\) on every square partner,

\[
L(A-A^\square)=
\sum_{\substack{p\in\mathcal P_x\\E_z(n)=1\\n\ {\rm square}}}
y(p)\bigl(L-H_u(n)\bigr).
\tag{12}
\]

Decomposing each signed term into its positive and negative parts, and using
the pure-square leakage classification, yields

\[
\boxed{LA^\square=LA-C_{\rm pure}+J_\square,\qquad J_\square\ge0.}
\tag{13}
\]

In particular,

\[
A^\square\ge A-2\,\operatorname{cost}(V_y).
\tag{14}
\]

It would generally be incorrect to replace (13) by
\(LA^\square=LA-C_{\rm pure}\): the full square mask also removes negative
square readings. The exact signed subtraction (12), before positive-part
repackaging, is formalized by squareMaskedSigned_square_subtraction.

## 6. Parameter optimization

For fixed \(M,u\), the smallest integer threshold supplied by \(M\le t^3\) is

\[
t=D=\lceil M^{1/3}\rceil.
\]

Provided \(u>t\), the largest admissible normalization is

\[
L_{\max}=\log(u/t).
\tag{15}
\]

This maximizes the signed statistic pointwise for fixed \(u,z,y\): increasing
positive \(L\) increases \(1-H_u(n)/L\), and its multiplier
\(E_z(n)y^\square(p)(1-\mu(n))\) is nonnegative.

In exponent notation \(u=M^\beta,t=M^\tau,L=\lambda\log M\), the sufficient
region is

\[
\tau\ge1/3,\qquad\beta>\tau,\qquad0<\lambda\le\beta-\tau.
\]

Thus at fixed \(\beta\), the optimum in this family is
\(\tau=1/3,\lambda=\beta-1/3\).
For \(u=B=\sqrt M\), this gives \(L_{\max}=(1/6)\log M\).
The user's sixth-power choice realizes these equalities exactly with integers.

This is not a universal optimization over \(u\): changing \(u\) changes the
charged factors as well as the normalization. Different composite rows can
respond differently. The cube boundary is the limit of the universal
size-and-charge argument: if the bound is enlarged to include \(q^3\) with
\(q>t\), such nonsquare prime cubes have a positive vote at maximal \(L\) when
they survive the sieve. They are an obstruction whenever \(q^3-2\) is a prime
row. No infinitude claim for those rows is being made.

There is a stronger optimization over the outer sieve. With the cubic
hypotheses and twin partners above \(\max(u,t)\),

\[
z_1\le z_2\le t
\quad\Longrightarrow\quad A^\square(z_1)\le A^\square(z_2).
\tag{16}
\]

The cutoff monotonicity is formalized by squareMaskedSigned_mono_cutoff;
the height monotonicity by squareMaskedSigned_mono_height.
Increasing \(z\) removes only nonpositive composite terms while preserving
every twin term. At \(z=t\), a surviving \(n\le t^3\) has at most two prime factors,
counting multiplicity. Distinct semiprimes have \(\mu=1\) and vote zero; prime
squares are masked. Therefore

\[
\boxed{A^\square(t)=2T_y,\qquad
T_y=\sum_{\substack{p\in\mathcal P_x\\p+2\ {\rm prime}}}y(p).}
\tag{17}
\]

The exact indicator identity (17) is formalized by
squareMask_logVote_cube_exact and squareMaskedSigned_cube_exact.
Every natural cutoff satisfies \(A^\square(z)\le2T_y\), so \(z=t\) attains the
global maximum over the sieve cutoff, as formalized by
squareMaskedSigned_le_cube_cutoff. This maximum is exactly weighted twin
positivity, not an independent estimate for it.

## 7. Exact masked signed Möbius expansion

First retain the outer sieve in all progression sums. Define

\[
N_{z,d}=\sum_{\substack{p\in\mathcal P_x\\E_z(n)=1\\d\mid n}}y(p),
\quad
Q_{z,d}=\sum_{\substack{p\in\mathcal P_x\\E_z(n)=1\\d\mid n\\n\ {\rm square}}}y(p),
\quad
\mathcal M_{z,d}=\sum_{\substack{p\in\mathcal P_x\\E_z(n)=1\\d\mid n}}y(p)\mu(n).
\]

Since \(\chi_\square(n)\mu(n)=\mu(n)\), the mask leaves every Möbius sum unchanged.
The finite exact expansion is

\[
\boxed{
A^\square=(N_{z,1}-Q_{z,1}-\mathcal M_{z,1})
-\sum_{\substack{q\le u\\q\ {\rm prime}}}
\frac{\log(u/q)}L\,
(N_{z,q}-Q_{z,q}-\mathcal M_{z,q}).
}
\tag{18}
\]

This is squareMaskedSigned_mobius_expansion. Its terms with \(q\le z\) vanish.
The mask is present in every prime-row mass term through the exact subtraction
of \(Q_{z,d}\); none of the signed Möbius correlations is discarded.

For a fully unsieved arithmetic expansion, let \(N_d,Q_d,\mathcal M_d\) be the
same sums without \(E_z\), and \(P(z)=\prod_{q\le z,\ q\ {\rm prime}}q\).
Finite inclusion-exclusion gives the paper-level identity

\[
\boxed{
A^\square=\sum_{d\mid P(z)}\mu(d)
\left[
N_d-Q_d-\mathcal M_d
-\sum_{\substack{z<q\le u\\q\ {\rm prime}}}
\frac{\log(u/q)}L
\left(N_{dq}-Q_{dq}-\mathcal M_{dq}\right)
\right].
}
\tag{19}
\]

If the inner sum includes \(q\le z\), its modulus is
\(\operatorname{lcm}(d,q)\), not always \(dq\).
Restricting to \(q>z\) makes \((d,q)=1\).

Equivalently,

\[
A^\square=\sum_{1\le e\le M}\lambda_e
(N_e-Q_e-\mathcal M_e),
\tag{20}
\]

where \(\lambda_e=\mu(e)\) for \(e\mid P(z)\);
\(\lambda_{dq}=\mu(dq)\log(u/q)/L\) for \(d\mid P(z)\) and \(z<q\le u\)
prime; and all other coefficients are zero. The two cases are disjoint and the
second representation is unique. Only squarefree \(e\) occur.
At \(z=t=m^2,u=m^3,L=\log m\), all \(|\lambda_e|\le1\).

For squarefree \(e\), \(e\mid a^2\) if and only if \(e\mid a\), so

\[
Q_e=\sum_{\substack{2\le a\le B\\e\mid a\\a^2-2\in\mathcal P_x}}y(a^2-2),
\qquad
0\le Q_e\le\lfloor B/e\rfloor,\qquad Q_e=0\ \ (e>B).
\tag{21}
\]

This is an exact square-root description, not an assumed prime-distribution
estimate.

## 8. Size of the masking perturbation

For \(n=r^2\le M=m^6\), \(r\le B=m^3\), and

\[
H_u(r^2)\le\omega(r)\log u,\qquad
\omega(r)\le\frac{\log r}{\log2}.
\]

Since \(\log u/L=3\),

\[
\left|1-\frac{H_u(r^2)}L\right|
\le1+\frac{3\log M}{2\log2}.
\]

There are at most \(B-1\) possible roots \(r\ge2\), whence

\[
\boxed{
|A-A^\square|
\le(m^3-1)\left(1+\frac{9\log m}{\log2}\right)
=O(\sqrt M\log M)
=o(M/\log^2M).
}
\tag{22}
\]

For the canonical windows \(x_m=(m^6-2)/2\), \(M\asymp x_m\), so the error is
also \(o(x_m/\log^2x_m)\). Comparability is required for this last form.
Thus any independently proved positive main term at the twin-count scale
survives the mask. Equation (22) is a paper-level bound, not a formalized
asymptotic theorem in the accompanying files.

## 9. Independent positivity under RH: the remaining provider

With zero cost, strict \(A^\square>0\) forces a twin in the window.
twins_of_squareMasked_positive proves that frequent strict positivity implies
unbounded twin primes. Its positivity premise is explicit and unresolved.

Equation (20) isolates the required signed arithmetic inequality:

\[
\boxed{
\sum_e\lambda_e\mathcal M_e
<
\sum_e\lambda_e(N_e-Q_e)
}
\tag{23}
\]

on an unbounded family of windows for an independently specified \(y,z,u,L\).
For example, a sufficient quantitative provider would establish, on such
windows and for fixed \(\delta>\eta>0\),

\[
\sum_e\lambda_e(N_e-Q_e)\ge\delta\,x/\log^2x,\qquad
\sum_e\lambda_e\mathcal M_e\le(\delta-\eta)\,x/\log^2x.
\tag{24}
\]

These estimates are not supplied by the finite algebra. At \(z=t\), strict
positivity is exactly positivity of the weighted twin count; (17) cannot be
used as its own independent proof.

RH is permitted as an analytic hypothesis for a future provider, but no
derivation of (23) from RH is established here. In particular, a bound on the
unrestricted Mertens sum cannot simply be restricted to shifted primes,
growing sieve conditions, and the signed progression combination (23).
No logical independence theorem between RH and twins is asserted.

### External sources and their limits

The repository cites Lü, Wang and Wu,
[On the Hardy–Littlewood–Chowla Conjecture, arXiv:2610.20242v2](https://arxiv.org/html/2610.20242v2).
Theorem 1 states \(\sum_{p\le x}\mu(p+2)=o(\pi(x))\).
Even accepting that external theorem, it is an unsifted unweighted statement.
It does not supply the required simultaneous moving-progression/log-charge
estimate, and its stated error scale does not automatically give an error below
\(x/\log^2x\). No proof from that preprint is imported into Lean here.

Murty and Vatwani,
[Twin primes and the parity problem, JNT 180 (2017), 643–659](https://mrammurty-ai.github.io/TwinPrimes-Parity.pdf),
separately formulate shifted Möbius equidistribution in arithmetic progressions
and combine it with prime-distribution hypotheses. This supports keeping
ordinary shifted cancellation and the stronger progression provider distinct.

The current outcome is a zero-leakage criterion with exact signed formulas,
not a proof of its independent positivity under RH and not a proof of the
twin-prime conjecture.
