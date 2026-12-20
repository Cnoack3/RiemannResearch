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

### Guide to the formal results

- [Square masking](TwinSquareMask.lean) and [cutoff optimization](TwinSquareMaskOptimization.lean)
  prove the basic size criterion and identify the maximizing sieve cutoff.
- [Discrete thresholds](TwinSquareMaskThreshold.lean) sharpens the uniform
  threshold to the last eligible prime and checks congruence masks.
- [Signed expansion](TwinSquareMaskExpansion.lean) and
  [outer inclusion-exclusion](TwinSquareMaskOuter.lean) give the exact
  progression identities (18) and (19).
- [Signed loss](TwinSquareMaskLoss.lean) reindexes the positive part by
  prime roots and proves the signed balance and a one-sided loss bound.
- [Parity balance](TwinSquareMaskParity.lean) proves (25) and a conditional
  transfer to eventual negativity. In particular the square mask alone
  does not give a positive lower bound. Section 11 uses published sieve
  theory and an external preprint to obtain the opposite sign for unit
  weights throughout a growing subpower range.

The external estimates, the two-sided bound (22), the CRT density
estimate and the near-cube-root analysis in section 12 are paper arguments.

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
The sixth-power choice realizes these equalities exactly with integers.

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

### Discrete endpoint for zero leakage

There is a sharper endpoint for the square mask if we only need zero
leakage. For \(M\ge 8\), write

\[
r_M=\max\{q:q \text{ prime},\ q^3\le M\}.
\]

The theorem `squareMask_cost_zero_of_prime_cubes` allows \(t=r_M\),
\(u>r_M\) and \(0<L\le\log(u/r_M)\). It works for every \(z\).
In particular, at \(M=m^6\), \(m^2\) is composite, so the endpoint gains
\(\log(m^2/r_M)\) over \(\log m\) when \(u=m^3\). This improvement
concerns leakage. The factor three in the charge bound used later relies
on the original cubic size condition.

Indeed, a charge deficit forces every prime divisor above \(t\).
A product of three primes, allowing repetitions, would exceed \(M\).
For a composite the only remaining possibilities are a square of a prime,
which is deleted, and a product of two different primes, which has
Möbius value one. This argument only uses the prime-cube condition.
It dispenses with the separate three-logarithm hypothesis.

The endpoint is sharp uniformly over **all integer partners** up to \(M\)
when \(z<r_M\). At \(n=q^3\), \(q\) prime, \(y(q^3-2)>0\) and \(z<q\),
the square mask retains the row and
\[
H_u(q^3)=(\log u-\log q)_+,\qquad
V_{y^\square}(q^3-2)>0 \iff L>\log u-\log q.
\]
This is `squareMask_cube_excess_iff`. Take \(q=r_M\). For a specific
prime window this obstruction requires
\(q^3-2\) to be a prime in the window. No frequency claim about such
primes follows. If \(z\ge r_M\), the sieve alone rules out three prime
factors, so zero leakage for the square mask holds for any \(L>0\).

For fixed \(0<\varepsilon<2/3\), \(u=\lceil M^{1/3+\varepsilon}\rceil\)
and \(L=\log(u/M^{1/3})\) give \(L\sim\varepsilon\log M\).
One may instead take \(u\) only one integer above the cube root when
the latter is integral. Then \(L>0\) still works but \(L/\log M\to0\).
The auxiliary root bound \(B\) stays at least \(\lceil\sqrt M\rceil\)
when using the exact-debit formulas, independently of \(u\).

The discrete improvement does not require choosing a smaller outer sieve.
For \(z<r_M\) and \(u\le r_M\) the same prime cube shows that no
positive \(L\) works uniformly for all integer partners. Thus choosing
\(u\) close to the threshold is possible, but it cannot cross this
boundary without further restrictions.

### Congruence alternatives

`logVote_excess_zero_of_prime_cubes` only requires zero weight at
\(n=q^2\) for primes \(q>t\). If \(t\ge2\), those roots are odd and
\(q^2\equiv1\bmod8\). Deleting \(p\equiv7\bmod8\) therefore suffices.
`modEightMask_cost_zero` verifies this and `modEightMask_loses_twin`
checks the lost pair \((71,73)\). The full square mask keeps every twin.
For \(z<t\) the mod-eight rule can also delete negative readings, so
its signed sum need not be smaller just because it keeps fewer rows.

`residueMask_cost_zero` verifies a more selective congruence rule. Delete
a row only if the partner is a square residue modulo **every** member
of a finite set of positive moduli. A single nonsquare certificate saves
the row. The following estimate for this rule is a paper argument.

Use the first \(k\) odd primes as moduli, with product \(W\). Including
zero, the number of square classes modulo a prime \(\ell\) is
\((\ell+1)/2\). By the Chinese remainder theorem the fraction of deleted
classes modulo \(W\) is
\[
\rho=\prod_{\ell\mid W}\frac{\ell+1}{2\ell}\le (2/3)^k .
\]
Consequently at most \((x+W)\rho\) integers in \((x,2x]\) are deleted.
For \(k=\lceil4\log\log x/\log(3/2)\rceil\), even Bertrand's bound on
successive primes gives \(\log W=O(k^2)=o(\log x)\).
This loses at most \(O(x/\log^4x)\) twins, with no distribution hypothesis.
For the sixth-power parameters and \(M\asymp x\), the absolute doubled
reading on any row is at most \(2(1+3\log M/\log2)\), by counting distinct
prime divisors. The congruence and square statistics therefore differ
by \(O(x/\log^3x)\). A main term of order \(x/\log^2x\) survives this
change, but the estimate cannot protect an isolated twin. The congruence
rule also changes the shifted Möbius sums, unlike the exact square mask.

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
`hits_mobius_indicator` evaluates the divisor sum by Möbius inversion.
`outerProgressions_exact` and `squareMaskedSigned_outer_expansion` give
three transforms whose difference is the finite identity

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

## 9. The signed inequality still needed under RH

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

## 10. An exact test for the remaining parity bias

Put \(T=T_y\) as in (17) and let \(G_z\) count **all** negative
Möbius signs surviving the screen, including twins, with weight \(y\).
Write \(h(n)=H_u(n)/L\). Assume (1) and \(n>\max(z,u)\) throughout
the prime window. Define
\[
R_z=
\sum_{\substack{p\in\mathcal P_x\\ E_z(n)=1,\ \mu(n)=-1}}
  y(p)(h(n)-3)_+
+\frac12\sum_{\substack{p\in\mathcal P_x\\ E_z(n)=1,\ \mu(n)=0}}
  y^\square(p)(h(n)-1).
\]
No test of partner primality occurs in \(G_z\) or \(R_z\).
The declarations `negative_composite_charge_ratio`,
`parityRemainder_nonneg` and `squareMaskedSigned_parity_balance` give
\[
\boxed{\quad A^\square+4G_z+2R_z=6T,\qquad R_z\ge0 .\quad}
\tag{25}
\]
The Lean definition takes the negative vote on the nonnegative-sign
branch of \(R_z\). At sign \(+1\) the vote vanishes identically.

Here is the proof. A twin has \(h=0\), contributes \(2y\) to
\(A^\square\), \(y\) to \(G_z\), and zero to \(R_z\). A surviving
negative-sign composite is squarefree with at least three distinct prime
factors. The sum of the three charges, with negative logarithms replaced
by zero, is at least \(3\log u-\log n\ge 3L\). Thus its doubled vote is
\(-4y-2y(h-3)\). At sign zero the negative of the doubled vote is exactly
twice the second summand of \(R_z\), nonnegative by zero leakage.
Screened rows vanish. This proves (25) including all remainders.

In terms of the negative-sign composite mass \(C_z=G_z-T\), the required
strict inequality is exactly
\[
T>2C_z+R_z.
\tag{26}
\]
In particular, when \(G_z>0\), **more than two thirds of its weight must
come from twins**. This is a necessary condition, with the remaining
penalty specified by (26). The distinct-prime semiprimes have sign \(+1\) and cancel. The negative
sign alone fails to distinguish twins from odd products of at least
three primes.

## 11. What existing estimates actually imply at small cutoffs

**Paper theorem using external inputs.** Write \(\ell=\log x\), fix
\(0<\alpha<1/2\), and take \(w=\lfloor\exp(\ell^\alpha)\rfloor\).
For \(y=1\), uniformly for \(0\le z\le w\) and every choice of the
parameters satisfying (1) and \(n>\max(z,u)\), one has
\[
 A^\square\le
 -\bigl(4e^{-\gamma}C_2+o(1)\bigr)\frac{x}{\ell^{1+\alpha}}<0
 \qquad (x\ \text{sufficiently large}),
\tag{27}
\]
where \(C_2=\prod_{q>2,\ q\ {\rm prime}}(1-1/(q-1)^2)\).
This also applies on the sixth-power windows. RH is unnecessary for
this deduction. The preprint input below is external.

1. The prime number theorem, Bombieri–Vinogradov and the fundamental
   lemma give the dyadic count
   \[
   N_{w,1}\sim\frac{x}{\ell}
     \prod_{2<q\le w,\ q\ {\rm prime}}\left(1-\frac{1}{q-1}\right)
   \sim 2e^{-\gamma}C_2\frac{x}{\ell\log w}.
   \]
   Use the sequence \(p+2\), \(x<p\le2x\), and the reduced residue
   \(-2\bmod d\) for odd squarefree \(d\). Prime 2 never divides a
   partner for large \(x\). Take sieve level \(D_{\rm sieve}=x^{1/3}\),
   so the ratio \(\log D_{\rm sieve}/\log w\) tends to infinity.
   The progression remainder is smaller than any fixed inverse
   logarithmic power times \(x\). The constant follows on dividing
   each local factor by \(1-1/q\) and using Mertens' product theorem.
   See [Tao, 254A Notes 4, Corollary 19 and the shifted-prime application](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
2. Among those survivors, the nonsquarefree partners number at most
   \(\sum_{w<j\le\sqrt{2x+2}}(x/j^2+1)=O(x/w+\sqrt x)\).
   This is negligible on the preceding scale.
3. Use [Hughes, *Two-point Chowla and multiplicative functions at shifted primes*, Corollary 10 and its proof](https://arxiv.org/pdf/2612.15815#page=4)
   at shift 2, choosing \(\eta>0\) so \(\alpha<1/2-2\eta\).
   Apply the prefix sign estimate at \(x\) and \(2x\) with the **same**
   \(w\). The signed difference is \(o(x/(\ell\log w))\), by the
   uniform relative error and upper count in that corollary.
   Only the errors are subtracted at this step. Step 1 supplied the
   dyadic main term. Therefore
   \[
   G_w\sim e^{-\gamma}C_2\,x/\ell^{1+\alpha}.
   \]
4. The classical sieve upper bound gives \(T\ll x/\ell^2\).
   Since \(G_z\ge G_w\), (25) yields (27). Equivalently, for the
   qualitative conclusion use `squareMaskedSigned_eventually_neg`
   with \(S=x/\ell^{1+\alpha}\) and \(b=e^{-\gamma}C_2\).
   Lean checks the implication with the two limits as hypotheses.
   Neither the estimates nor these limits are proved locally.

The same comparison works for weights in \([0,1]\) bounded below by a
fixed positive constant on the surviving negative-sign rows. Multiply
the leading constant of the negative upper bound by this lower bound.
An arbitrary adaptive \(y\) is outside this conclusion. For example,
selecting only rows already known to have prime partners would make
the positivity input circular.

## 12. A narrower target just below the cube root

This section is a paper deduction. It quantifies how far one can move
the screen below the cube root while keeping the total negative penalty
small at the conjectured twin scale. Use the sixth-power parameters with
\(x=(M-2)/2\), \(M=m^6\), \(0\le y\le1\), and
\(M^{1/4}<z\le M^{1/3}\). Each surviving partner has at most three
prime factors counted with multiplicity. Besides twins only triples
can affect the square-masked vote. Distinct semiprimes have zero vote
and the square mask deletes the remaining semiprimes.

Let \(C_z\) be the weight of surviving squarefree triples, and let
\(D_z\) consist of the surviving triples with a repeated prime.
All three prime factors are at most \(U=M/z^2<\sqrt M=u\).
Consequently the exact formula on the squarefree triples is
\(h(n)=3+\log(M/n)/L\). Including the repeated factors gives
\[
 A^\square
 = 2G_z-6C_z
 -\frac{2}{L}\sum_{\substack{\text{surviving squarefree}\\\text{triples}}}
        y(p)\log(M/n)
 -\sum_{p\in D_z} y(p)(h(n)-1).
\tag{28}
\]
Every sign and each multiplicity matters here. On \(D_z\) there are
at most two distinct factors, so \(1\le h(n)\le6\). The lower bound
also follows immediately from the smallest factor being at most \(t\).
Their count is \(O(M/z+\sqrt M)\) by the square-divisor union bound.
Also \(0\le\log(M/n)\le\log 2\) on these windows.

Put \(\Delta=1/3-\log z/\log M\). Uniformly in this range,
\[
 C_z\ll\frac{M}{\log^2 M}\left(\Delta+\frac{1}{\log M}\right)^2 .
\tag{29}
\]
To prove it, overcount by fixing two ordered primes \(a,b\in(z,U]\)
and summing over the last prime \(c>z\) with \(abc-2\) prime.
Write \(Y=M/(ab)\) and discard \(Y<z\). Sieve integers up to \(Y\)
by the two distinct forbidden residues \(0,2(ab)^{-1}\) modulo each
odd prime \(r\le Y^{1/20}\). These primes lie below \(z\) and cannot
divide \(ab\). Both \(c\) and the prime row \(abc-2>x\) exceed the
sieve limit. The dimension-two upper sieve with level \(Y^{1/2}\)
bounds this count by
\[
 \ll Y/\log^2 Y+\sum_{d\le Y^{1/2}}2^{\omega(d)}
 \ll Y/\log^2 Y .
\]
Indeed the local density is \(2/r\), the counting error at squarefree
\(d\) is at most \(2^{\omega(d)}\), and \(2^{\omega(d)}\le \tau(d)\).
The constants are uniform in \(a,b\). Since \(\log Y\ge\log z\),
summing costs at most a constant times
\(M(\sum_{z<q\le U,\ q\ {\rm prime}}1/q)^2/\log^2 M\).
By partial summation and \(\pi(v)\ll v/\log v\), the prime reciprocal
sum is \(O(1/\log z+\log(\log U/\log z))=O(1/\log M+\Delta)\).
This proves (29). The same fundamental lemma cited in section 11
applies here with dimension two.

In particular for \(\Delta=o(1)\), equations (28) and (29) imply
\[
 0\le 2G_z-A^\square=o(x/\log^2 x).
\tag{30}
\]
An independent lower bound \(G_z\gg x/\log^2x\) on an unbounded
subsequence would suffice. This is a strong target. It asks for the
negative-sign population after screening almost to the cube root.
For \(y=1\) it equals half the difference between the surviving
squarefree count and the surviving signed Möbius sum. At the cube
root itself \(G_t=T\). Equation (30) is an absolute error estimate
at the twin main-term scale and cannot detect isolated successes.

### Why the known estimates stop short

[Lü, Wang and Wu, Theorem 1](https://arxiv.org/html/2610.20242v2)
give cancellation over all shifted primes. [Lichtman, Theorem 1.2](https://arxiv.org/pdf/2611.28392#page=2)
gives an unsifted error \(\ll_\varepsilon\pi(x)/\ell^{1/2-\varepsilon}\).
This error scale is larger than the twin scale. The uniform sifted
range in Hughes's Corollary 10 reaches subpower cutoffs. Those are
precisely windows for which (27) gives the wrong sign at unit weights.

At a power cutoff, applying prime progression estimates to (19)
encounters moduli \(d\) and \(dq\) extending up to the window size.
Even for ordinary prime masses, [distribution improvements such as
Lichtman's](https://arxiv.org/abs/2309.08522) require specific weights
and have a limited range. A distribution theorem for the prime counts
alone does not give the signed shifted correlations. For a separate
conditional route combining two distribution assumptions, see
[Murty and Vatwani, JNT 180 (2017)](https://mrammurty-ai.github.io/TwinPrimes-Parity.pdf).

RH for the Riemann zeta function does not turn its ordinary Mertens
estimate into one on these shifted, sifted prime rows. No additional
Dirichlet, simplicity or prime-pair hypothesis is used here. The open
step is (23) on unbounded windows, or an independent lower bound as
in (30) in its narrower regime. The negative result for small cutoffs
concerns this particular signed statistic. It gives no upper
obstruction to the infinitude of twin primes.
