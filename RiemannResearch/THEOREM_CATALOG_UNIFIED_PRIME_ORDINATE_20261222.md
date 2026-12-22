# A mixed test on prime windows and zero occurrences

**22 December 2026. Conditional research reduction.** The mathematical equivalence and fixed-window recovery results are in
[UnifiedPrimeOrdinate.lean](Analysis/UnifiedPrimeOrdinate.lean),
namespace `RiemannResearch.Analysis.UnifiedPrimeOrdinate`.
The mixed estimate is **open**, including with RH and Dirichlet GRH as inputs.
The equivalence needs neither hypothesis. Under RH the remaining conclusions
are unbounded twin primes, simplicity of every nontrivial zero and the
all-orders sine correlations. GRH has no role in the proved reduction.

## 1. Two occurrences recover a prime pair

Keep every positive zero occurrence through $T$ including analytic
multiplicity. Write $N=N(T)$, $U_T(u)=\sum_i e^{iu\gamma_i}$,
$c_n=-2\pi\sqrt n/\log n$, and $B_T(n)=c_n U_T(\log n)/T$.
As in [CalibratedTwins](Analysis/CalibratedTwins.lean), use the starts
$I_X\subset (X,2X]$ for which neither $n$ nor $n+2$ is a proper power or
divisible by a prime $q\le X$ with $q^{16}\le X$. All twins in the window
survive. Let $C_X$ count them.

A signed statistic with two different occurrence labels is
$$
 L_X(T)=\sum_{n\in I_X}\frac{c_nc_{n+2}}{T^2}
     \sum_{i\ne j} e^{i(\gamma_i\log(n+2)-\gamma_j\log n)} .
$$
For every fixed integer $X\ge2$,
$$
 L_X(T)=\sum_{n\in I_X} B_T(n+2)\overline{B_T(n)}
 -\frac1{T^2}\sum_{n\in I_X}c_nc_{n+2}U_T(\log((n+2)/n))
 \longrightarrow C_X .
$$
The second term is $o_X(1/T)$. Indeed $n\nmid n+2$ for $n>2$.
The rational FMZ theorem kills this mode after division by $T$.
The two individual integer modes recover $\Lambda(m)/\log m$,
equal to the prime indicator on the selected sites. These are two
different uses of the [fixed rational law](Analysis/FMZFixedRationalSynthesis.lean).
The deletion removes the identical label alone. Tied ordinates at different
labels remain. The exclusion of $n=2$ in this argument matters since
$4/2=2$ is resonant.

## 2. The same data with a distinguished root

For an occurrence $i$ delete its one cosine contribution. Set
$$
 r_i(n)=\Re B_T(n)-\frac{c_n}{T}\cos(\gamma_i\log n),\qquad
 S_i=\sum_{n\in I_X}r_i(n)r_i(n+2),\qquad
 w_i=\min(1,\max(0,S_i)).
$$
The signed score is formed before clipping. Its full signed error is
the sum of the two linear errors and their product, as in
CalibratedTwins.signed_error. The two formulas in sections 1 and 2 use
different deletions. Section 2 allows the two surviving labels to coincide.

For fixed $X\ge1$, $S_i\to C_X$ uniformly in the choice of the root.
In fact one can replace $\gamma_i$ by any function $y(T)$ and the
limit is unchanged. Selecting the minimizing and maximizing labels
gives $\bar w=N^{-1}\sum_iw_i\to\mathbf1_{C_X>0}$.
This fixed-window conclusion supplies no lower bound for $C_X$.

For each $k\ge0$ and $0\le f\in C_c(\mathbb R^k)$, define the rooted sum
$$
 M^w_T(f)=\frac1N\sum_{i_0,\ldots,i_k}^{\ne}
 w_{i_0} f\left(\left(\frac{\log T}{2\pi}(\gamma_{i_j}-\gamma_{i_0})
                    \right)_{j=1}^k\right).
$$
The superscript requires distinct labels. Write $M_T$ for the same sum
with unit weights. If $C_X>0$, then $\min_i w_i\to1$, so
$$
  (\min_i w_i) M_T(f) \le M^w_T(f)\le M_T(f).
$$
Convergence to any given finite value transfers in both directions.
No bound on the number of tuples at a single root is needed. This avoids
multiplying a small uniform error by an uncontrolled moment.

The target is
$$
 I(f)=\int_{\mathbb R^k} f(x)
 \det[S(x_i-x_j)]_{0\le i,j\le k}\,dx,\qquad
 x_0=0,\quad S(x)=\frac{\sin\pi x}{\pi x},\quad S(0)=1 .
$$
The Lean proposition GUE is $M_T(f)\to I(f)$ for **every** such order
and test. Signed real tests follow on paper by positive and negative
parts. See [Arias de Reyna and Rodgers, §5.1, (31)](https://arxiv.org/pdf/2311.13441)
for the sine-process correlation convention.

## 3. One sharp budget

Let $D=T\log T/(2\pi)$ and $E_T(R)=D F(T,R)-N$ for the
[triangular Fejér average](Analysis/MontgomeryFejerCertificate.lean).
For every cutoff $T>1$ and bandwidth $R>0$, the exact expression is
$$
 E_T(R)=\sum_{i\ne j}
 \frac4{4+(\gamma_i-\gamma_j)^2}
 \operatorname{sinc}^2\left(\frac{R\log T}{2}(\gamma_i-\gamma_j)\right),
 \qquad \operatorname{sinc}(x)=\sin(x)/x .
$$
The summands are nonnegative. A tied pair costs at least two ordered
terms. The high-bandwidth limit at a fixed cutoff retains exactly the
ties. The use of $N$ instead of the analytic diagonal retains copies of a
multiple zero even under RH.

**Open comparison.** For arbitrarily large integer $X$, for every fixed
probe $f$ of every order and every fixed $b>0$, for all sufficiently large
real $T$ there is $R>0$ such that
$$
 \boxed{\quad \frac12+\frac{E_T(R)}4+b\,|M^w_T(f)-I(f)|<\bar w.\quad} \tag{1}
$$
The threshold for $T$ may depend on $X,f,b$. The bandwidth may also
depend on $T$. The limit in height is a full limit, since a subsequence
of good heights alone would not give the GUE assertion here.

The upper bound $\bar w\le1$ forces $E_T(R)<2$ and a marked error
below $1/(2b)$. The lower bound $\bar w>1/2$ forces $C_X>0$ by section
2. Varying $b$ now gives all sine correlations. The absolute Fejér test
and reflection give RH and simplicity through every cutoff, including
the negative zeros by conjugation. Conversely, when these conclusions
hold and a window contains a twin, $\bar w\to1$, the marked error
vanishes and at each height $R$ can be taken large enough to make
$E_T(R)<1$. This proves the equivalence.

A single successful window forces simplicity and GUE. Unbounded windows
are needed only for twins. In particular (1) cannot be justified by using
the unmarked sine law or a uniform positive lower bound for the marks as
an intermediate assumption. Each would already supply a desired conclusion.

## 4. Quantitative paper attempt under RH

Gonek, [A Formula of Landau and Mean Values of ζ(s), Theorem 1 and
p. 93](https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf),
gives the uniform integer formula for $2\le m\le T$. Under RH dividing
$m^\rho$ by $\sqrt m$ changes it into the ordinate phase with every
copy retained. Thus at $T=X^3$ and $X<m\le2X+2$,
$$
 \left|B_T(m)-\frac{\Lambda(m)}{\log m}\right|
 \ll\frac{m\log(2T)\log\log(3T)}{T\log m}
 \ll \frac{\log\log X}{X^2}.
$$
Deleting one term adds at most $|c_m|/T$. If $\delta$ bounds the site
errors including this deletion, the signed product identity gives
$\sup_i|S_i-C_X|\le X\delta(2+\delta)$.
For section 1 use Gonek at $x=(n+2)/n$. Here $x$ stays a fixed positive
distance from the nearest prime power for large $X$ and
$\log x\asymp 1/X$. The three errors in his theorem give
$|U_T(\log x)|\ll X\log T$. Thus the entire identical-label correction is
$O(X^3\log T/(T^2\log^2 X))$. In particular
$$
 \sup_i |S_i-C_X|+|L_X(X^3)-C_X|
       \ll \frac{\log\log X}{X}.
$$
This gives a height fixed in advance for the twin-prime part. It does
not turn a subsequence at these heights into a full GUE limit.

**First independent obligation.** For unbounded $X$ prove the signed
lower bound $\Re L_X(X^3)>1/2$ directly on the two-label sum.
The estimate just obtained is two-sided, so using a positive twin
count to prove that bound would be circular. The individual integer
main terms in Gonek's formula still have to overlap at shift two.
GRH bounds for one residue class give no such overlap in this argument.

### What GRH controls in an attempt at the lower bound

Take $D_0=\sqrt X/\log^7 X$, $A=\int_X^{2X}dt/\log t$, and let
$P_d$ count primes $X<p\le2X$ with $p\equiv-2\bmod d$.
For large $X$ only odd $d$ contribute. Möbius inversion gives the exact split
$$
 \frac1A\sum_{X<p\le2X}\Lambda(p+2)
 =-\sum_{\substack{d\le D_0\\d\ {\rm odd}}}
     \frac{\mu(d)\log d}{\varphi(d)}
 -\frac1A\sum_{\substack{d\le D_0\\d\ {\rm odd}}}
     \mu(d)\log d\left(P_d-\frac{A}{\varphi(d)}\right)
 -R_X,\qquad
 R_X=\frac1A\sum_{D_0<d\le2X+2}\mu(d)\log d\,P_d.
$$
By [Ernvall-Hytönen and Palojärvi, Theorem 1](https://arxiv.org/pdf/2003.01925),
the middle term is $O(D_0\sqrt X\log^3 X/A)=o(1)$ under GRH.
The $d=1$ term vanishes. For the first term put
$$
 F(s)=\sum_{d\ {\rm odd}}\frac{\mu(d)}{\varphi(d)d^s}
 =\frac{H(s)}{\zeta(1+s)},\qquad
 H(s)=\frac1{1-2^{-1-s}}
 \prod_{p>2}\frac{1-p^{-s}/(p-1)}{1-p^{-1-s}} .
$$
Each odd local ratio differs from one by
$-p^{-s}/(p(p-1)(1-p^{-1-s}))$. Thus the coefficients of $H$ are
absolutely summable even with the weight $n^{1/4}$.
Under RH the classical [Mertens bound](https://arxiv.org/pdf/1804.08826#page=4)
$\sum_{n\le u}\mu(n)=O(u^{3/4})$ gives convergence of the series for
$1/\zeta(1+s)$ and its first derivative at zero by partial summation.
Convolving with $H$ is legitimate there since these partial sums are
bounded and the coefficients of $H$ are absolutely summable with a log
weight. Consequently the first term tends to
$F'(0)=H(0)=2C_2$ with $C_2=\prod_{p>2}(1-1/(p-1)^2)$.

This proves $R_X\le2C_2+o(1)$ by positivity. It leaves exactly the
possibility that the large divisors cancel the main term. A sufficient
improvement is $\liminf R_X<2C_2$. Indeed there are
$O(\sqrt X\log X)$ proper powers up to $2X+2$, so their weighted
contribution is $o(A)$. A fixed saving would force
$C_X\gg X/\log^2 X$ along a sequence. This is stronger than the
unboundedness required in (1). No fixed saving has been obtained.

## 5. From the anchored formulation to a random bulk center on paper

For $F\in C_c(\mathbb R^{k+1})$, take
$f(x)=\int F(s,s+x_1,\ldots,s+x_k)ds$. Put $a_T=\log T/(2\pi)$.
Changing the integration variable at the first label gives the exact relation
$$
 \frac1T\int_{\mathbb R}
 \sum_{0<\gamma_{i_0},\ldots,\gamma_{i_k}\le T}^{\ne}
 F((a_T(\gamma_{i_j}-t))_{j=0}^k)\,dt
 =\frac{N(T)}{T a_T} M_T(f).
$$
With the sine target on the right, translation invariance and
$N(T)\sim Ta_T$ give the usual unrooted sine determinant integral.
Differences of nonnegative compact tests handle real $F$. Restricting
$t$ to $[0,T]$ and including all ordinates costs $o(1)$ because the
boundary layers have length $O_F(1/a_T)$, and there are
$O_F(\log T)$ labels near either endpoint by the local zero count.
For a dyadic average subtract the $[0,T]$ integral from $[0,2T]$ and
divide by $T$. To replace $a_{2T}$ by $a_T$, the rescaled tests converge
uniformly on a common compact support. A fixed continuous compact
majorant equal to one on that support has bounded correlations by the
same convergence. This proves the dyadic random-center correlation
statement. Other process and spacing formulations are discussed in
[Arias de Reyna and Rodgers, Theorem 2](https://arxiv.org/abs/2311.13441).

## Verification ledger

| Declaration | Scope |
| --- | --- |
| `off_exact`, `contact_zero`, `offSite_split`, `off_window_limit`, `off_twins_iff` | Two-label expansion, nonresonant contact and complex fixed-window limit |
| `row_limit`, `score_limit`, `mark_limit`, `mass_limit` | Arbitrary deleted ordinate and the window mass |
| `difference`, `sandwich`, `transfer` | Exact weighted discrepancy and convergence equivalence in a successful window |
| `pass_bounds`, `window_twins`, `window_simple`, `window_GUE` | Consequences of the mixed inequality |
| `window_iff`, `unified_iff`, `under_RH` | Exact equivalences, with the open comparison explicit |

Sections 4 and 5 are paper deductions. The analytic input (1) is open.
The Lean GUE definition specifies the anchored factorial limit only.
