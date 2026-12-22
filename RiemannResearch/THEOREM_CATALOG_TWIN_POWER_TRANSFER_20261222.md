# Proper powers and detection of a single twin pair

[Lean source](Analysis/TwinPowerTransfer.lean) in
`RiemannResearch.Analysis.TwinPowerTransfer`. This entry covers the
proper-power paragraph and the finite Gram comparison from the
[22 December fixed-shift note](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#entry-fixed-shift-positive-gram-diagonal-obstruction-20261222).

## Established estimates

The interval is $I_X=(X,2X]$ for integer $X$. Every partner $n+2$ is
retained, up to and including $2X+2$. Put
$$
R_X=\sum_{n\in I_X}\Lambda(n)\Lambda(n+2),\qquad
P_X=\sum_{\substack{n\in I_X\\ n,n+2\text{ prime}}}\log n\log(n+2).
$$
`proper_iff` identifies exactly the powers $p^k$ with $k\ge2$.
`leakage_exact` counts a row only once when both endpoints are proper powers.
Using the repository's [pair estimate](Analysis/LogarithmicPrimePairSieve.lean)
and the Chebyshev bound for $\psi-\theta$, `leakage_bound` proves
$$
0\le R_X-P_X\le C\sqrt X\log X \qquad (X\ge4).
$$
`usual_bound`, `envelope_zero`, `leakage_zero` and `asymptotic_iff` give
the three-logarithm bound, the decay after division by $X$, and the
equivalence of convergence to any prescribed real limit.
For $u_X=\log^2 X/X$, `sharp_ratio` and `usual_ratio` prove
$$
\frac{\sqrt X\log X/X}{u_X}\to\infty,\qquad
\frac{\sqrt X\log^3 X/X}{u_X}\to\infty.
$$
These limits concern the majorants. They give no lower bound on $R_X-P_X$.

## Exact finite correction

Write $[a,b]=X^{-1}\sum_{n\in I_X}a(n)b(n+2)$ and
$J(n)=\log X\,\Lambda(n)/\log n$. At $n=p^k$ the value is
$\log X/k$ by `scaledLambda_pow`. The row $(7,9)$ contributes $u_X/2$
before masking and zero afterward by `square_row`.
Let $H$ be $J$ restricted to proper prime powers. Then `mask_exact`
gives $w=J-H=\log X\,1_{\mathbb P}$. The uncentered difference
$[J,J]-[w,w]$ lies in $[0,(R_X-P_X)/X]$ and tends to zero by
`scaled_leakage` and `scaled_limit`.

For any real comparison sequence $g$, put $F=J-g$. The signed correction
is $E=[H,F]+[F,H]-[H,H]$. In particular, deleting a jump leaves the
background $-g$ at that site. The identity `corrected_residual` reads
$$
[F,F]-E=[w-g,w-g].
$$
The overlap term prevents double subtraction.
For $D_\pm=\frac12\sum_{n\in I_X}(F(n)\pm F(n+2))^2$,
`energy_corr` gives $(D_+-D_-)/(2X)=[F,F]$. The diagonal bound
`unitPSD_bounds` forces $ac\ge1/4$ and $a+c\ge1$ on every
nonnegative form $ax^2+xy+cy^2$. Equality is attained at $a=c=1/2$.
`gram_both_orders` exhibits both orderings of positive-form readings
for general inputs.

Combining this with [the existing centered identity](Analysis/TiltedPrimeOrdinate.lean),
`detector_exact` proves
$$
Z_X=\frac{D_+-D_-}{2X}-E+[w,g]+[g,w]-[g,g]
   = u_X\,\#\{n\in I_X:n,n+2\text{ prime}\}.
$$
There is no zero-location or prime-pair hypothesis in these identities.

## Detection and remaining question

For $X>1$, `half_test` proves that if $|z-Z_X|<u_X/2$, then
$z>u_X/2$ exactly when there is a pair. By `half_ambiguous`, equality
in the error budget permits the same observation for zero and one.
Thus exact subtraction is sufficient. Inexact subtraction also works
with adequate control of the signed remainder.

**Conditional research reduction.** `positive_iff` and `infinite_iff`
turn cofinal crossings into unbounded twin starts and conversely.
The second version needs the stated eventual accuracy for the supplied
readout. **Open.** Prove positive corrected values for arbitrarily large
$X$ without assuming a pair. Nonnegativity of both energies does not give
this comparison.

## Smoothed progression comparison under GRH

[Lean source](Analysis/TwinRieszGram.lean), namespace
`RiemannResearch.Analysis.TwinRieszGram`.

**Arithmetic assumption.** `ProgressionGRH` is the first Riesz mean estimate
for each fixed $q,a>0$ with $(q,a)=1$,
$$
\sum_{0\le i<N}(N-i)\Lambda(qi+a)
=\frac{q}{2\varphi(q)}N^2+O_{q,a}(N^{3/2}).
$$
The proof only needs $(q,a)=(3,2),(3,4)$. For the analytic provenance
see [Dudek, Grenié and Molteni, Lemma 2.1 and §3](https://arxiv.org/pdf/1606.08616).
In their character formula take $x=qN+a$ and divide by $q$ after
projecting onto the class of $a$. A fixed initial segment costs $O_{q,a}(N)$.
On GRH each zero term has magnitude $x^{3/2}/|\rho(\rho+1)|$ and the
reciprocal factors are summable with multiplicity. At fixed modulus the
imprimitive and elementary terms cost $O_q(x\log x)$. This explains the
input. Lean starts from the displayed arithmetic form and does not formalize
the Dirichlet explicit formula.

For $r_N(i)=(N-i)_+$, use $w=r_{4M}-r_{3M}-r_{2M}+r_M$ of total mass
$2M^2$, equal to $M$ for $2M\le i\le3M$. Set $u_i=\Lambda(3i+2)$,
$v_i=\Lambda(3i+4)$, $A=\sum w_i u_i$, $B=\sum w_i v_i$. Let
$P_i$ be $u_i v_i$ restricted to two prime endpoints, and put
$H=\sum w_i(u_i v_i-P_i)$. The mixed term subtracts all proper powers
exactly. Both marginals still include them.

The identity `readout_exact` is
$$
D_M=\frac{\sum_i w_i u_i(v_i-B/(2M^2))-H}{M}
     +\frac{(A+B)^2}{8M^3}
   =\frac{\sum_i w_iP_i}{M}+\frac{(A-B)^2}{8M^3}.
$$
`total_bound` gives $A,B=3M^2+O(M^{3/2})$ separately. Thus the
second term on the right is bounded by a fixed constant, by
`penalty_bound`. This retains sensitivity to one pair on the plateau.
The weight vanishes for $i\le M$. Every twin start above 3 is $3i+2$,
and for large $i$ one can take $M=\lfloor i/2\rfloor$. A single such
pair then supplies at least $\log^2 M$ by `full_pair`.

**Conditional research reduction.** `twins_iff_threshold` permits any
divergent threshold eventually at most $\log^2 M$. In particular,
`twins_iff_log` gives the equivalence
$$
\text{infinitely many twin primes}\quad\Longleftrightarrow\quad
D_M\ge\log M\text{ for arbitrarily large }M.
$$
**Open.** Establish this signed inequality independently. The assumption
on progressions controls two first moments. The centered cross term still
depends on the joint arithmetic of the two columns.
