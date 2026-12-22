# A mixed Gram test at the two sites $n-2,n$

**Status.** The finite identities and implications in
[TwinThetaGram.lean](TwinThetaGram.lean) and
[TwinThetaOrdinateGram.lean](TwinThetaOrdinateGram.lean) are unconditional. The estimates below
are paper arguments under RH and Dirichlet GRH. The required sign for the last
refinements is open. This note does not prove twin infinitude.

## 1. Reading the upper site from the CM prime sum

Use the progression and prime sum of [Compact Orbit, Alpöge and Claude](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/rh-proofs.html#rh-theta)
and [M. Rubinstein's outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf),
equations (2.1), (2.3), (9.6)–(9.7), (10.2) and (12.5).
Fix $Q=18480$, $\varphi(Q)=3840$, a prime $d\equiv9239\bmod Q$ and the
Legendre character $\chi_d$. Here $d$ stays fixed. Put

$$
w(n)=1_{n\equiv1\bmod Q}\Lambda(n)(1-\chi_d(n)),\qquad
S_d(y)=\sum_{n\le y} w(n)(1/n-1/y),\qquad H(y)=yS_d(y).
$$

For integers $n\ge2$, the two adjacent slopes of the ramp give

$$
n[H(n+1)-2H(n)+H(n-1)]=w(n).
$$

This uses the exact prime sum. Replacing it by the main term before taking
differences would discard the local information. For $p\in I_X=(X,2X]\cap
\mathbb N$, write $n=p+2$ and set

$$
u_p=1_{p\text{ prime}},\qquad
v_p=1_{n\Delta^2 H(n)>\log n}.
$$

A proper prime power $n=\ell^k$ contributes at most $2\log n/k\le\log n$.
Thus $v_p$ is exactly the indicator of a prime $n\equiv1\bmod Q$ with
$\chi_d(n)=-1$. The threshold also rejects ramified primes. With rows $u,v$,

$$
G_X=\begin{pmatrix} A&C\\ C&B_0\end{pmatrix},\qquad
A=\sum u_p^2,\quad B_0=\sum v_p^2,\quad C=\sum u_p v_p,\qquad
A B_0-\det G_X=C^2 .
$$

Here $B_0$ denotes the second diagonal entry only. A strict saving below the
product of the diagonals detects at least one restricted twin. The positive
gap on unbounded windows is sufficient for ordinary twin infinitude.
Requiring a fixed progression and a fixed inert class is stronger than the
ordinary target. No converse from ordinary twin infinitude is used.

## 2. Which part of the lift remembers the shift?

In (9.7), for each unit label $n$, the CM partner is $\tau\mapsto-n\tau$.
On the source coset $\tau\equiv1\bmod Q$ the partner runs over the whole
target coset $-n\bmod Q$. Summing a ramp in this partner alone permits a
change of variables. The residue dependence left in (9.7) is through the
class modulo $Q$. The factor $a/n$ still depends on the integer $n$.
In (9.6) the aggregate is a linear combination of single prime remainders.
The repeated lift amplifies divisibility by $m$. Comparing the two volume
bounds yields a one-sided estimate on
$R_d(y)=S_d(y)-\log(y)/\varphi(Q)-c_d$. The Gram matrix of lifted forms in
that comparison differs from $G_X$. Even a lower bound on $\det G_X$
would give an upper bound on $C^2$.

Instead, retain one common source $\tau$. Work in the ambient residues at
an auxiliary modulus $q=Q2^j>2X+2$. This choice is for the finite partner
calculation. It does not assert the existence of the outline's entire
auxiliary parameter system at this $q$. For starts $i,j\equiv-1\bmod Q$ the labels
$i+2,j+2$ are units. Outside that class the
formula still defines an ambient residue. The vectors
$e_{-(i+2)\tau},e_{-(j+2)\tau}$ are coordinate vectors with Gram determinant
$1_{i\ne j}$, since multiplication by a unit preserves equality and there
is no wraparound of the labels. Hence

$$
\sum_{i,j\in I_X} u_i v_j
    1_{-(i+2)\tau\ne-(j+2)\tau}
=\left(\sum u_i\right)\left(\sum v_j\right)-C .
$$

A strict saving of one in this exterior sum suffices. Computing two
independent full source averages before pairing them would lose this test.

### Use the actual surplus at three consecutive lift parameters

The auxiliary data of the outline vary with the input integer $t$.
Use its $a_t,A_{0,t},B_{0,t},x_{1,t}$ at each $t$ separately (the
subscript $0,t$ now refers to coset sizes). Define

$$
\rho(t)=\frac{\operatorname{rem}(t)}{a_t B_{0,t}},\qquad
F(t)=t\left(\rho(t)+\frac{\log t}{\varphi(Q)}\right).
$$

Equation (9.6) gives **exactly**

$$
F(t)=H(t)-c_dt+E(t),\qquad
E(t)=t\left(-R_d(x_{1,t})+
\frac{A_{0,t}}{B_{0,t}}R_1(x_{1,t})\right),
$$

where $R_1$ here is the unrestricted remainder in §9. In particular,
$n\Delta^2F(n)=w(n)+n\Delta^2E(n)$. There is no assumption that the
parameters or the auxiliary remainders stay constant across the three
lifts. For the outline's fixed $0<\eta<1/100$ and sufficiently large $t$,
$x_{1,t}=\lfloor\exp(t^{\eta/6})\rfloor$ and
$A_{0,t}/B_{0,t}\le\log b_t\le t^\eta+1$.
Under RH and GRH both remainders at $z$ are
$O_{Q,d}(z^{-1/2}\log^2(2z))$ by the fixed-modulus prime number theorem
with square-root error and partial summation. In detail, for the relevant
weight with partial sum $P(s)=\alpha s+D(s)$,
$S(z)=\int_1^z P(s)s^{-2}\,ds$, so the centered remainder equals
$-\int_z^\infty D(s)s^{-2}\,ds$.
Thus $E(t)=O_A(t^{-A})$ for every fixed $A>0$, and eventually
$|n\Delta^2E(n)|<\tfrac12\log n$.

At a selected prime $w(n)=2\log n$. At every other site $w(n)\le\log n$.
Consequently one can use a row formed directly from the three normalized
surpluses,

$$
v_p^{\rm lift}=1_{n\Delta^2F(n)>\frac32\log n},\qquad n=p+2.
$$

It gives the same determinant for all sufficiently large windows. The
Lean theorem **lift_gap_exact** verifies this transfer for the displayed
finite identity and local error bound as hypotheses. Their application
to the outline is on paper. The single-scale upper bound (10.2) cannot
simply be differenced here. In particular, the central value has a
negative coefficient and the error scale after the two multiplications
by a site index exceeds the threshold.

## 3. How far GRH resolves the partner coincidence

Take $q$ to be the least $Q2^j>2X+2$. For $B=Q2^b\mid q$, put

$$
C_B=\frac Bq\sum_{i,j\in I_X}u_i v_j\,1_{i+2\equiv j+2\bmod B}
   =\frac Bq\sum_{a\equiv1\bmod Q\ (a\bmod B)} U_a V_a .
$$

Here $U_a$ counts primes $p\in I_X$ with $p\equiv a-2\bmod B$,
and $V_a$ counts inert primes $n\in I_X+2$ with $n\equiv a\bmod B$.
The class restriction is automatic on the right because $v$ vanishes
elsewhere. Congruence of the two partners at a common unit source is
equivalent to the congruence in this formula. For $B<q$ the signed
refinement has the exact expression

$$
C_{2B}-C_B=\frac Bq\sum_{a\bmod B,\ a\equiv1\bmod Q}
   (U^{(2B)}_a-U^{(2B)}_{a+B})(V^{(2B)}_a-V^{(2B)}_{a+B}).
$$

This follows by expanding each product, with $0\le a<B$.
If $B2^J=q$, the Lean theorem **multiscale** gives

$$
C=C_q=C_B+\sum_{k=0}^{J-1}(C_{2^{k+1}B}-C_{2^kB}).
$$

**Paper estimate under RH and GRH.** Uniformly along sequences
$B=o(X/\log^2 X)$ in this family,

$$
C_B\sim\frac{Q}{2\varphi(Q)^2}\frac{X^2}{q\log^2 X}
       =\frac{77}{122880}\frac{X^2}{q\log^2 X}.
$$

*Proof.* First replace the two sharp windows by fixed nonnegative
$F(p/X)$ and $G(n/X)$ with $F,G\in C_c^\infty(0,\infty)$. For any
nonprincipal character $\psi$ modulo $B$ or $Bd$,

$$
\sum_{\ell\ {\rm prime}}F(\ell/X)\psi(\ell)=O_{F,d}(\sqrt X).
$$

Indeed, use the primitive character and the smooth explicit formula with
test $F(t)\log X/\log(Xt)$ on its compact support, extended by zero.
Its derivatives of every fixed order are bounded uniformly for large $X$.
On GRH each nontrivial zero gives
$O_{F,A}(\sqrt X(1+|\gamma|)^{-A})$ in the Mangoldt sum.
The unit-interval zero count $O(\log(2Bd(2+|\gamma|)))$ gives a total
$O_{F,d}(\sqrt X\log X)$, since $B\ll X$. The gamma factor obeys this
bound as well. Removing prime powers costs at most
$O_F(\sqrt X\log X)$ by direct counting. Dividing by $\log X$ proves the
claim. The omitted Euler factors have prime bases dividing $Qd$ and do
not affect the prime sum for large $X$. The principal prime sum has
leading term $X\int F/\log X$ by the prime number theorem.
See [Ian Petrow, Introduction to Analytic Number Theory, Theorem 8.9 and the
smooth prime number theorem](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf)
for the explicit formula used here.

There are $M=B/Q$ selected classes. Write $U=\sum_a U_a$, $V=\sum_a V_a$
for the selected totals with these smooth weights. Orthogonality over
**all** the units modulo $B$ gives

$$
\sum_a|U_a-U/M|^2\le
\frac1{\varphi(B)}\sum_{\psi\bmod B,\ \psi\ne1}
\left|\sum_{\ell\ {\rm prime}} F(\ell/X)\psi(\ell)\right|^2\ll_{F,d} X .
$$

Indeed, $a-2$ runs over distinct units since $B$ has the same prime
divisors as $Q$. Restrict the full sum of squared deviations from its full
mean, then minimize over the constant on the selected classes.
For $V_a$ use $(\psi-\psi\chi_d)/2$ on primes larger than $d$.
For nonprincipal $\psi$ both terms are nonprincipal, by coprimality of
$B$ and $d$. The same variance bound holds. Centering gives the identity

$$
C_B=\frac Qq UV+
\frac Bq\sum_a (U_a-U/M)(V_a-V/M).
$$

The second term is $O_{F,G,d}(BX/q)$ by Cauchy–Schwarz. For the first,
the prime number theorem in the fixed progressions modulo $Qd$ gives
$U\sim X\int F/(\varphi(Q)\log X)$ and
$V\sim X\int G/(2\varphi(Q)\log X)$ for nonzero weights. The factor
$1/2$ counts the nonsquares modulo $d$. The relative error from centering
is $O_{F,G,d}(B\log^2 X/X)$. Finally sandwich each sharp window between
fixed nonnegative smooth functions with integrals arbitrarily close to one.
For $I_X+2$ choose the majorant equal to at least one on a neighborhood of
$[1,2]$ and the minorant supported inside $(1,2)$. All products in $C_B$
are nonnegative. Let $X$ tend to infinity first, then squeeze. This proves
the sharp-window assertion.

For example $B\asymp X/\log^3 X$ leaves $J=3\log_2\log X+O(1)$
doublings. Before these refinements the count includes primes separated
by $2+kB$ for nonzero integers $k$. The GRH estimate counts these as well.
The exact remaining condition is

$$
\sum_{k=0}^{J-1}(C_{2^{k+1}B}-C_{2^kB})>-C_B
$$

on unbounded windows. Nonnegativity only supplies the weak inequality.
For example, writing $M_X=77X^2/(122880 q\log^2 X)$, a lower
bound $-(1-\delta)M_X$ for the signed sum with any fixed $0<\delta<1$
on unbounded windows would suffice. The variance argument reaches the scale of that
main term when $B$ is of order $X/\log^2 X$.

## 4. Why the smoothed lift bound alone cannot force a twin

Here is a test of the information lost when retaining only the scalar
bound for $R_d$. It is a comparison with nonnegative model weights, not a
claim about another von Mangoldt function.

For every sufficiently large $n$ with $w(n)>0$ and $n-2$ prime, choose
$m_-<n<m_+$ to be the neighboring solutions of

$$
m\equiv n\bmod Qd,\qquad m\equiv2\bmod 13 .
$$

The modulus $13$ is prime to $Qd$. The spacing is $13Qd$, and for
large $n$ the two new predecessors are composite. Redistribute this
weight to $m_+,m_-$ in proportions $\alpha,\beta\ge0$ satisfying

$$
\alpha+\beta=1,\qquad \alpha/m_++\beta/m_-=1/n.
$$

Keep all other weights. The resulting sequence $\widetilde w$ is
nonnegative, preserves the progression and character of each mass, and
has no large positive site with prime predecessor. It need not have
prime-power support. The ramp comparison **ramp_split**, applied to
$x=1/m_+$, $z=1/n$, $y=1/m_-$ and $t=1/Y$, shows that a move contributes
zero change outside $[m_-,m_+]$ and between zero and
$w(n)(1/m_--1/m_+)$ inside. At any large $Y$ only $O_{Q,d}(1)$ terms
contribute. Consequently

$$
0\le\widetilde S_d(Y)-S_d(Y)\ll_{Q,d}\frac{\log Y}{Y^2}.
$$

Even the centering constant stays the same. A bound $R_d(Y)\le
Y^{-1/2+\epsilon}$ for every $\epsilon>0$ eventually therefore survives
these moves, by using $\epsilon/2$ first. The comparison shows why using
the scalar bound without further arithmetic information loses the overlap.
It does not exclude a mixed lift retaining additional divisibility data.

## 5. A second attempt with a signed divisor approximation

Let $U=X^{1/3}$, $M=Qd$ and set

$$
f_U(p)=\frac1{\log U}\sum_{r\mid p,\ r\le U}\mu(r)\log(U/r),
\qquad C_U^*=\sum_{p\in I_X} f_U(p)v_p .
$$

Here $p$ in the sum is an integer. The approximation is one at prime
starts. Thus **correction** specializes to

$$
C=C_U^*-\sum_{p\in I_X,\ p\ {\rm composite}} f_U(p)v_p .
$$

**Paper estimate.** Under RH and GRH,

$$
C_U^*\sim\frac{3K_M}{2\varphi(Q)}\frac{X}{\log^2 X},\qquad
K_M=\frac M{\varphi(M)}
\prod_{\ell\ {\rm prime},\ \ell\nmid M}\left(1-\frac1{(\ell-1)^2}\right)>0.
$$

Indeed, for $r\mid p$ the prime $n=p+2$ must be $2\bmod r$.
A common factor of $r$ and $Q$ is impossible, and $d\mid r$ is
excluded by $\chi_d(2)=1$ since $d\equiv7\bmod8$. For $(r,M)=1$ there
are $(d-1)/2$ allowed reduced classes modulo $Qdr$ by CRT. With
$L=\operatorname{Li}(2X+2)-\operatorname{Li}(X+2)$, character
orthogonality and the GRH prime number theorem yield

$$
C_U^*=\frac{L}{2\varphi(Q)\log U}
\sum_{r\le U,\ (r,M)=1}\frac{\mu(r)}{\varphi(r)}\log(U/r)
+O_d(U\sqrt X\log^2 X).
$$

For example, the standard nonprincipal prime character estimate in
[Leo Goldmakher, Character Sums to Smooth Moduli are Small, §2](https://web.williams.edu/Mathematics/lg5/SCS.pdf)
suffices with partial summation. For the main sum the Dirichlet series
of $1_{(r,M)=1}\mu(r)/\varphi(r)$ is $H_M(s)/\zeta(1+s)$, where

$$
H_M(s)=\prod_{\ell\mid M}(1-\ell^{-1-s})^{-1}
\prod_{\ell\nmid M}\frac{1-\ell^{-s}/(\ell-1)}{1-\ell^{-1-s}}
$$

with products over primes. Its coefficients are absolutely summable at
zero, since the absolute sum of the nonconstant coefficients in each
unrestricted factor is $1/(\ell-1)^2$. Under RH the Mertens bound
$\sum_{k\le t}\mu(k)\ll_\epsilon t^{1/2+\epsilon}$ and partial summation
give $\sum_{k\le t}\mu(k)\log(t/k)/k\to1$, using the simple zero and
derivative one of $1/\zeta(1+s)$ at zero. Convolution and dominated
convergence give $H_M(0)=K_M$. This proves the estimate. The signed
composite contribution still has to be proved strictly smaller than
$C_U^*$ on arbitrarily large windows. Discarding it would assume the
essential cancellation.

## 6. Anchored Pair Statistics and the shift in the prime row

Use [The sine kernel between primes and zero ordinates](https://anchored-gue-pair-statistics.dreamymeter1.chatgpt.site/#prime-ordinate-kernel)
and [PrimeOrdinatePhaseGram](https://github.com/Cnoack3/RiemannResearch/blob/f5dd3094de048f1c063a50a28802d44692d25b5a/RiemannResearch/Analysis/PrimeOrdinatePhaseGram.lean#L59).
Let $z_p(t)=p^{it}$, $w_{p,T}=\log p/(p\log T)$, and use the same two
physical anchors $a,b$ throughout. Repetitions of a zero need no exception.
The unit multiplier
$D_p(b)=\overline{z_{p+2}(b)}z_p(b)$ transports the phase of the upper
site to the lower one. The arithmetic value $v_p$ stays at $p+2$:

$$
\overline{z_p(a)}D_p(b)z_{p+2}(b)=z_p(b-a).
$$

Take $T=2X$ and $m_p=1_{p\in I_X}v_p$. With $g=(b-a)\log T/(2\pi)$,
define the masked, uncentered entry

$$
A_m(a,b)=\sum_{p\le T,\ p\ {\rm prime}}w_{p,T}m_p\,z_p(b-a).
$$

The full centered kernel has the exact split
$K_T(g)=e^{-\pi i g}(A_m(a,b)+A_{1-m}(a,b))$.
In particular $A_m(a,a)=\sum_{\rm hits} w_{p,T}$. The two columns
$\sqrt{w_{p,T}}z_p(a)$ and
$\sqrt{w_{p,T}}m_pD_p(b)z_{p+2}(b)$ have diagonal entries $M_T$ and
$A_m(a,a)$ and determinant $M_T A_m(a,a)-|A_m(a,b)|^2$.
At $a=b$ the deficit is exactly $A_m(a,a)^2$. Positivity of this
deficit is equivalent to positivity of the unweighted deficit in §1.

There is also an unrestricted test. Freeze $T>1$ and let $J_p$ be the
jump of the unmasked, uncentered partial Gram sum as the row cutoff
moves from $p-1$ to $p$. Then

$$
\overline{J_p}J_{p+2} =
1_{p,p+2\ {\rm prime}}\,w_{p,T}w_{p+2,T}
\exp\!\left(i(b-a)\log(1+2/p)\right)
\quad(p\ge2).
$$

Taking absolute values recovers the positive weighted contribution of
**all** twins at every pair of anchors. Varying the cutoff in the
original kernel also changes the normalization and centering, which
must first be removed. The jump here keeps both fixed.

The sine approximation cannot by itself supply a lower bound. In fact
one can delete the entire moving window $(T/2,T]$ from the unmasked
kernel and change its value by at most
$\sum_{T/2<p\le T}w_{p,T}=O(1/\log T)$ uniformly in $g$ by Mertens's
estimate. The resulting family still satisfies a sine bound of order
$(1+|g|)/\log T$, although it lacks every row in that window.
The unresolved information is in two jumps at a prescribed separation,
or equivalently for the restricted test in the signed refinements of §3.
