# A reversible test on consecutive zeta ordinates

Source — the user's reversible tuple proposal, applied to the prime-shift
operators in this repository. The results below concern exact detection
and a conditional reduction. Infinitely many detections remain open.

## Which data enter the test?

Take an integer $X$ and start with the known primes

$$
A_X=\{X<p\le 2X:p\equiv 5\pmod 6\}.
$$

Every twin start above 3 belongs to this residue class. Set
$H=X\log^2 X$. Order all positive ordinates through $2H$ with multiplicity,
indexing the copies starting at zero. Keep the indices $s$ with
$H<\gamma_i\le 2H$. Given an integer $k\ge 1$, keep two indices in the
same tuple when $\lfloor i/k\rfloor=\lfloor j/k\rfloor$. A boundary tuple
uses only its retained indices. On $s$ define

$$
K_{ij}=\frac{\mathbf 1_{\{j\in B_i\}}}{|B_i|},\qquad
B_i=\{j\in s:\lfloor j/k\rfloor=\lfloor i/k\rfloor\}.
$$

This is a symmetric stochastic projection. Detailed balance holds for the
uniform measure. Changing every ordinate to its negative leaves both
cosines unchanged. These are two separate symmetries. Neither asserts
a stochastic law for the zeros.

For $p\in A_X$ form the real statistic

$$
\mathcal R_X^{(k)}(p)=-\frac{4\pi\sqrt p}{H\log p}
\sum_{i,j\in s}K_{ij}\cos(\gamma_i\log p)\cos(2\gamma_j/p).
$$

The statistic uses no prime test at $p+2$. The coordinates $\gamma_i$
are zero ordinates. The prime powers occur as frequencies through the
von Mangoldt function.

## Uniform recovery

Write $L=\log X$, $s(n)=\Lambda(n)/\log n$ for $n>1$, and
$a>0$ for the constant in [signal_bound](PrimeShiftOrdinateSpacing.lean).
Under RH, simultaneously for all anchors and $1\le k\le\sqrt X$,
for all sufficiently large $X$,

$$
\begin{aligned}
|\mathcal R_X^{(k)}(p)-s(p+2)|
&\le \frac{8\pi}{L}
+2\left(\frac{128\pi L^2}{\sqrt X}+\frac{24a}{L}+\frac{12}{X}\right)
+\frac{2\log 3}{L}=o(1).
\end{aligned}
$$

Here is how the estimate is assembled.

1. **Move the slow phase only.** Each tuple contributes at most its
   cardinality times its span to $\sum_{ij}K_{ij}|\gamma_j-\gamma_i|$.
   The spans have disjoint interiors, so the total is at most $kH$.
   The cosine is 1-Lipschitz. Replacing $\gamma_j$ by $\gamma_i$ in
   the second factor costs at most $8\pi k/(\sqrt p\log p)$. This
   controls the full average without a maximum-gap bound or simplicity.
2. **Keep both signs.** With $c_H(p)=-2\pi\sqrt p/(H\log p)$,
   the diagonal statistic equals
   $c_H(p)\sum_{i\in s}\{\cos(\gamma_i(\log p+2/p))+
   \cos(\gamma_i(\log p-2/p))\}$.
   For $n=p\pm 2$, the frequency error is at most $8/p^2$ by
   $\log t\le t-1$ in both directions. Each cosine changes by at
   most $16H/p^2$. The eventual count bound
   $|s|\le N(2H)\le 4XL^3$ gives $128\pi L^2/\sqrt X$ per sign.
3. **Normalize the integer frequencies.** The exact wave at $n$ with
   scale $c_H(n)$ is twice the real part of the normalized prefix
   signal at $2H$ minus the real part at $H$. Apply the RH bound to
   both prefixes with ambient size $3X$. Since $2H\le X^2$ eventually,
   each prefix has absolute error times its height at most $6aXL$.
   The band has error at most $12a/L$. The multiplier
   $c_H(p)/c_H(n)=\sqrt{p/n}\log(n)/\log(p)$ differs from 1 by at
   most $12/p$. It is bounded by 2 for the scales under consideration.
4. **Remove the backward term.** Since $3\mid p-2$, its von Mangoldt
   weight is at most $\log 3$. This includes powers of three.
   Also $(p-2)^2\ge X$ for large $X$.

See [phase estimates](PrimeShiftReversiblePhase.lean),
[tuple travel](PrimeShiftTupleProjection.lean),
[actual band identities](PrimeShiftTupleBand.lean) and
[uniform error](PrimeShiftTupleRecovery.lean).

## The threshold and the open arithmetic step

Take the uniform error at most $1/64$. Primes have score 1 and every
other integer above 1 has score in $[0,1/2]$. A twin therefore gives at
least $63/64$, while every other anchor gives at most $33/64$.
Consequently the number of strict crossings of $3/4$ equals

$$
\Delta_X=\#\{X<p\le 2X:p,p+2\text{ prime}\}
=\operatorname{rank} C_{2X+2}-\operatorname{rank} C_{X+2}.
$$

Here $C$ is the prime compression of the commutator $[D,S^2]$.
With the convention $\pi_2(Y)=\#\{p:p+2\le Y,\ p,p+2\text{ prime}\}$,
the increment is $\pi_2(2X+2)-\pi_2(X+2)$.
The shifts by 2 keep both endpoints correct.

For a polynomial test set $V_0(t)=t^4$ and
$V_{m+1}(t)=V_m(t)^2(3-2V_m(t))$. Write
$F_{X,k,m}=\sum_{p\in A_X}V_m(\mathcal R_X^{(k)}(p))$.
With $b=\mathbf 1_{\{p+2\text{ prime}\}}$ the initial error is at most
$1/8$. The cubic has error at most $4|u-b|^2$ whenever
$|u-b|\le1/4$. Induction gives
$4|V_m-b|\le 2^{-2^m}$, whence

$$
4|F_{X,k,m}-\Delta_X|\le X2^{-2^m}.
$$

Choose any $m$ with $2^{2^m}\ge X^2$. An empty block has
$F_{X,k,m}\le 1/(4X)$, and a nonempty block has
$F_{X,k,m}\ge 1-1/(4X)$. Thus even the weak-looking strict inequality

$$
F_{X,k,m}>\frac1{4X}
$$

on arbitrarily large blocks would suffice. This lower bound is open.
A positive diagonal term after expansion does not suffice without a
bound for the signed remaining terms.

[Crossings](PrimeShiftTupleCrossing.lean) also relates existence in a
block to the GRH grid and cofinal existence to the inverse Mellin
dyadic probe. The GRH grid controls the admissible error in the
progression means. It does not supply the required hit. Changing the
tuple width anywhere in the proved range cannot create a crossing in
an empty block. See [the polynomial test](PrimeShiftTupleVote.lean).

## A fixed pair test

For $X=2^j$ use $k=2$ and $m_j=\lfloor\log_2(2j)\rfloor+1$
for $j\ge 1$. Then $2^{m_j}>2j$. Write $M_j=F_{2^j,2,m_j}$.
The absolute errors from the dyadic increments are bounded by the
summable sequence $2^{-j-2}$ for all sufficiently large $j$.
The theorem [fixed_pair_iff](PrimeShiftTupleDyadic.lean) gives, under RH,

$$
\bigl(M_j>2^{-j-2}\ \text{for arbitrarily large }j\bigr)
\quad\Longleftrightarrow\quad
\bigl(\text{infinitely many twin primes}\bigr).
$$

This eliminates the search over tuple widths. The unresolved step is
a lower bound for this specific sequence.
