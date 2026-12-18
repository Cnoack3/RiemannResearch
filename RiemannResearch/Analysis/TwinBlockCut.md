# Sharp modular cuts and an actual-zero experiment

The original signed kernel and screen are in [TwinKernelExcess](TwinKernelExcess.lean).
The finite bounds here are deterministic. The actual-zero construction uses
the leading zero-count asymptotic with multiplicities. Neither argument
requires RH or simplicity. Under RH all the ordinates used below are on the
critical line. No independent lower bound for the resulting credit is known here.

## One finite optimization

Write $U=F\sqcup D$ for the allowed columns, including the forced set $F$.
Delete known composites first. Above 3 each prime is $1$ or $5$ modulo 6,
so one may also delete all other residues. Intersect $U$ with each block
$\{6j-1,6j+1\}$, $j\ge1$. Treat any unmatched site as a singleton.
Write $e(Z)$ for the number of complete blocks in $Z$ and $v(Z)=\sum_{s\in Z}v_s$.
The candidate sets have $F\subseteq Z\subseteq U$, $|Z|=n$ and $e(Z)\le m$.
Set $k=n-|F|$, $c=e(F)$, $d=m-c$, $W=v(F)$. Negative $k$ or $d$ is infeasible.

Create two lists of **labelled** gains. Equal numerical values retain their multiplicities.

| Block in the allowed set | Free list $A$ | Charged list $H$ | Already counted |
| --- | --- | --- | --- |
| Optional singleton | its score | — | — |
| Forced singleton | — | — | its score in $W$ |
| Two optional sites | larger score | smaller score | — |
| One forced site in a full block | — | remaining score | forced score in $W$ |
| Two forced sites | — | — | both scores in $W$ and one in $c$ |

Let $H_d$ consist of the largest $\min(d,|H|)$ entries of $H$.
Feasibility requires and suffices that $k\le |A|+|H_d|$. If feasible, the exact value is

$$
\Phi_m=W+\operatorname{TopSum}_k(A\sqcup H_d).
$$

Indeed, replace an isolated optional choice in a free pair by the larger
site. A feasible choice is now represented by $k$ gains with at most $d$
charges. Thus the merged list gives an upper bound. Conversely, take its
largest $k$ entries with free gains preceding charged gains at ties. Every
chosen second gain from a free pair has its first gain selected as well.
This realizes the bound. In particular a zero allowance removes the
partners of forced sites, and $k$ can be zero. Negative scores are retained.

### Prices are exact for an upper allowance

For every $t\in\mathbb R$ and $\lambda\ge0$ the dual expression is

$$
B_m(t,\lambda)=W+kt+d\lambda+
 \sum_{a\in A}(a-t)_++\sum_{h\in H}(h-t-\lambda)_+ .
$$

A free pair with scores $M\ge l$ contributes
$(M-t)_++(l-t-\lambda)_+=\max(0,M-t,M+l-2t-\lambda)$.
A singleton contributes only its own positive part when optional.
For fixed $t$, the minimum over $\lambda$ is attained at
$(H_{d+1}-t)_+$ for descending $H$, or zero if $d\ge|H|$.
Indeed, the first $|H_d|$ terms plus $d\lambda$ dominate
$\sum_{h\in H_d}(h-t)_+$ and that choice gives equality.
Now take $t$ at the $k$th largest merged score, or above all scores if
$k=0$. The result is $\min B_m=\Phi_m$. Infeasibility should be checked
first. The Lean proof constructs the charged subset and both thresholds for
the literal finite family, including all ties and empty cases.

For comparison at a common $t$, set $u_s=(v_s-t)_+$ on optional endpoints,
and assign price $\lambda$ to a forced endpoint. The rebate on a full
block is the minimum of $\lambda$ and the optional endpoint prices
(with value $\lambda$ if both are forced). Write $R$ for their sum.
Then $B_m=W+\mathrm{cutSum}(D,k,v,t)+m\lambda-R$.
For every admissible $Z$ the exact slack is

$$
 B_m-v(Z)=\sum_{s\in Z\setminus F}(t-v_s)_+
 +\left[\sum_{s\in D\setminus Z}u_s+\lambda e(Z)-R\right]
 +\lambda(m-e(Z)).
$$

The bracket is nonnegative. Each full block either pays the collision
price or omits an optional endpoint, and the blocks are disjoint.
Zero price reproduces the old forced cut. At the optimizing price the
improvement is $\sum_{i>d}(H_i-t)_+$. An arbitrary oversized price can
worsen the cut for positive budgets. Forcing extra columns also saves
$\sum_{s\ {\rm newly\ forced}}(t-v_s)_+$ relative to treating them as optional.

### Sharp count from a scalar lower bound

If $L\le v(Z)$ is certified, the best guaranteed count using just this
information is the least feasible $m$ with $\Phi_m\ge L$. For a strict
lower bound use $>L$. If no allowance passes, the inputs conflict.
Sharpness follows from attainment. A convenient equivalent test uses

$$
J(q)=W+\operatorname{TopSum}_{k-q}(A)+\operatorname{TopSum}_q(H),
\qquad
(k-|A|)_+\le q\le\min(k,|H|).
$$

Then $\Phi_m=\max_{q\le d}J(q)$ on this range. The first crossing plus
$c$ gives the same answer. The increments $H_q-A_{k-q+1}$ are nonincreasing,
so the loss relative to the unrestricted optimum is exactly

$$
\Phi_\infty-\Phi_m=\sum_{d<q\le\min(k,|H|)}(H_q-A_{k-q+1})_+ .
$$

In particular, a deficit $\Phi_\infty-L$ strictly smaller than this
loss forces more than $m$ pairs. If the loss vanishes the scalar score
cannot distinguish this budget. For $\lambda>0$ a single certificate gives
$e(Z)\ge\max(c,\lceil(L-W-\mathrm{cutSum}+R)/\lambda\rceil)$.

For **exactly** $q$ collisions the separated expression $J(q)$ can
overestimate. With one pair $(3,3)$, one singleton $100$, and two choices,
$J(1)=103$ whereas exactly one collision scores 6. For exact layers
start with $G_0(0,0)=0$ and every other state $-\infty$. For each clipped
block $B$ update

$$
G_{i+1}(j,q)=\max_{F\cap B\subseteq Y\subseteq B}
 \left(G_i(j-|Y|,q-e(Y))+v(Y)\right).
$$

Invalid states stay at $-\infty$. The partition by the last local choice
is disjoint and exhaustive, which proves the recursion by induction.
Take $\max_{q\le m}G_{\rm last}(n,q)$ to recover $\Phi_m$. This algorithm
also permits exact branch constraints that separate by block.

## Transfer to the signed kernel

Let $P$ be the primes in $W_x=(x,2x]$, $x\ge3$. Put $I=e(P)$ and
$B=\sum_{p\in P,\ p+2\notin W_x}1_{\mathbb P}(p+2)$.
The repository counts starts, so its increment is $I+B$.
At most one of the last two integers can be a prime above 3, whence
$0\le B\le1$. A missing left partner never counts as a start here.
For general windows containing 3 add $1_{\{3,5\}\subseteq P}$ to the
internal count. If necessary branch on the status of 5 and retain the
ordinary constraint on $(5,7)$. The extra pair is not a second disjoint block.

Let $K_{ps}$ be the sum of all weighted edge cosines minus
$1_{s=p+2}$, $y_p$ the raw reading, $v_s=\sum_{p\in S}K_{ps}$.
For any selected rows $S$,

$$
 \sum_{p\in S}(y_p-1_{\mathbb P}(p+2))+B_S=v(P).
$$

For the positive excess rows, the first sum is the raw cost. Thus the
corrected cap is $\Phi_m-B_S$ under $I\le m$. If $B_S$ is unknown one
may discard it or carry both possible endpoint states.
For **all** rows $S=P$, the moment is exactly $I+v(P)$.
To make a nontrivial column relaxation in that identity, force only
independently known columns and hold the row scores fixed. The sufficient
condition $\mathrm{moment}>m+\Phi_m$ forces $I>m$. The sharp one-sided
version using all exact layers is

$$
 \mathrm{moment}>\max_{0\le j\le m}\{j+G_{\rm last}(n,j)\}.
$$

The same statement follows from any certified lower bound for the moment.
With exact equality data, keep only assignments satisfying the equality.
Using the complete observed prime row set to evaluate the moment, or
choosing the weights after checking the shifted prime, can conceal the
original problem. The reductions supply no independent estimate for this moment.

### Screened rows

Let $O$ be the prime rows passing the tower screen with $y_p>0$.
Branch on $S\subseteq O$, the false positives. Each $p\in S$ excludes
$p+2$, and every $p\in O\setminus S$ forces its partner when internal.
A hit outside the right endpoint consumes a boundary hit. Force $O$ and
all these internal partners, remove forbidden sites and other residues,
and reject inconsistent branches. In particular $S$ has no two starts
at separation two. One can additionally force any known prime columns.
The actual branch has

$$
 C=\sum_{p\in S}\min(y_p,1),\quad
 L_S=\sum_{p\in S} y_p=C+\underbrace{\sum_{p\in S}(y_p-1)_+}_{Q_S}=v(P).
$$

Hence $C\le\min(\sum_{p\in S}\min(y_p,1),B_m(t,\lambda)-Q_S)$.
For $\lambda=0$ this already refines the old cardinality cap.
If every feasible branch under $I\le m$ has $L_S>\Phi_m$, then $I\ge m+1$.
The Lean predicate uses a witnessing price and threshold. One may
also reject when $-L_S>\Phi_m(-v)$, or when the exact family contains
no assignment with the observed sum. The strongest count compatible
with these observations is the minimum of $e(Z)$ over all surviving
branch assignments, adding the branch boundary hits for a start count.
For the latter count include the boundary status even when the boundary
row fails the screen. Top-score inversion alone is sharp for one scalar
lower bound. It need not be sharp for exact data.

There is a complementary **credit** test. For each branch set
$h_p=\min(y_p,1)$ on $O$. Its screened surplus is
$\sum_{p\in O\setminus S}h_p$. Subtract the boundary hits' weights
to retain the internal surplus. Under $I\le m$ this is at most the sum
of the $m$ largest internal active weights, with zero padding.
One can subtract the weights of already forced hits on both sides
and reduce the remaining allowance accordingly. Thus on a fixed
boundary branch the internal screened credit cannot exceed the maximum
over admissible $S$ of the corrected cost cap plus the corresponding
hit-weight bound. Exceeding it forces $I>m$. For the unweighted start
criterion one may simply use $C+m$ under $I+B\le m$.

### Centered energy with the full remainder

For the same $S,F,D$, take $|D|q=k$, $\sum_D(v_s-\mu)=0$, $r>0$,
$t=\mu+(1-2q)r$. The exact centered identity in the original module
and the block cut give

$$
4r[C+Q_S-W-k\mu+R-m\lambda]
 +\sum_{s\in D}(|v_s-t|-r)^2
 \le \sum_{s\in D}(v_s-\mu)^2 + 4k(1-q)r^2 .
$$

At the best price the additional term inside the bracket is the sum
of the omitted charged positive parts. The same witness works at every
scale, including $D=\varnothing$. Alternatively re-center on the merged
list $A\sqcup H_d$. For length $N>0$, mean $\bar v$ and unnormalized
centered energy $E$, Cauchy–Schwarz applied to a top-$k$ indicator
minus $k/N$ gives $\Phi_m\le W+k\bar v+\sqrt{k(N-k)E/N}$.
For the empty feasible list the value is $W$.

## A positive design using actual zeta ordinates

For every complete candidate block $(p,p+2)$ in the window choose just
those two sites. Write $u=\log p$, $v=\log(p+2)$, $\Delta=v-u$,
$T=1/\Delta$ and give the readings the common anchor $2T$.
For any fixed $0<a<b$, Riemann–von Mangoldt gives
$N(bT)-N(aT)\sim(b-a)T\log T/(2\pi)$. Thus there are actual positive
zero ordinates with $\gamma/T$ just to the right of each of
$\pi,\pi/2,2\pi$, for every sufficiently large $T$.
The repository proves the needed count normalization in
[ActualZeroCountNormalization](ActualZeroCountNormalization.lean).
See also [Hasanalizade, Shen and Wong, Counting zeros of the Riemann zeta function](https://arxiv.org/abs/2107.06506)
for a quantitative classical count estimate.

Call the three cosine values $a\in[-1,-0.9]$, $b\in[-0.1,0.1]$,
$c\in[0.9,1]$. Use the three weights

$$
 w_a=\frac{1/2+bc}{(a-b)(a-c)},\qquad
 w_b=\frac{1/2+ac}{(b-a)(b-c)},\qquad
 w_c=\frac{1/2+ab}{(c-a)(c-b)} .
$$

Their signs are positive. Interpolation gives moments $1,0,1/2$ in
degrees $0,1,2$. The diagonal phase is $\gamma\Delta$, the forward
phase is zero and the reverse phase is $2\gamma\Delta$. The weighted
matrix in the order $p,p+2$ is therefore

$$
 \begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$

The heights are at most $(2\pi+1)/\Delta=O(x)$ since
$2/(p+2)\le\Delta\le2/p$. The construction can be made before consulting
primality. The Reading mark data use before equal to the site's own
prime bit and after equal to zero. This is an admissible experiment
in the abstract interface, with freely chosen sites, anchors, and weights.
It does not establish that a prescribed experiment has those choices.

Summing the disjoint matrices gives $K_{ps}\le0$ throughout the window,
with equality for both prime endpoints. Every joint block cap at
$t=\lambda=0$ with allowed columns inside the window is nonpositive.
Actual excess and screened excess vanish. The raw cosine moment is
**exactly $I$**. With a screen passing all rows the screened credit
is also $I$. This answers the leakage question for an actual-zero design
on every sufficiently large window. Strict surplus on unbounded windows
for this design is equivalent to unbounded twins. Indeed a large twin
start $p$ lies with its partner in the window $x=p-1$, and each positive
moment supplies an internal twin. RH and optional simplicity leave this
identity unchanged.

## Strict gain for a fixed actual ordinate (paper proof)

The zero-leakage design makes even the old cut small. To see that the
modular restriction itself can matter, fix **one** positive zero ordinate
$\gamma$ and $0<\alpha<1/2$. For each complete pair $(p,r=p+2)$ use

* a two-site reading with anchor $\gamma/\pi$ and weight
  $w_r=\alpha/\cos(\gamma\log(r/p))$,
* a singleton reading at $p$ with anchor $2\gamma/\pi$ and weight $w_r$.

Both use the same ordinate and the mark convention above. For all
sufficiently large windows the weights are positive and $w_r+\alpha<1$
uniformly. The two angles are $2\pi$ and $\pi$. The combined **raw** matrix is

$$
 \begin{pmatrix}0&\alpha\\\alpha&w_r\end{pmatrix}.
$$

Take the all-pass screen (zero tower input and threshold $-1$).
Then the false-positive set $S$ is exactly the prime upper endpoints
of the complete candidate blocks. Indeed, $r+2$ is divisible by 3, and
a prime lower endpoint has positive reading only if its partner is prime.
No clipping occurs. Write $h=|S|$, $k=|P|-h$, $W=\sum_{r\in S}w_r$.
The exact cost and credit are

$$
 C=W+\alpha I,\qquad \mathrm{credit}=W+2\alpha I .
$$

On the original free columns the aggregate of the selected rows has
precisely $h$ positive scores $\alpha$, each on the lower partner of
a forced upper prime. All other free scores are zero because the
negative lag subtraction is excluded by the screen. Thus, for these
**same** observed rows and the original candidate universe,

$$
 \inf_t\mathrm{screenedJointCap}=W+\alpha\min(k,h),\qquad
 \Phi_m=W+\alpha\min(k,h,m).
$$

The outer cap $h$ is inactive since $w_r+\alpha<1$. There are enough
neutral singleton choices for every large window, even if only candidate
residues are kept, by using one site per unused block. Hence these values
are attained. In particular the saving is $\alpha(\min(k,h)-m)_+$.

This difference survives a valid, independently known upper allowance.
By the [prime number theorem in fixed progressions](https://kskedlaya.org/ant/chapter-5.html),
$k,h\sim x/(2\log x)$. For any fixed product $Q$ of primes $\ell\ge5$,
an upper endpoint of a twin cannot satisfy $r\equiv2\bmod\ell$ once
$x>Q$. The number $m_Q$ of upper primes passing this test bounds $I$.
The Chinese remainder theorem and the same fixed-modulus theorem give

$$
 m_Q/h\longrightarrow\prod_{\ell\mid Q}(1-1/(\ell-1)).
$$

Taking $Q=5$ already saves asymptotically $\alpha x/(8\log x)$.
Taking the limit in $x$ first, then enlarging the fixed prime set,
gives $I=o(h)$ by divergence of the sum of prime reciprocals. At the
actual allowance the saving is asymptotic to $\alpha x/(2\log x)$.
This compares against the original cardinality-only universe. A
separate sieve applied directly to that universe can remove some of
the same columns. No uniform prime number theorem in growing moduli is used.

For this design, an independent estimate
$\mathrm{credit}>W+2\alpha m$ would prove $I>m$. The displayed equality
shows exactly why the improved cap alone does not give that estimate.
The construction uses a repeated frequency and freely chosen sites and
weights. A prescribed design needs its own verification.

## Lean scope

* [TwinBlockCut](TwinBlockCut.lean) proves the forced-column inequality
  with the selected shortfall, the exact internal and boundary accounting,
  finite optimization and least allowance, raw and screened transfer,
  and the centered bound. The named test `internal_gt_of_screenTest`
  is conditional on the strict score test. `frequent_screenTest` is its
  conditional implication to unbounded twins.
* [TwinBlockOptimal](TwinBlockOptimal.lean) proves charged-site pruning
  and primal and dual attainment in `blockCut_exact`, plus the strict
  threshold equivalence `blockCut_exclusion_iff`.
* [TwinOrdinateInterpolation](TwinOrdinateInterpolation.lean) proves the
  actual phase supply and positive interpolation. [TwinActualWindow](TwinActualWindow.lean)
  constructs the experiment in `actual_window_experiment` and proves
  `oriented_screened_zero`. The vanishing-price bound `oriented_block`
  is in the first file.
* The exact-layer dynamic program, marginal difference formula,
  refinements using exact equality data, and the separate fixed-ordinate
  comparison are paper arguments. The proof of unbounded twins remains open.
