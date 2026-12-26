# Prescribed dyadic descendants of Hardy sign changes

Use one uniform height $t\in(T,2T)$ and $L_T=\log T/(2\pi)$.
For $I=(a,b]$ let $n_I$ count the zero occurrences in
$(t+a/L_T,t+b/L_T]$. Put $q(n)=(1-(-1)^n)/2$ and $p(n)=n(n-1)$.
The contour identity `signs_eq` identifies $q(n_I)$ with a sign change
of Hardy's real function between the endpoints, outside a null set for
all sufficiently large $T$. The identity counts multiplicities. In
particular no assumption about simplicity is needed for these reductions.

## Lean inventory

Namespace `RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy`.

| File | Main declarations | Status |
| --- | --- | --- |
| [PrescribedHardyDescendants](Analysis/PrescribedHardyDescendants.lean) | `prescribed_pair`, `bridge_difference`, `pair_mean`, `six_moment_lower` | Established. The lower bound uses six second factorial moments of actual zero counts at the given offsets. |
| Same module | `score_nonpos`, `score_positive`, `score_one`, `singleton_flips`, `expectedScore_le_flips` | Established at every order at least two. |
| Same module | `score_of_fixed`, `signs_of_score`, `conditionI_of_score`, `conditionI_of_fixed` | Conditional research reductions. `FixedScoreTests` and `ScoreLower` are open. `UpperSineCovers` is open in Lean. |
| [HardySignNeighborhood](Analysis/HardySignNeighborhood.lean) | `odd_child`, `shift_child`, `parent_le_nearby` | Established, including the finite height endpoint error. |
| Same module | `nearby_lower`, `dyadic_nearby_lower` | Conditional research reductions. The marginal inputs `SecondMoment a` and `SecondMoment b` are open in Lean. |
| [PrescribedLatticeGap](Analysis/PrescribedLatticeGap.lean) | `lattice_gap`, `prescribed_lattice` | Established lattice geometry and bandwidth inequality. The existence and correlation properties of the lattice process below use an external theorem. |

The input from restricted Fourier supports, the sine-process comparisons,
and the distributional interpretation below are paper arguments.
This entry does not assert a proof of GUE.

## 1. A lower bound at the specified pair, without higher moments

For $a<b\le c<d$, set $A=n_{(a,b]}, R=n_{(b,c]}, B=n_{(c,d]}$ and
$F_T(x,y)=\mathbb E_T p(n_{(x,y]})$. Then
$$
 C_T = \tfrac12[F_T(a,d)-F_T(a,c)-F_T(b,d)+F_T(b,c)]
     = \mathbb E_T[AB].
$$
This is exact, since the alternating sum of the four quadratic expressions
in $A+R+B,A+R,R+B,R$ is $2AB$. The half-open endpoints make the identity
valid for adjacent cells as well. For every pair of nonnegative integers,
$$
 0\le AB-q(A)q(B)\le p(A)+p(B).
$$
For counts at most one this is equality at zero. If only $A\ge2$, then
$AB\le A\le p(A)$. If both counts are at least two, use
$2AB\le A^2+B^2\le 2p(A)+2p(B)$. At $(2,1)$ and $(1,2)$ the individual
penalty constants are sharp. Thus for these two prescribed cells,
$$
 C_T-F_T(a,b)-F_T(c,d)
 \le \mathbb P_T(\text{both flip})\le C_T .
$$
Lean proves the deterministic sandwich, the integrated contrast identity
and the lower inequality for the actual Hardy event on dyadic cells.
There is no replacement of one interval by a translate in the identity.

On paper, the pair correlation conjecture alone would give
$F_T(x,y)\to F(y-x)$ for fixed intervals, where
$$
 F(r)=2\int_0^r(r-u)(1-S(u)^2)\,du,\qquad
 S(u)=\frac{\sin(\pi u)}{\pi u},\quad S(0)=1 .
$$
This follows by approximation of box indicators since the limiting
pair measure gives zero mass to their boundary. For equal widths $\delta$
and separation $h=c-a$, the lower bound then tends to
$$
 \tfrac12 [F(h+\delta)-2F(h)+F(h-\delta)]-2F(\delta).
$$
The bracket divided by two is the sine integral over the two cells.
Since $1-S(u)^2\le\pi^2u^2/3$, $2F(\delta)\le\pi^2\delta^4/9$.
Thus second-order convergence would suffice for the prescribed pair
limit. This step by itself gives no higher-order correlations.

## 2. A degree-preserving test for every order

Let $d=k+1\ge2$. For $d$ distinct cells with counts $n_0,\ldots,n_k$ set
$$
 H(n)=\prod_{j=0}^k n_j-
  \sum_{i=1}^k [p(n_0)+p(n_i)]\prod_{j\notin\{0,i\}} n_j .
$$
If a count vanishes, $H\le0$. A collision in a nonzero-indexed cell
makes the corresponding summand at least the first product. A collision
in cell zero has the same effect for any partner. Otherwise, if every
count is one, $H=1$. Consequently
$$
 H(n)\le\mathbf1_{\{\forall i,\ n_i=1\}}\le\prod_i q(n_i).
$$
Every subtracted expectation is an ordered factorial test at **order $d$**
with one cell repeated and another omitted. No factorial moment of order
$d+1$ is used. For distinct cells these are bounded Borel tests of the
actual physical process with boundary-null sine limits.

**FixedScoreTests.** For every order, mesh and prescribed ordered tuple
of distinct cells with product $Q$, require, for each $a>0$ satisfying
$$
 a+2k\delta^2 < D_d(y)\qquad(y\in Q),\qquad
 D_d(y)=\det[S(y_i-y_j)],
$$
that eventually in $T$, $\mathbb E_T H\ge a\delta^d$.
There is no demand for a common height threshold across grids. Lean proves
this implies `ScoreLower` by continuity of the determinant and shrinking
cell diameters, then `SignLower` and, with `UpperSineCovers`, `ConditionI`.

**Why the allowed loss is sufficient on the sine side.** The sine matrix
is the Gram matrix of unit exponential functions on $[-1/2,1/2]$.
Ordering a repeated pair first in Gram–Schmidt bounds its determinant
by $1-S(u-v)^2$. For example the representation as the characteristic
function of two independent uniforms gives $1-S(w)^2\le\pi^2 w^2/3$ by
$1-\cos x\le x^2/2$. Therefore each directed correction has expectation at
most
$$
 \delta^{d-2}\int_{I^2} \frac{\pi^2}{3}(u-v)^2\,du\,dv
 =\frac{\pi^2}{18}\delta^{d+2}.
$$
There are $2k$ corrections. Hence, under sine correlation convergence,
$$
 \lim_T \mathbb E_T H \ge \int_Q D_d(y)\,dy
   - k\frac{\pi^2}{9}\delta^{d+2}.
$$
As $\pi^2/9<2$, this proves the necessity of `FixedScoreTests` on paper.
The implication in the other direction uses the upper covers from the
[earlier one-sided comparison](https://github.com/Cnoack3/RiemannResearch/commit/b8020d04055d8366dabcabebed100a6e0c9a11af)
under RH. [Arias de Reyna and Rodgers, Theorem 2](https://arxiv.org/abs/2311.13441)
identifies the correlation target with the zeta GUE law. The open issue
is proving the signed count bound for actual zeros.

## 3. An RH bound fixing one descendant exactly

Take $\delta=2^{-m}$ for $m\ge3$, $N=7\cdot 2^{m-3}$, so $N\delta=7/8$.
Fix arbitrary offsets $a,b$, and let $I=(a,a+\delta]$, $J=(b,b+\delta]$.
Let $C$ be the event that $I$ flips and at least one $J+r\delta$ flips
for some integer $|r|<N$. The Lean definition uses odd counts, equivalent
almost surely for the finite family of endpoints. Write $P$ for simultaneous
flips in the two parents starting at $a,b$ and of length $7/8$.
For $L_T\ge1$ and $T>0$,
$$
 \mathbb E_T[q(n_{(a,a+7/8]})q(n_{(b,b+7/8]})]
 \le T^{-1}+N\mathbb P_T(C).
$$
Indeed two odd parent counts give odd children $i,j$ with
$0\le i,j<N$. Replace $t$ by $t+i\delta/L_T$. The first child becomes
the prescribed $I$ and the other becomes $J+(j-i)\delta$. Only heights
within one unit of the right endpoint can leave the averaging interval.
Translation preserves Lebesgue measure. Taking the union over the $N$
possible first children gives the estimate, irrespective of which
second children work.

The [fixed-width argument](THEOREM_CATALOG_PAIRED_HARDY_20261226.md)
uses [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123)
under RH to bound each parent factorial moment by
$(7/8)(7/18-13/(36\pi^2))+o(1)$. With the exact first intensity and
$q(n)\ge n-p(n)$, it gives $\liminf_T\mathbb P_T(P)\ge191/1440$.
Consequently
$$
 \liminf_T\mathbb P_T(C)\ge\frac{191}{1260}\delta .
$$
The declaration `dyadic_nearby_lower` numbers meshes by $m-3$.
Dividing by $\mathbb P_T(I\text{ flips})\le\mathbb E_T n_I=\delta+o(1)$
also gives a conditional probability lower bound of $191/1260$.
This selects the first child in advance. The remaining offsets satisfy
$|r|\delta\le 7/8-\delta$. The proof does not force $r=0$.

## 4. A prescribed-pair obstruction to restricted-support arguments

Let $q\ge1$ be the integer displacement of two prescribed cells of
width $0<\delta\le1/8$. Put $k=\lfloor(q+1)/2\rfloor$ and
$s=(q+1)\delta/k$. Then $2\delta\le s\le3\delta$. Every lattice difference
$zs$ with $z<k$ is at most $(q-1)\delta$, while $zs$ for $z\ge k$ is
at least $(q+1)\delta$. A point in each of the two half-open cells would
give a difference strictly between these bounds. No translate of $s\mathbb Z$
can meet both.

By [Lagarias and Rodgers, Theorem 1.8(i)](https://arxiv.org/abs/1907.03391),
there is a process on this lattice matching all orders of sine correlations
on frequency boxes of half-width
$$
 B=\frac{1-s}{s}\ge\frac1{3\delta}-1 .
$$
A uniform shift modulo the lattice preserves the matching, since translating
a test preserves its Fourier support and the sine process is stationary.
In the discrete sine construction the process is simple. The matching
includes the restricted statistics relevant to RH, since on the zero-sum
frequency hyperplane the condition $\sum|\xi_i|<2$ implies each
$|\xi_i|<1$ and $B>1$. Stationarity removes frequencies off that hyperplane.
Yet the probability of joint occupancy of the specified cells is zero.

The lattice here can depend on the prescribed pair. For a single stationary
example across all sufficiently fine meshes, fix any one admissible lattice
and take a limiting separation outside its discrete difference set. At
small enough mesh both cells cannot be occupied, while the sine determinant
is positive. These examples test what restricted frequency information
can imply. They are not examples of zeta zeros satisfying the stated
arithmetic assumptions.
