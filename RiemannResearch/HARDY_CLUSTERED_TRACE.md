# A uniform lower bound for the two-sided Hardy detector

## Result and verification boundary

Write $L=\log T$, $D=N(2T)-N(T)$ with all copies, and

$$
 \kappa=\frac32-\frac1{\sqrt2}\cot\!\left(\frac1{\sqrt2}\right)
       =0.6725007036\ldots .
$$

Use the integer test of [§9 of the detector note](HARDY_SIGN_DENSITY_DETECTOR.md)
with $F(t)=\zeta(1/2+it)$, without a multiplier. A good endpoint has
no nontrivial zero at that ordinate. Use **any** increasing partition of
$[T,2T]$ of mesh at most $q/L$. Use right-limit Hardy signs and exact
endpoint magnitudes, so a zero on a node belongs to the cell on the
left. On good endpoints the ordinary signs agree. Write $H$ for total
hits.

**Paper theorem.** Uniformly for $0<q\le q_0$ and large $T$,

$$
 \boxed{\displaystyle
 \kappa-O\!\left(q^2+\frac{\log L}{L}\right)
 \ \le\ \frac{H}{D}
 \ \le\ \frac{N_0^s(T,2T)}{D}.}
 \tag{1}
$$

The constants are independent of the smallest gap, smallest slope,
grid shift and number of cells. One can even use the stricter disk
test of §4 for the lower bound. The proof uses only unconditional
inputs. The dyadic result gives a choice of resolution before looking
at the zeros. For example, $q=\sqrt{\log L/L}$ balances the two displayed
errors, at $O(TL^{3/2}/\sqrt{\log L})$ cells for equal steps. In
particular the $\lceil TL/q\rceil$ equal cells with no shift work.
The leading fraction is inherited from Theorem D.

**Lean scope.** The exact matrix identity and inequality in §1, the
analytic disk test in §4 and their finite comparison in §5 are verified
in the three linked modules. The application of the Gabor formula to
clusters, the uniform estimates for local logarithmic derivatives, and
the asymptotic conclusion (1) are paper arguments. In particular (1)
is stronger in its order of quantifiers than the separately formalized
fixed-height recovery and iterated floor. No pair correlation law,
simplicity hypothesis or RH is used.

## 1. Charge the scatter inside each cluster

Take a Hermitian matrix $A=P+Q$ with $P=\sum_{i,j} u_{ij}u_{ij}^*$,
where $i$ indexes nonempty clusters, $1\le j\le m_i$ and
$n_+(Q)\le b$. Require $N_*\ge\sum_i m_i+2b$. Write
$u_{ij}=\mu_i+e_{ij}$, $\sum_j e_{ij}=0$. Then

$$
 P=\sum_i m_i\mu_i\mu_i^*+\sum_{ij} e_{ij}e_{ij}^* .
$$

Let $S_1=\#\{i:m_i=1\}$ and $\mathcal E=\sum_{ij}\|e_{ij}\|^2$.
Only singleton vectors need norm at most one. In the notation of
[RankTraceMult](RH/WeilExplicitFormula/ZeroSide/RankTraceMult.lean),
the multiplicity inequality at $c=2$ gives

$$
 \begin{aligned}
 4\operatorname{tr} A-\|A\|_F^2
 &\le \sum_i k_2(m_i\|\mu_i\|^2)
       +\sum_{ij} k_2(\|e_{ij}\|^2)+4b,\\
 k_2(x)&=4-(2-x)_+^2 .
 \end{aligned}
$$

On $0\le x\le 1$, $k_2(x)\le3$. Always $k_2(x)\le4$, and
$k_2(x)\le4x$ for $x\ge0$. Thus

$$
 4\operatorname{tr} A-\|A\|_F^2-2N_*\le S_1+4\mathcal E . \tag{2}
$$

[HardyZClusterTrace](Analysis/HardyZClusterTrace.lean) proves this as
`cluster_Pmat` and `cluster_trace`. The repository proof uses
the spectrum of the full column Gram matrix and convexity of
$x\mapsto(2-x)_+^2$. In (2) the trace and
Frobenius norm are those of the **original** matrix. Estimating the
Frobenius cross term after replacing columns by their means would
typically lose the quadratic error.

## 2. Apply (2) to the zeta window

### Input and normalization

Use the dyadic window in
[More than two thirds of the zeros of the Riemann zeta function lie on the critical line](https://assets.claude.com/564f962e60643842f5fcb4a17c9dbc8f608f1c37.pdf),
§§2, 4 and 7.1, especially Lemma 2.2, Propositions 4.1–4.2 and the
two trace estimates in the proof of Theorem D. Denote the paper's
frequency length by $\Lambda\asymp L$ and its normalizing constant
by $a_0$. Its finite matrix $\widehat A$ on the enlarged height
interval $I'$ uses normalization $a_0\Lambda^2$. The number of copies
in $I'$ is $N_*=D+O(\sqrt T L)$. The quoted estimates give

$$
 4\operatorname{tr}\widehat A-\|\widehat A\|_F^2-2N_*
 =\kappa D+O(D\log L/L). \tag{3}
$$

Indeed the full normalized trace is $D(1+O(T^{-1/2}))$ and the squared
Frobenius norm is $D(2-\kappa+O(\log L/L))$. Proposition 4.2 bounds
the trace norm of the removed tail by $O(T^{-1/2})$ at this window.
The squared-norm error is bounded by twice the product of the
Frobenius norms plus the squared tail norm. This uses the trace
estimates themselves. A lower bound for the number of simple zeros
alone would not imply (3).

In the coordinates $z_\rho=\gamma-i(\beta-1/2)$, let

$$
 u(z)=\left(\widehat\phi(z-\tau_k)/(\sqrt{a_0}\Lambda)\right)_k .
$$

These are the coordinates of the paper, with $\tau_k$ spaced
$2\pi/\Lambda$ apart. The cutoff $\phi$ is real even, supported on
$[-\Lambda/2,\Lambda/2]$. On real arguments $\|u(x)\|\le1$.
The corresponding bound for complex arguments is

$$
 \|u^{(d)}(z)\|_2\le(\Lambda/2)^d
                  e^{\Lambda|\Im z|/2},\qquad d=0,1 .
$$

Extend the coordinate sum to the whole lattice and apply Parseval
for the Fourier series of $(it)^d\phi(t)e^{izt}$ with the harmless
real lattice shift included in the phase. Divide by the identical
normalizing sum at real $z$ for $d=0$ in Lemma 2.2. In particular,
on $|\Im z|\le 1/L$ the vector is $O(L)$-Lipschitz in Euclidean norm,
uniformly in the matrix size.

### A variable radius for each critical copy

Partition the heights by $I_j=[T+j/L,T+(j+1)/L)$.
Let $M_j$ count **all** copies in $I_j$ on a range covering
$[T-4,2T+4]$, setting counts outside this finite array to zero.
Use entire bins at the ends. Put $U_j=1+\sum_{|k-j|\le2}M_k$.
Fix $K=256$ and set

$$
 d_j=\min(1/8,KqU_j).
$$

Make a graph with the following edges. From each critical copy in
$(T,2T]$ in bin $j$, connect it to every other copy in $I'$ within
complex distance $d_j/L$, including copies at distance zero. Forget
edge orientation. Include all critical copies of $I'$ as vertices,
and include off-line copies only when touched. The two members of a
reflected pair are touched together, since their distances to any
critical root agree.

For the positive sum $P$, use one real vector $u(\gamma)$ per critical
copy and one vector $\Re u(z_\rho)$ per touched off-line copy.
Indeed, for a reflected pair with $u=p+iv$, the complex symmetric
contributions add exactly to

$$
 uu^{\mathsf T}+\bar u\bar u^{\mathsf T}=2pp^{\mathsf T}-2vv^{\mathsf T}.
$$

Keep the negative term in $Q$. Each untouched reflected pair of
copies contributes at most one positive direction to $Q$. Adding
negative semidefinite terms cannot increase that index. Thus the
copy budget of §1 holds, with $b$ the number of untouched pairs of
copies. No size estimate for a deep off-line vector has been used.

Take any maximal matching. Group each matched edge with all unmatched
nonisolated vertices assigned to that edge via an adjacent endpoint.
Maximality ensures an assignment. Isolated vertices give precisely the
singletons. A nonsingleton cluster has graph diameter at most three.
Allowing a whole connected component instead could have given a long
chain with no useful diameter bound.

All vectors in a cluster containing a copy in bin $j$ have arguments
whose height differences are at most $3/(8L)$. Each edge on one of
the connecting paths has length at most
$Kq(1+\sum_{|k-j|\le4}M_k)/L$. The Lipschitz bound also holds after
taking real parts. Distance to the centroid is bounded by the diameter.
Consequently

$$
 \mathcal E\ll q^2\sum_{j:\,I_j\text{ near the block}}
 M_j\Big(1+\sum_{|k-j|\le4}M_k\Big)^2\ll q^2 D. \tag{4}
$$

Only bins intersecting $[T-1,2T+1]$ can have nonsingleton vertices.
The last step is Hölder and the third moment in §3. The uncapped
$KqU_j$ is used only in this upper bound. In particular every singleton
in the block is a simple critical root without a second copy in its own
disk of radius $d_j/L$. The outer collar contributes only
$O(\sqrt T L)$ singletons. As a separate consequence, using a fixed
radius $\eta/L$ in this construction gives at least
$(\kappa-O(\eta^2+\log L/L))D$ simple critical roots isolated at that
complex distance, for $0<\eta\le1/8$.

## 3. Local logarithmic derivatives outside an exceptional set

We give the details here because summing absolute reciprocal distances
would lose an extra $\log L$. Uniformly for fixed positive integers $p$,

$$
 \sum_j M_j^p\ll_p D,\qquad
 \sum_{\rho}(1+L|\beta-1/2|)^p\ll_p D. \tag{5}
$$

For the first, use the upper bound from Fujii in
[Arias de Reyna–Rodgers, Corollary 35](https://arxiv.org/pdf/2311.13441).
Every starting point in the preceding bin, up to a null set, sees all
the copies in the bin at width $3/L$. Integrate over the preceding
bin and sum. The $O(1)$ physical lengths at the two block ends may
also be bounded by $O_p(L^p)$ using the unit-height count.
For the second use reflection and the uniform Selberg estimate
$N(1/2+u/L,3T)\ll TL e^{-c u}$ for $u\ge0$, then integrate the tail.
Any fixed admissible $c>0$ suffices, for instance $1/4$. See
[Maples–Rodgers, Theorem 2.4 and Corollary 2.3](https://arxiv.org/pdf/1404.3080).
Thus this step needs neither slope two nor a limiting horizontal law.

Put $W_k=\sum_{\gamma\in I_k}(1+L|\beta-1/2|)$, counting copies. Then
$\sum W_k^4\ll D$. Indeed $W_k^4\le M_k^3\sum_{\gamma\in I_k}
(1+L|\beta-1/2|)^4$ and Cauchy over copies uses orders seven and eight
in (5). Hence $R_j=\sum_k W_k/(1+|j-k|^2)$ satisfies
$\sum R_j^4\ll D$ by convolution with a summable sequence.

For clarity about truncation, divide the bins into groups of
$\lfloor L\rfloor$ consecutive bins. For $j$ in a group take
$m^{(j)}$ to be $M$ restricted to that group and both neighboring
groups, and set

$$
 Y_j=\sum_{k\ne j}\frac{m^{(j)}_k}{j-k}.
$$

One has $\sum_j |Y_j|^4\ll D$. Here is a proof of the transform bound.
For finitely supported $m$, define $\mathcal H m$ by the same sum
without truncation and let $\mathcal P$ have kernel $1/d^2$ for
$d\ne0$, zero at the origin. The $\ell^2$ bound for $\mathcal H$ is
at most $\pi$ by the Fourier series of the sawtooth
$\sum_{d\ne0}e^{id\theta}/d=i(\pi-\theta)$ on $(0,2\pi)$.
Pairing the two orders of distinct indices in the square gives exactly

$$
 (\mathcal H m)^2=2\mathcal H(m\mathcal H m)
                   +\mathcal P(m^2)+2m\mathcal Pm.
$$

Taking $\ell^2$ norms yields
$\|\mathcal H m\|_4^2\ll \|m\|_4\|\mathcal Hm\|_4+\|m\|_4^2$.
All these norms exist by finite support and the reciprocal tail.
Apply this to each restricted input and use overlap at most three.
For $j$ meeting $[T,2T]$ define $A_j=1+R_j+|Y_j|$. It follows that

$$
 \sum_j M_j A_j^2\ll D,\qquad U_j\ll A_j. \tag{6}
$$

The sums involving $A_j$ below are over these block bins. Remove all
copies in bins with $qA_j>c_0$, costing $O(q^2 D)$ by (6).
Here $c_0$ is a sufficiently small absolute constant fixed after $K$.
In particular $KqU_j<1/8$ on retained bins.

Let $\rho=1/2+i\gamma$ be a retained singleton away from the physical
end strips of length one. Put $h=q/L$ and
$G(s)=\zeta(s)/(s-\rho)$, filled in analytically at $\rho$.
The disk $|s-\rho|\le13h$ is free of other zeros since
$d_j/L=K U_j h$. The local partial fraction estimate
[Titchmarsh, Theorem 9.6(A)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)
gives on this disk

$$
 \frac{G'}G(s)=
 \sum_{\substack{\rho'\ne \rho\\|\gamma'-\Im s|\le 1}}
   \frac1{s-\rho'}+O(L).
$$

The removed pole is simple. At the center use continuity, or the
same estimate with a fixed band and a bounded change at its edges.
Replace the height condition by the three groups defining $Y_j$.
The replaced terms are at distance bounded below by an absolute
constant and there are $O(L)$ of them. For $|k-j|\le2$ the sum of
absolute values is at most $2/(K h)$ by isolation and the very
definition of $U_j$. For $|k-j|\ge3$ one has, taking $13q_0\le1/4$,

$$
 \left|\frac1{s-\rho'}-\frac L{i(j-k)}\right|
 \ll L\,\frac{1+L|\beta'-1/2|}{|j-k|^2}.
$$

The main terms use $Y_j$ with the four nearest noncentral bins removed,
at a cost $O(U_j)$ in that transform. It follows that, with an absolute
constant $C$ independent of $q$,

$$
 h\sup_{|s-\rho|\le13h}|G'/G|\le 2/K+CqA_j.
$$

Choose $c_0$ so $13(2/K+C c_0)<\log 2$ as well as satisfying the
earlier radius restriction. Integration on each radius gives

$$
 \tfrac12 |G(\rho)|\le |G(s)|\le2|G(\rho)|,\qquad |s-\rho|\le13h .
 \tag{7}
$$

This comparison is relative even at a root with tiny derivative.

## 4. Recover each retained singleton by the third derivative

Let $[a,b]$ be its grid cell with $d=b-a\le h$. Write $X=|F(a)|+|F(b)|$.
Here the root belongs to $(a,b]$. No other critical root lies in
$[a,b]$, so the sign pulse is one, including when the root is at $b$.
The right-limit convention follows by taking both sign arguments
slightly to the right. The finitely many ordinates up to height $2T+1$
leave both prefixes unchanged for all sufficiently small positive
shifts. This step is `pulse_right` in the transfer module. By (7),
$X\ge d|G(\rho)|/2>0$. For each $a\le t\le b$ and every complex $s$
within $12d$ of $1/2+it$, (7) gives

$$
 |\zeta(s)|\le 26d|G(\rho)|\le52X\le64X .
$$

These disks avoid the pole. Cauchy's derivative bound three times on
nested disks of radii $12d,8d,4d$ gives $|F'''(t)|\le64X/(4d)^3$.
Consequently $d^2\int_a^b|F'''|\le X<2X$. By the two-sided test this
is a hit. Distinct retained singletons occupy distinct cells.

The implication from the $64X$ bound and the pulse is formalized as
`raw_hit_disk` in [HardyZDiskTest](Analysis/HardyZDiskTest.lean).
The interval need not be centered at the root. The lower estimate for
$X$ is independent of the ratio of the two endpoint distances.

## 5. Assembly and the remaining deficit

Use one cell per retained singleton. All missing singletons together
number at most $U=O(\sqrt T L+q^2D)$, by the collar bound, (6) and
the unit-height estimate for the two physical end strips.
The finite implication `trace_floor` in
[HardyZTraceTransfer](Analysis/HardyZTraceTransfer.lean) is

$$
 H\ge4\operatorname{tr}\widehat A-\|\widehat A\|_F^2-2N_*
        -4\mathcal E-U .
$$

Its hypotheses include the decomposition, positive-index and
singleton-norm bounds, the actual disk tests on a subset of the
grid, and the number of singletons left unassigned. Equations (3)
and (4) and the bound on $U$ give (1), since $D\sim TL/(2\pi)$.
Thus the resolution cost can go to zero independently of the
minimum slope. For example $q=1/\log L$ also works, with a larger
displayed error than the balanced choice above.

### Why this still leaves an arithmetic problem

Write $Z_*=4\operatorname{tr}\widehat A-\|\widehat A\|_F^2-2N_*$.
The signed equality behind the last step is

$$
 H=Z_*-4\mathcal E-U+
   \underbrace{(S_1+4\mathcal E-Z_*)}_{\text{matrix slack}}+
   \underbrace{(H+U-S_1)}_{\text{remaining cell credit}}.
$$

Take $U$ equal to the number of unassigned singletons. Each parenthesis
is nonnegative. At shrinking $q$, the argument proves the first terms
contribute $\kappa D+o(D)$. To force the same grid to count density
one, the two parentheses together must contribute at least
$(1-\kappa-o(1))D$. An improved error estimate alone cannot change
this main term.

For example, in the abstract matrix problem take orthogonal unit
directions with $s$ single copies and $d$ identical double copies on
the other directions. Here $N_*=s+2d$, $\operatorname{tr}A=N_*$,
$\|A\|_F^2=s+4d$, $Q=0$, $\mathcal E=0$ when each double is grouped.
Equation (2) is exact with $S_1=s$. Choosing $s/N_*\to\kappa$ realizes
the limiting two traces, with dimension $(1+\kappa)N_*/2+o(N_*)$,
which can be padded with zeros. This is an algebraic example, with
no claim that such vectors arise from the zeta window. The missing
estimate must use information beyond these scalar trace bounds and
the abstract index budget. The example and the two-trace limitation
are consistent with §7 of the cited paper.

An alternative target that makes no demand on any fixed resolution
is the iterated estimate in §11 of the detector note. Lean proves its
equivalence to density-one simplicity on the line. The stronger uniform
estimate (1) gives the displayed fraction only. Neither argument
requires or establishes the high-frequency pair-correlation limit.
