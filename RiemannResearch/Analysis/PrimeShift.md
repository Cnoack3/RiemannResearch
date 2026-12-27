# The prime-compressed shift in the unsquared zeta Gram

## Status

The identities below recover the rank, including the endpoints, and give a
rigidity alternative. A positive lower bound along arbitrarily large dyadic
scales remains open. Neither an infinite rank theorem for the prime compression
nor the twin prime conjecture is claimed here.

The starting point is Section 5 of the user's prime-power vector space paper.
[ZetaDirichletKernel.lean](ZetaDirichletKernel.lean) realizes the Gram
with the inner product conjugate-linear in its first argument. Write
$v_s(n)=n^{-s}$ on the positive integers. For $\Re s,\Re w>1/2$,

$$
 \langle v_s,v_w\rangle=\zeta(\bar s+w),\qquad
 s=\rho-i\lambda,\quad w=\rho-i\mu .
$$

Thus the argument of zeta is $2\rho+i(\lambda-\mu)$. In particular the
unsquared test vector $v=v_1$ has coordinates $1/n$.
We keep the complex phases. No tensor construction is used.

## 1. Energies and the two-step shift

Let $D e_n=(\log n)e_n$, $S e_n=e_{n+1}$ and let $P_X$ project onto
the prime coordinates at most $X$. Use $T_X=P_X S^2 P_X$ and
$C_X=[D,T_X]=P_X[D,S^2]P_X$. The Lean matrices have a dummy coordinate
zero on which $D$ and $P_X$ vanish. Write

$$
 B_X=\{p:\ p,\ p+2\text{ prime},\ p+2\le X\},\qquad
 d_n=\log(1+2/n),\quad r_n=e^{-d_n}=\frac{n}{n+2}.
$$

For $n\ge1$,

$$
 T_X e_n=\mathbf1_{B_X}(n)e_{n+2},\qquad
 C_X e_n=d_n\mathbf1_{B_X}(n)e_{n+2}.
$$

Distinct nonzero columns are orthogonal, and every $d_n$ is positive.
Consequently

$$
 \boxed{\operatorname{rank} C_X=\operatorname{rank}T_X=|B_X|.}
$$

If twin counts use the starting prime cutoff $p\le x$, take $X=x+2$.
The exact matrices and both directions of the unboundedness criterion
are in [PrimeShiftRank.lean](PrimeShiftRank.lean).

**Quantum interpretation.** Put $U(t)=e^{-itD}$. With this time convention
$U(t)T_X U(t)^*$ has derivative $-iC_X$ at zero. The only possible
transition frequencies are $d_n$. The choice $e^{itD}T_Xe^{-itD}$ reverses
the sign. On the finite sections the Hamiltonian is Hermitian, and the
ordered shift can be measured by its Hermitian real and imaginary parts.

On the infinite space the diagonal generator is self-adjoint on its natural
domain $\sum_n\log^2 n\,|u_n|^2<\infty$. The two-step shift preserves this
domain since $d_n$ is bounded. In fact for **every** coordinate mask $P$,
the commutator with $PS^2P$ extends to a Hilbert-Schmidt operator since

$$
 \sum_{n\ge1}d_n^2\le 4\sum_{n\ge1}n^{-2}<\infty.
$$

The shift itself is compact precisely when it has finite rank in this
setting. Infinitely many nonzero columns would give an orthonormal sequence
of images of unit vectors. This distinction matters when trying to extract
rank from small commutators. These infinite-operator observations are paper
arguments. The spectrum of $D$ consists of log integers. A Hilbert–Pólya
construction would additionally have to produce the zero ordinates as a
spectrum by an independent arithmetic construction.

## 2. Inverse Mellin rigidity and a single Poisson average

For finite $X$ define the entire matrix coefficient

$$
 F_X(z)=\langle v,e^{zD}T_X e^{-zD}v\rangle
       =\sum_{p\in B_X}\frac{e^{z d_p}}{p(p+2)} .
$$

All conjugations here take place in the finite section. Its derivative at
zero is $\langle v,C_X v\rangle$.
[PrimeShiftMellin.lean](PrimeShiftMellin.lean) proves the coefficient,
its derivative, and the imaginary-time moments $M_X(k)=F_X(-k)$.
The real-time signal is $f_X(t)=F_X(-it)$. Its inverse Fourier measure,
with the phase $e^{-itd}$, is
$\sum_{p\in B_X}[p(p+2)]^{-1}\delta_{d_p}$. On positive integers $d_p$
is injective with inverse $p=2/(\exp(d_p)-1)$.

The Poisson formula has a particularly simple sign because all transitions
have positive frequency. For $b\in\mathbb R$ and $a>0$,

$$
 \boxed{\int_{\mathbb R}\frac{a\, f_X(t)}{\pi(a^2+(t-b)^2)}\,dt
 =F_X(-a-ib).}
$$

It follows term by term from the Cauchy characteristic function.
[PrimeShiftPoisson.lean](PrimeShiftPoisson.lean) uses the repository's
[Cauchy Fourier inversion](../RH/CauchyFourierTransform.lean)
and handles scale zero by a point mass.

The significance of the vector $v_1$ is the exact cancellation
$4r_p/[p(p+2)]=(1-r_p)^2$. A finite geometric derivative now gives

$$
 \boxed{\operatorname{rank}T_X
  =4\sum_{k=1}^{m} kM_X(k)
   +\sum_{p\in B_X}r_p^{m}\big(1+m(1-r_p)\big).}
$$

Each remainder tends to zero for fixed $X$, so the rank is exactly the
positive series on letting $m\to\infty$. No exchange with $X\to\infty$
is needed.

## 3. One scalar at each dyadic cutoff

Put $g_X(n)=X^2 r_n^X/[n(n+2)]$ for positive $n$ and
$Q_X=X^2\Re F_X(-X)$. For any $p\in B_X$ with $X\le4p$,

$$
 Q_X\ge g_X(p)\ge e^{-8}.
$$

Indeed $d_p\le2/p$ and $X^2\ge p(p+2)$. Any twin start $p$ fits the
least power of two strictly above $p+2$, since $2(p+2)\le4p$.
Conversely, bounded ranks leave just finitely many terms, and each is a
geometric decay in $X$ times a fixed weight. In that case
$X^d\Re F_X(-X)\to0$ for **every** fixed nonnegative integer $d$.
This proves

$$
 \boxed{\sup_X \operatorname{rank}T_X=\infty
 \ \Longleftrightarrow\
 Q_{2^j}\ge e^{-8}\ \text{for arbitrarily large }j.}
$$

The left side is also equivalent to arbitrarily large twin starts.
The proof in [PrimeShiftRigidity.lean](PrimeShiftRigidity.lean) uses
the next power of two even when $p+2$ is already a power of two.
The theorem `clock_iff` substitutes the real-time Poisson average in this test.

## 4. Inverse Fourier extraction without prime input in the waves

The following section assumes RH. The uniform score theorem of
[PrimeSpectrumHeight.lean](PrimeSpectrumHeight.lean) provides a single
constant $A>0$ and height $H=A X\log X$. For all sufficiently large $X$,
use the actual positive zero occurrences through $H$ and define

$$
 s_H(n)=-\frac{2\pi\sqrt n}{H\log n}
  \Re\sum_{0<\gamma\le H}n^{i\gamma},\qquad
 b_X(n)=\min(1,\max(0,4s_H(n)-5/2)).
$$

The estimate $|s_H(n)-\Lambda(n)/\log n|\le1/8$ and the gap between primes
and higher powers give $b_X(n)=\mathbf1_{\mathbb P}(n)$ simultaneously
for $2\le n\le X$. This step is a recovery theorem. It does not assert that
two particular entries are positive together.

For $e(t)=\exp(2\pi it)$ form two waves
$B_{X,w}(\theta)=\sum_{2\le n\le X}w(n)b_X(n)e(n\theta)$ and $B_{X,1}$.
For every real weight sequence $w$ use the oriented coefficient

$$
 L_X(w)=\int_0^1 e(-2\theta)\overline{B_{X,w}(\theta)}
                         B_{X,1}(\theta)\,d\theta
       =\sum_{p\in B_X}w(p).
$$

The $+2$ endpoint is inside the same cutoff. The two waves can differ.
In particular $L_X(1)$ is the commutator rank, $L_X(g_X)=Q_X$, and
$L_X(n\mapsto r_n^k/[n(n+2)])=F_X(-k)$.
[PrimeShiftFourier.lean](PrimeShiftFourier.lean) proves these identities
and the cofinal test using only this common zero list as input to the waves.

## 5. What Dirichlet GRH controls

Let $I=(X,2X]\cap\mathbb N$. Throughout this section averages and inner
products of real rows are normalized by $X$. Define
$a(n)=b_{2X+2}(n)\log n$ and $b(n)=b_{2X+2}(n+2)\log(n+2)$.
For sufficiently large $X$ under RH,

$$
 \langle a,b\rangle_I=W_X
 =\frac1X\sum_{\substack{X<p\le2X\\p,\ p+2\ \mathrm{prime}}}
        \log p\log(p+2).
$$

Let $P$ now denote empirical averaging on the residue classes modulo $q$
in this block. This is a different operator from the prime cutoff $P_X$.
Put $\alpha_h(n)=(q/\varphi(q))\mathbf1_{(n+h,q)=1}$ and
$E_h=P\Lambda(\cdot+h)-\alpha_h$ for $h\in\{0,2\}$.
The repository's [GRH progression theorem](PrimorialProjectionGRH.lean)
supplies $c>0$ such that when $2q\le X$,

$$
 \|E_h\|_\infty\le d=\frac{2q}{X}
 \left(4c\sqrt X\log^2(6qX)+\log(3X)+q\right).
$$

Write $U=Pa-E_0$, $V=Pb-E_2$. These references subtract the actual
class averages of the higher prime powers from the progression model.
Keep the centered correlation and the linear corrections together,

$$
 J=\langle a-Pa,b-Pb\rangle_I+
   \langle Pa,V\rangle_I+\langle U,Pb\rangle_I-\langle U,V\rangle_I .
$$

Orthogonality of class averaging and expansion of the product give

$$
 \boxed{W_X=J+\langle E_0,E_2\rangle_I=J+B_+-B_-,\quad
 B_\pm=\tfrac14\|E_0\pm E_2\|_I^2,\quad 0\le B_\pm\le d^2.}
$$

This keeps the first-order effects in the observable. For fixed $q$ the
two remaining squares are $O_q(\log^4 X/X)$. The absolute value bound
therefore need not resolve a single hit of order $\log^2 X/X$.
[PrimeShiftProgressions.lean](PrimeShiftProgressions.lean) proves the
exact identities and bounds. Define the one-sided test $L=J-B_-$.
The exact rank increment has the upper endpoint correction
$\Delta_X=\operatorname{rank}C_{2X+2}-\operatorname{rank}C_{X+2}$.
[PrimeShiftIncrement.lean](PrimeShiftIncrement.lean) establishes

$$
 J-d^2\le L\le W_X\le L+d^2,\qquad
 \frac{\Delta_X\log^2 X}{X}\le W_X
 \le \frac{\Delta_X\log^2(2X+2)}{X}.
$$

Thus $L>0$ at arbitrarily large scales would suffice. The sign of the
centered correlation has not been deduced from the progression estimates.

## 6. A finite grid that resolves a single pair

Specialize to $q=1$. The errors are constant on the block. Set
$z=\sqrt X(E_0+E_2)$, so $z^2=4XB_+$. For an integer $j$ let
$t_j=j\log X$ and define

$$
 H_j=4XL+2t_j z-t_j^2,\qquad
 t_j^2\le 8X d^2+2\log^2 X .
$$

The restriction on $j$ gives a deterministic grid of $O_c(\log X)$ lines.
The only dependence on the missing positive square is via its linear
argument $z$. Completing the square gives

$$
 4XW_X-H_j=(z-t_j)^2 .
$$

For $j=\lfloor z/\log X\rfloor$ the loss is strictly below $\log^2 X$.
The grid contains this $j$, since
$t_j^2\le2z^2+2(z-t_j)^2$ and $z^2\le4Xd^2$.
For all sufficiently large $X$ the alternatives are separated,

* If the rank does not increase, every $H_j$ is nonpositive.
* If at least one new twin starts in $I$, some allowed $H_j>3\log^2 X$.

[PrimeShiftGrid.lean](PrimeShiftGrid.lean) proves both implications under
the RH and GRH inputs and the resulting equivalence on $X=2^i$. This
retains sensitivity even if new pairs are very sparse. The grid approximates
a known square. Its existence alone gives no positive lower bound on $L$.

## 7. Why the remaining condition is substantive

Here is a finite check of what class means miss. Choose an integer $q\ge6$
and rows $\ell=1,\ldots,2m$. Consider the two sites $q\ell-1,q\ell+1$ in
each row. One mask occupies both sites in even rows and neither in odd rows.
A second occupies the left site in even rows and the right site in odd rows.
Both have exactly $m$ occupied sites in each of the two classes modulo $q$,
and hence equal counts modulo every divisor of $q$. There are $m$ shift-two
edges in the first mask and zero in the second, because distinct rows are
separated by at least $q-2$. This illustrates the missing joint information.
Neither mask is offered as a model satisfying the zeta explicit formula or
as a logical counterexample to RH or GRH implying twin primes.

**Open arithmetic step.** Establish the dyadic crossings for the actual
spectral waves in section 4 or for the grid in section 6. Each is an exact
criterion, so a proof of either would give unbounded prime-compressed rank
and infinitely many twin primes. No conjectural pair asymptotic, GUE,
simplicity or unexplained independence assumption is used in the reductions.
