# Dyadic FMZ windows and the exterior sign

This note continues [the one-sided test](VANDERMONDE_FEJER.md) using
the local prime-power projection in Christian Noack's moving-height FMZ
review of 12 November 2026, §4. The [Lean module](Analysis/FMZDyadicExterior.lean)
checks finite identities used here. The asymptotic applications are paper
arguments.

## Which determinant?

Take $t$ uniformly on $[T,2T]$, $\ell=\log T/(2\pi)$, and labels
$t<\gamma_j\le t+L/\ell$. Write $n=Z_T(t)$, $x_j=\gamma_j-t$,
$z_j=e^{i(\log 2)x_j}$. Assume RH and simplicity. All offsets are
distinct and for $\log T>L\log 2$ so are their phases. No spacing
lower bound enters. The symmetric dictionary of powers from $-k$ to $k$
is obtained from powers $0,\ldots,2k$ by a unitary diagonal change on
labels. Write $R=2k+1$, $r=\min(n,R)$.

The rank is $r$. When $n\ge R$ the probability of selecting an ordered
list $s$ of $r$ labels is proportional to
$$
 |\det[z_{s_j}^{\,i}]_{0\le i,j<r}|^2
 =\prod_{i<j}|z_{s_i}-z_{s_j}|^2.
$$
Repetitions have zero mass. There are $r!$ orders per set.
For $n<R$ the first $n$ powers already span all labels, so using these
powers gives the same selected set as the full dictionary. The empty
window selects the empty set. This is an auxiliary projection on the
observed support. Neither a global injectivity claim for $2^{i\gamma}$
nor an FMZ theorem for a growing dictionary is needed for this local
calculation. The dyadic **limit** concerns the averaging. The finite
determinant identity is exact.

For fixed $L,r$ the phase factorization even gives a uniform comparison
to the polynomial Vandermonde on the unfolded offsets $u_j=\ell x_j$.
With $c=\log 2/\ell$ the squared minor is
$$
 c^{r(r-1)}\Delta(u_s)^2
 \prod_{i<j}\mathrm{sinc}^2(c(u_{s_i}-u_{s_j})/2).
$$
Here $\mathrm{sinc}(s)=\sin(s)/s$. The final product lies between
$1-\binom r2 c^2L^2/12$ and one by $1-\mathrm{sinc}^2(s)\le s^2/3$.
Writing $\epsilon=\binom r2 c^2L^2/12<1$, division by the respective
normalizers changes likelihood ratios on the common support by at most
$\epsilon/(1-\epsilon)$. This also works when $rL=o(\log T)$.
It compares two laws of subsets of the **same** observed configuration.

## Pair transfer followed by signed triple transfer

For $|f|\le 1$ on ordered $d$-tuples, zero on repeated labels, write
$F$ for its sum over the window and $F_s$ over the retained set.
The exact difference is the expectation of the signed sum over tuples
meeting at least one omitted label. Hence
$$
 |F-\mathbb E_s F_s|\le n^d-r^d,\qquad
 R^p |F-\mathbb E_s F_s|\le n^{d+p}
$$
for integer $p\ge0$. The first bound includes repeated-label tuples in
its envelope only. Put $C_j(T,L)=T^{-1}\int_T^{2T}Z_T(t)^j\,dt$. For
$R\ge1$ the sharper two estimates are
$$
 \overline{|F_2-\mathbb E_sF_{2,s}|}
 \le \frac{2C_3(T,L)}{3\sqrt3\,R},
 \qquad
 \overline{|F_3-\mathbb E_sF_{3,s}|}
 \le \frac{3C_4(T,L)}{4\sqrt[3]4\,R}.
$$
The constants maximize $s(1-s^d)$ on $0\le s\le1$ for $d=2,3$.
Both errors are zero pointwise for $n\le R$.
Multiplying the right sides by the envelope norm allows any bounded
signed weight, including the real parts of the exterior modes. For fixed
$L$ the moments are bounded by the restricted correlation theorem under
RH, using nonnegative low-frequency Schwartz majorants of a fixed box.
For the box argument the anchor moves continuously. One can integrate
the contribution of its first label over a length at most $h$ and
bound the remaining labels by a fixed unfolded box around that label.

In more detail, take $h=L/\ell$, and for any fixed tuple let $m,M$ be
its extreme **physical** heights. Its window exposure is exactly
$$
 T^{-1}\big[\min(2T,m)-\max(T,M-h)\big]_+ .
$$
This is why the window average must precede any inference about
correlation sums. Multiply the average by $1/L$. Away from the two edges
this gives $(T\ell)^{-1}(1-\ell(M-m)/L)_+$. The edges cost
$O_L((1+\log T)^d/(T\ell))$ for bounded tests by Riemann–von Mangoldt.
For fixed unfolded spans the nonlinear unfolding
$y(\gamma)=\gamma\log\gamma/(2\pi)$ differs in gaps from the linear one
by $O_L(1/\log T)$, uniformly on the block. The same local moment bounds
control the number of tuples. Also $N(2T)-N(T)\sim T\ell$.
Thus for a fixed Schwartz test of gaps one may first take $T\to\infty$
at fixed $L$ with $R\to\infty$, then let $L\to\infty$. The span factor
tends to one, with uniform integrability by the restricted majorants
described in the earlier note. A dyadic upper bound then transfers to
the cumulative one by summing blocks, since tuples crossing a cut have a
polylogarithmic total cost for a Schwartz test. This argument does not
justify replacing a Fourier comparison on the actual support by a
Lebesgue integral.

## A strict exterior bound from restricted correlations

Here is an actual saving over the trivial upper bound, on paper. The
requested sign is stronger. Use the **one fixed weight per order** from
[VANDERMONDE_FEJER](VANDERMONDE_FEJER.md), so the pair weight $w_2(x)$
and triple weight $w_3(x,y)$ are each a strictly positive Schwartz
factor times $\mathrm{sinc}^2(x/2)$. Use the dyadic label block
$T<\gamma_j\le2T$, normalized by its label count $N_T$. Put
$X_{ij}=y(\gamma_j)-y(\gamma_i)$, and write $\mu_d$ for the corresponding
empirical ordered distinct $d$-tuple measure anchored at its first label.
Throughout this section frequency arguments $u,v$ are in **cycles**.
$$
 A_{2,T}(2\pi u)=\mu_2(w_2\cos(2\pi ux)),\quad
 A_{3,T}(2\pi(u,v))=\mu_3(w_3\cos(2\pi(ux+vy))).
$$
Let $M_d=\lim_T\mu_d(w_d)>0$. These limits and all the low-frequency
moment inputs used below follow from the restricted theorem under RH
([Lagarias–Rodgers, Theorem 2.4](https://arxiv.org/pdf/1905.12123)),
with the cutoff argument in the preceding note. No higher-support
pair or triple conjecture is used. GRH and ERH are unnecessary in these
deductions.

**Claim.** For $0<|u|<2$,
$\limsup_T A_{2,T}(2\pi u)<M_2$.
For triples the analogous strict inequality holds whenever the subgroup
$\mathbb Zu+\mathbb Zv$ contains a number of absolute value strictly
between zero and two. In particular it holds for every irrational
frequency ratio and for rationally related nonzero vectors with common
generator less than two. These ranges include exterior frequencies.

### Low-frequency obstruction to concentration

Write $D(t)=1-\cos t$. If $0<c<2$, choose distinct
$\beta,\gamma\in(0,1)$ with $\beta+\gamma=c$. Choose a nonnegative
Schwartz $q$ with $q(0)=1$ and Fourier support sufficiently small about
zero that the two shifted supports around $\beta,\gamma$ stay inside
$(0,1)$. Then
$$
 \mu_2(q(x)[\cos(2\pi\beta x)-\cos(2\pi\gamma x)])\to\beta-\gamma.
$$
Indeed the pair density is $1-S^2$ whose Fourier transform off the origin
is the negative tent, affine on that interval. Since
$(\cos s-\cos t)^2\le2D(s+t)$, Cauchy–Schwarz gives
$$
 \liminf_T\mu_2(q(x)D(2\pi cx))
 \ge\frac{(\beta-\gamma)^2}{2\int q(1-S^2)}>0.
$$
The same holds with $c$ negated. This rules out vanishing phase loss on
every fixed compact interval. For the tail use $q(x)1_{|x|>K}\le
x^2q(x)/K^2$ and the known polynomial moments.

### Two auxiliary facts about local counts

Choose a uniformly random label $i$ and set
$B_i(K)=\#\{j:|X_{ij}|\le K\}$, including the anchor.
All fixed moments of $B_i(K)$ stay bounded for fixed $K$. Expand the
powers according to equality patterns, majorizing each remaining box
by a product of positive Schwartz functions with sufficiently small
Fourier supports. Thus any local pair or triple contribution tending to
zero for bounded nonnegative weights still tends to zero if a bounded
number of further local labels is summed over. More precisely, at a
distinguished root let $V_i$ be that local contribution. It is bounded
by a fixed polynomial in $B_i(K)$, and $\mathbb E V_i\to0$ implies
$\mathbb E[V_i B_i(K)^p]\to0$ by Cauchy–Schwarz applied to $\sqrt{V_i}$
and $\sqrt{V_i}B_i(K)^p$. One may reroot a tuple by enlarging its
radius by a fixed factor.

For an even nonnegative Schwartz function $h$ of integral one and small
compact Fourier support write
$$
 U_{i,m}=H^{-1}\sum_{j\ne i} h(X_{ij}/H)e^{im X_{ij}},\qquad m=0,1,2.
$$
In the iterated limit $T\to\infty$ then $H\to\infty$, the vector
$(U_{i,0},U_{i,1},U_{i,2})$ tends in mean square to $(1,0,0)$.
For the first moment use $1-S^2$ and for the second split off the
repeated partner. The tests in the three-label term have frequencies
$(m,-m)/(2\pi)$ plus $O(1/H)$, hence are restricted. The Palm density
$\rho_3(x,y)$ satisfies
$$
 \rho_3(x,y)-(1-S(x)^2)(1-S(y)^2)
 =-(S(x-y)-S(x)S(y))^2.
$$
The absolute integral of this correction against
$H^{-2} h(x/H)h(y/H)$ is $O(1/H)$ by $\int S^2=1$.
The diagonal costs $O(1/H)$ as well. The first moment is
$\mathbf1_{m=0}+O(1/H)$ by the support of $\widehat h$.

For any prescribed small fraction of bad roots we can therefore fix
$H$ large, then truncate to $|X_{ij}|\le K'$ for sufficiently large
fixed $K'$, keeping all three estimates within a small tolerance
outside that fraction. The expected absolute tail is bounded using
$X_{ij}^2 h(X_{ij}/H)/(H K'^2)$. Omitting any two prescribed labels
costs at most $2\|h\|_\infty/H$, uniformly in their choice. Write
$p_j=h(X_{ij}/H)/H$ on the truncated set, zero elsewhere.
For good roots and every real $a$, the mass
$$
 \sum_j p_j D(X_{ij})D(X_{ij}-a)
$$
is bounded below, say by $1/4$, since its constant Fourier coefficient
is $1+\cos(a)/2$ and the remaining modes are 1 and 2. Likewise
$\sum_{j,l}p_jp_lD(X_{ij}-X_{il})=(\sum p_j)^2-|\sum p_j e^{iX_{ij}}|^2$
is at least $1/4$. Both statements allow the above exclusions.

### Pairs

Suppose $A_{2,T}(2\pi u)\to M_2$ along a subsequence. Then
$\mu_2(w_2D(2\pi ux))\to0$ there. On every compact interval this
forces $\mu_2(D(x)D(2\pi ux)1_{|x|\le K})\to0$, since
$D(x)=x^2\mathrm{sinc}^2(x/2)/2$. We must still remove the zeros of
the mask. For each target pair $i,j$ with $a=X_{ij}$ bounded, use a
third label $l$ with $x=X_{il}$ and $y=X_{jl}=x-a$. The finite inequality
$$
 D(t-s)D(x)D(y)\le4[D(t)D(x)+D(s)D(y)]
$$
applies with $t=2\pi ux,s=2\pi uy$. Sum over $l\ne i,j$ with the
truncated weights just constructed. On good roots the left side
dominates $D(2\pi ua)/4$. After summing the target pairs and dividing by
$N_T$, the right side tends to zero by the extra-label bound. The
contribution of bad roots is at most $2(\mathbb E B_i(K)^2)^{1/2}$
times the square root of their fraction. Let this fraction tend to zero.
This forces unmasked phase loss to vanish locally, contradicting the
low-frequency obstruction when $0<|u|<2$.

### Signed triples

Suppose the triple coefficient tends to $M_3$ on a subsequence.
The masked loss $D(x)D(2\pi(ux+vy))$ then vanishes on every compact
box in the same averaged sense. Fix a target pair $i,j$ as above.

* To test $u$, compare $(l,i,m)$ and $(l,j,m)$ where $l,m$ are
  distinct auxiliary labels outside the pair. The third phases cancel.
  Apply the displayed inequality to the two phases with masks
  $D(X_{li})D(X_{lj})$. The average of these masks over $l$ is bounded
  below on good roots. The remaining $m$-weight after excluding $i,j,l$
  is bounded below too, since at most three labels cost $3\|h\|_\infty/H$.
* To test $v$, compare $(l,m,i)$ and $(l,m,j)$. The first gap is common.
  Use $D(t-s)\le2[D(t)+D(s)]$ with the common mask $D(X_{lm})$.
  Its weighted sum over $l,m$ is bounded below by the second helper
  estimate. Coincident helpers have mask zero.

Rerooting and the extra-label estimate make both right sides tend to zero.
Discard bad roots as for pairs. Hence the unmasked pair losses for $u$
and $v$ both vanish on compact sets. The cosine subtraction inequality
and evenness propagate this to every fixed integer combination. The
low-frequency obstruction proves the claim.

### Why the strict bound stops short of the sign

For $z\ge2$ a positive comparison measure at order $d$ is
$$
 z^{-(d-1)}\sum_{m\in\mathbb Z^{d-1}}\rho_d(m/z)\,\delta_{m/z}.
$$
It agrees with the restricted integrals by Poisson summation. Each
coordinate of the Fourier support of the determinant lies in $[-1,1]$
in cycles, while the compact restricted test has each coordinate
strictly between $-1$ and $1$. Thus all nonzero dual grid points are
outside the support of the transform of the product. At frequencies in
$z\mathbb Z^{d-1}$ every cosine equals one. In particular this saturates
the trivial bound at every remaining nonzero vector with discrete
frequency subgroup generated by $z\ge2$. This is a statement about
comparison measures. It is not a counterexample involving zeta zeros.

The strict savings above exclude concentration on those phase grids
that contradict the restricted data. They do not force a nonpositive
coefficient. The missing estimate is still
$\limsup_T A_{d,T}(v)\le0$ where the model coefficient vanishes outside
its support.

## A zero limit for a broadened signed triple

One can get the desired zero in a particular iterated limit. This changes
the weight and does not settle the fixed-weight problem. Let $F=w_2$ be
as above with Fourier support in $[-b,b]$ in cycles, $b<1$. Write
$h_H(y)=h(y/H)/H$ for the preceding nonnegative $h$. With frequencies
again in cycles, fix $0<|v|<1$. Then
$$
 \limsup_{T\to\infty}\sup_{u\in\mathbb R}
 \left|\mu_3\!\left(F(x)h_H(y)\cos(2\pi(ux+vy))\right)\right|
 \ll_{F,h,v} H^{-1/2}
$$
for all sufficiently large fixed $H$. The first frequency can be exterior.
To see this let
$V_i=\sum_{j\ne i}F(X_{ij})e^{2\pi i u X_{ij}}$
and $W_i=\sum_{l\ne i}h_H(X_{il})e^{2\pi i v X_{il}}$.
The triple sum is exactly the real part of
$$
 \mathbb E_i[V_iW_i]-
 \mu_2\!\left(F(x)h_H(x)e^{2\pi i(u+v)x}\right).
$$
The subtraction is $O(1/H)$ uniformly by the pair mass bound.
The second moment of $V_i$ is uniformly bounded by the local count
bounds and rapid decay of $F$. For example, use a nonnegative
low-band majorant of $|F|$ with arbitrarily small Fourier support
constructed from translates over unit intervals, then square and expand.
The second moment of $W_i$ is $O(1/H)$ in the height limit by the same
two- and three-label calculation used for $U_{i,m}$, now centered at
$(v,-v)$ in cycles. Cauchy–Schwarz proves the assertion.
For $v=0$ replace $W_i$ by $W_i-1$ in the estimate, giving comparison to $A_{2,T}(2\pi u)$ instead.

## Verification boundary

Lean checks injectivity on one phase period given distinct offsets, the
rectangular rank, the normalized squared-minor law, the signed deletion
identity and moment bounds, the elementary phase comparisons and the
split-frequency inequality. The restriction to the actual dyadic windows,
integration in height, restricted-correlation inputs, strict upper bounds,
Poisson comparison and broadened triple limit are paper deductions.
Neither the fixed exterior sign nor GUE has been proved.
