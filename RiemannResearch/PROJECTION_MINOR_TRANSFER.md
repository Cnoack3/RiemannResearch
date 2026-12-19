# Projection minors and transfer of local zeta correlations

This extends [the signed comparison](PARETO_VANDERMONDE.md) at
[ed02954](https://github.com/Cnoack3/RiemannResearch/commit/ed0295444687413989a45eb04a966afc8066c7ff).
The finite algebra is independent of zeta. The analytic application assumes RH
and simplicity, as in that note. The growing-rank comparison with sine remains open.

## 1. A single law on a fixed set of labels

Let $F$ be a complex $r\times n$ matrix of row rank $r$, $G=FF^*$,
$P=F^*G^{-1}F$, and $Q_0=I-P$. Thus $P=P^*=P^2$,
$\operatorname{tr}P=r$, and $d_i=(Q_0)_{ii}$ belongs to $[0,1]$ with
$\sum_i d_i=n-r$. Draw one set $D$ of retained labels for the whole block.
For $|S|=r$ the law is
$$
\Pr(D=S)=\frac{|\det F_{:,S}|^2}{\det G}=\det P_S .
$$
Indeed the ordered normalizer in `ordered_minors` is $r!\det G$.
All tuples with a repeated label have zero weight and each set has $r!$
orders. The last equality follows by taking determinants of the square factors.
The empty minor is one.

For a diagonal $Z=\operatorname{diag}(z_j)$, finite Cauchy–Binet and
Sylvester's determinant identity give
$$
\mathbb E_D\prod_{i\in D}(1+z_i)
=\frac{\det(G+FZF^*)}{\det G}
=\det(I+ZP)=\sum_A \det P_A\prod_{i\in A}z_i .
$$
The last step expands in rows, using the identity rows off $A$.
Coefficient comparison yields the full projection DPP law. Equivalently,
the real weights of `minor_law` alone suffice. Restrict the perturbation
to $A$ and take one common variable $z$ on it to obtain
$$
\mathbb E z^{|A\cap D|}=\det(I_A+(z-1)P_A),\qquad
\mathbb E z^{|A\setminus D|}=\det(zI_A+(1-z)P_A).
$$
For the second identity replace $z$ by $1/z$, multiply by $z^{|A|}$,
and extend to zero by continuity. Evaluating at zero gives
$$
\Pr(A\subseteq D)=\det P_A,\qquad
\Pr(A\cap D=\varnothing)=\det(I_A-P_A).
$$
In particular, the exact remainder in the union bound is
$$
1-\det P_A = \sum_{i\in A}d_i-\mathbb E(|A\setminus D|-1)_+
\ \in[0,\sum_{i\in A}d_i].
$$
Here the left side is the probability of at least one omission. The probability
of omitting *all* the labels is at most $\prod_{i\in A}d_i$ by Hadamard.

## 2. The local coupling

Let $\ell=\log T/(2\pi)$, $L=T\ell$, $u=(t-T)\ell$ uniform on $[0,L]$.
Use $x_i=(\gamma_i-T)\ell$ in $(-H,L+H]$, so $n\sim L$ by
Riemann–von Mangoldt for fixed $H$ or $0\le H=o(L)$.
Assume $D$ independent of $u$. Both processes use the same $u$ and
the same unfolding, with no dilation upon deletion. Write
$\Xi_u=\sum_i\delta_{x_i-u}$ and $\Xi^D_u=\sum_{i\in D}\delta_{x_i-u}$.
For a bounded measurable window $E$ take $H>\sup_E |y|$ to capture
the entire local configuration. For the finite comparison itself no
padding is needed. Put $A_u=\{i:x_i-u\in E\}$ and
$q_i=|[0,L]\cap(x_i-E)|/L$.

At a fixed center the full configuration is deterministic. For
$d_{\rm TV}=\sup_B|\mu(B)-\nu(B)|$ the conditional distance on $E$
is exactly $1-\det P_{A_u}$. The same identity holds after integration
for the joint laws including the center. Forgetting the center can only
decrease distance. Thus
$$
d_{\rm TV}(\mathcal L(\Xi|_E),\mathcal L(\Xi^D|_E))
\le\mathbb E_u(1-\det P_{A_u})\le\sum_i d_i q_i
\le |E|\frac{n-r}{L}.
$$
Cap the last bound at one. For a bounded measurable test multiply the
mismatch bound by the diameter of its range, at most twice its sup norm.
For a fixed retained set of size $r$ the conditional mismatch averaged
over centers is bounded by $\sum_{i\notin D}q_i\le |E|(n-r)/L$. Dependence among omissions
is immaterial. If one chooses the omitted set anew after seeing $u$,
the exposure argument can fail.

## 3. Exact factorial loss and the finite moment order

Use ordered distinct labels. For a complex weight $a_{\mathbf i}$ on such
$k$-tuples, $A(\mathbf i)=\{i_1,\ldots,i_k\}$, $n>0$, put
$$
L^P(a)=\frac1n\sum_{\mathbf i}^{\ne}a_{\mathbf i}\det P_{A(\mathbf i)},
\qquad b_i=\sum_{\mathbf j:\ i\in A(\mathbf j)}^{\ne}|a_{\mathbf j}|.
$$
The normalized full sum is $L^I(a)$. The expected restricted sum is
$L^P(a)$ including when $r<k$. With $M_A=|A\setminus D|$,
$$
L^I(a)-L^P(a)=\frac1n\sum_{\mathbf i}^{\ne}a_{\mathbf i}
\left(\sum_{j\in A(\mathbf i)}d_j-\mathbb E(M_{A(\mathbf i)}-1)_+\right).
$$
This preserves the signed weights. Taking absolute weights also bounds
the expectation of the absolute random difference. For
$\delta=(n-r)/n$ and any fixed real $p>1$, Hölder gives
$$
|L^I(a)-L^P(a)|\le\frac1n\sum_i d_i b_i
\le\delta^{1-1/p}\left(\frac1n\sum_i b_i^p\right)^{1/p},
$$
since $d_i^{p/(p-1)}\le d_i$. For any fixed deleted set replace $d_i$
by its indicator. The same estimate then holds pathwise for the block.

For a sliding factorial test $f$ on $\mathbb R^k$ use
$$
C_T^P(f)=\mathbb E_u\sum_{\mathbf i}^{\ne}
 f(x_{i_1}-u,\ldots,x_{i_k}-u)\det P_{A(\mathbf i)} .
$$
There is no extra $1/n$ here. Set $Q(y)=(1+y^2)^{-1}$ and
$$
W(u)=\sum_i Q(x_i-u),\quad B(u)=\sum_i d_i Q(x_i-u),\quad
C_f=\sup_y |f(y)|\prod_{a=1}^k(1+y_a^2).
$$
Every Schwartz test and every bounded compactly supported test has finite
$C_f$. Mark one omitted coordinate, then allow repetitions among the
others. Since $0\le B\le W$ and $\mathbb E B\le\pi n\delta/L$,
$$
|C_T^I(f)-C_T^P(f)|
\le k C_f\mathbb E[B W^{k-1}]
\le k C_f(\mathbb E B)^{1-1/p}
       \big(\mathbb E W^{\,1+p(k-1)}\big)^{1/p}.
$$
The last step splits $B=B^{1-1/p}B^{1/p}$. For $|f|\le M\mathbf1_{E^k}$
one can use $\mathbf1_E$ instead of $Q$, $M$ instead of $C_f$, and
$|E|$ instead of $\pi$. This gives the requested
$O_{k,p,E}(M\delta^{1-1/p})$. For $k=1$ just use $\mathbb E B$.
It suffices to know the ordinary count moment of order
$\lceil 1+p(k-1)\rceil$, or the next even integer if using even moments.

### Anchored tests on differences

For $a_{\mathbf i}=h(x_{i_2}-x_{i_1},\ldots,x_{i_k}-x_{i_1})$,
put $W_i=\sum_j Q(x_j-x_i)$. When a marked label occurs in slot $a$,
rewrite all differences relative to that slot. The transformation is
invertible linear, so Schwartz decay is preserved. Taking a maximum over
the $k$ transformed test seminorms gives $b_i\le kC_h^* W_i^{k-1}$.
For bounded compactly supported $h$ the same conclusion holds. This handles all marks,
including those other than the original anchor.

There is a one-moment cost to sampling at a site. For $v\in[x_i,x_i+1]$,
$W_i\le3W(v)$, since $1+(y+s)^2\le3(1+y^2)$ for $|s|\le1$.
These intervals overlap at most $2W(v)$ times. Thus for $a\ge0$,
$R\ge0$, with $J=[-H,L+H+1]$,
$$
\frac1n\sum_i W_i^a\mathbf1_{W_i>R}
\le\frac{2\cdot 3^a}{n}\int_J W(v)^{a+1}\mathbf1_{W(v)>R/3}\,dv.
$$
Using $a=p(k-1)$ and $R=0$ recovers the identical required moment order.
On $J$, cover physical centers by $[T/2,T]$, $[T,2T]$, $[2T,4T]$.
Their unfolding scales differ by bounded factors, so $Q$ at one scale
is bounded by a constant times $Q$ at another. The normalization is
harmless since $n\sim L$.

## 4. What the count inputs give

1. [Arias de Reyna and Rodgers, §5.3, Corollary 35](https://arxiv.org/pdf/2311.13441#page=27)
   give all fixed microscopic moments unconditionally. This suffices for
   every *fixed* $p$ above. For the weighted version, divide unfolded
   space into unit cells indexed by $j$ and apply Minkowski with weights
   $O((1+j^2)^{-1})$. For $|j|\le L/4$ the shifted centers on $J$ are
   covered by the three dyadic blocks just used, for all sufficiently
   large $T$. The remaining cells have at most
   $O(\log(2+T+|j|))=O(\log(2+|j|))$ zeros by the local
   Riemann–von Mangoldt bound and reflection. The weighted sum converges.
   Fixed-order constants by themselves do not justify taking $p$ to grow.
2. A uniform unconditional version follows from
   [Tsang's estimate as stated by Dobner, Lemma 6, (13)](https://arxiv.org/pdf/2101.01747#page=8).
   At $h=A/\log T$, the $2m$-th moment of the $S$ increment divided by
   $T$ is at most $(C_A m)^{2m}$ by that formula and Stirling.
   Riemann–von Mangoldt adds $O_A(1)$ to the increment. The cell argument
   gives $\|W\|_q\ll q$ for $q\ge2$. Taking an integer moment comparable
   to a small constant times $x$ gives $\Pr(W>x)\ll e^{-cx}$.
   Consequently the unrestricted-label rate is
   $O_{k,f}(\delta\log^{k-1}(e/\delta))$. In this unconditional count
   statement use labels with multiplicities. Fourier rank on distinct
   sites is a separate matter.
3. **Under RH**, [Rodgers, Theorem 1.1](https://arxiv.org/pdf/1502.05658#page=2)
   bounds the sum of $Q$ over *all* zeros, counting multiplicities, for
   uniform $t\in[T,2T]$ and all $T,x\ge2$. Its tail is
   $\ll\exp(-c x\log x)$ with absolute constants. It dominates $W$,
   and the dyadic covering gives the same form on $J$ with adjusted
   constants. Simplicity is unnecessary for this input.

For $0<\delta\le1$ write
$$
s=\log(e/\delta),\qquad R_\delta=\frac{s}{\log(e+s)} .
$$
Split the sliding bound at $W=R$:
$$
\mathbb E B W^{k-1}\le R^{k-1}\mathbb E B+
\mathbb E[W^k\mathbf1_{W>R}].
$$
The last term is at most $C_k e^{-c' R\log R}$ for $R\ge2$ by integrating
the tail, including $R^k\Pr(W>R)$. For the anchored sum split at
$W_i=R$ and use the preceding overlap bound with $a=k-1$. In both cases
$R=C R_\delta$ with $C$ sufficiently large makes the tail $O_k(\delta)$,
because $R_\delta\log R_\delta\sim s$ as $\delta\downarrow0$. The same
argument with $R=Cs$ gives the unconditional rate in item 2. We obtain
$$
\boxed{\quad
|C_T^I(f)-C_T^P(f)|+|L^I(h)-L^P(h)|
\ll_{k,f,h} \delta R_\delta^{\,k-1} .
\quad}
$$
Here $L^P(h)$ abbreviates the anchored statistic. Define the right side
to be zero for $\delta=0$. These are bounds within the same finite block,
uniform down to one omitted label. For order two the loss is
$O_h(\delta R_\delta)$, improving the square-root estimate. The same
bounds hold for the integrated absolute error with random deletion,
or pathwise after the average over centers for any particular deletion.

### Sharpness of the input and a linear option

The logarithmic factor cannot be discarded from a uniform inference
based only on the stated count tail. For integers $m\to\infty$ take
$n=\lceil\exp(m\log m)\rceil$, $L=n$, a unit lattice, and squeeze $m$
adjacent interior sites into a length $1/4$ interval about $u_0$,
keeping them distinct. Then $W(u)\le C+CmQ(u-u_0)$ and the tail above
$2C$ has probability $O(\sqrt m/n)$ up to $C(1+m)$, zero thereafter.
This implies the same $e^{-cx\log x}$ upper bound with a sufficiently
small absolute $c$. Delete one cluster label by a coordinate projection.
A fixed nonnegative smooth compact test equal to one on $[-1,1]^k$
loses at least $c_k m^{k-1}/n$ in the sliding average, from the marked
cluster tuples alone. Here $\delta=1/n$, $R_\delta\asymp m$. Taking
$n=\lceil e^m\rceil$ similarly tests the exponential input. These examples
address the logical strength of the tail bounds, not the occurrence of
such clusters among the zeros.

If $\max_i d_i\le C\delta$, directly summing the union bound gives
$kC\delta$ times the full absolute statistic, hence **linear** loss
for each fixed order. This extra property is realizable. The first $r$
rows of the unitary Fourier matrix on *label indices* have constant
diagonal $r/n$. There is also an option retaining the actual Fourier
evaluation functions with a changed atomic weight. Suppose every
$r$-column minor is nonzero, as for the Vandermonde choice, $0<r<n$.
On $\sum_i v_i=0$ minimize
$$
\Phi(v)=\log\sum_{|S|=r}|\det F_{:,S}|^2 e^{\sum_{i\in S}v_i}.
$$
For every nonzero vector in that hyperplane the largest $r$ entries
have strictly positive sum. Compactness on the unit sphere gives
coercivity for each fixed block, so a minimizer exists. Its gradient
is constant and sums to $r$. Differentiation shows that these entries
are exactly the inclusion probabilities of
$F\operatorname{diag}(e^{v_i/2})$. Thus $d_i=\delta$ for this modified
ensemble. No uniform conditioning of the scaling is asserted. For
$k\ge1$ the order of a linear bound is natural since
$1-\det P_A\ge\max_{i\in A} d_i=\delta$ for every nonempty $A$ in this
case. This rescaling changes the finite quotient. Neither equal leverage
nor a linear estimate for the original unscaled site matrix follows from it.

## 5. Removing block edges and changing test coordinates

For the full process of all zeros the compact-window statement is exact
once the padding contains the support. For a full sliding Schwartz test
and any padding $H_T\to\infty$, $H_T=o(L)$, the difference from the
padded full test is $O_{f,A}( (1+H_T)^{-A})$ for every $A>0$.
Indeed any excluded tuple has some $|x_i-u|\ge H_T$, so a stronger
Schwartz seminorm gives this factor times $\prod Q$. Use the uniform
$k$-th moment of the all-zero weighted count. For a fixed padding one
can instead truncate each coordinate at $R$: tails are uniformly
$O_{f,A}((1+R)^{-A})$. The compact discrepancy is confined to an
$O(R/L)$ proportion of centers at the ends and costs
$O_{R,f}(\log^k T/L)$ by the local count bound. Take $T$ to infinity
first. With fixed padding this is a separate $o(1)$ when passing to the
infinite configuration, never part of the finite deletion rate.

Define the difference test
$$
h_f(y_2,\ldots,y_k)=\int_\mathbb R f(s,s+y_2,\ldots,s+y_k)\,ds .
$$
It is Schwartz for Schwartz $f$, by an invertible linear change of
variables followed by integration. For any $P$ as above,
$$
C_T^P(f)=\frac nL L^P(h_f)+o(1) .
$$
For compact support in $[-R,R]^k$ integrate the anchor variable exactly.
Only tuples anchored within $R$ of an endpoint or outside $[0,L]$
can differ, and all other slots lie within $2R$ of that anchor.
For fixed $H$ the cost is $O_{R,H,f}(\log^k T/L)$.
For $H=o(L)$ use Cauchy–Schwarz on the anchors: the number in those
strips is $O((H+R)+\log T)=o(n)$ by Riemann–von Mangoldt, and the mean
of $W_i^{2(k-1)}$ is bounded by the overlap estimate. All minors lie
in $[0,1]$. For Schwartz tests truncate smoothly in growing boxes.
The residual seminorms for both $f$ and its integrated transform tend
to zero and the full absolute statistics are uniformly bounded. Conversely
every Schwartz $h$ arises by taking
$f(y)=g(y_1)h(y_2-y_1,\ldots,y_k-y_1)$ with $\int g=1$ and
$g\in C_c^\infty$. The same construction works with continuous compact
support. The sine integral transforms in exactly the same way by stationarity.

## 6. Growing-rank transfer theorem

**Conditional research reduction.** Assume RH and simplicity. At each
height take a single padded block with $H_T\ge0$ fixed or $o(L)$,
independent of the tests. For every fixed bounded $E$, the local
distance in total variation between the full padded process and the
all-zero process is $O_E(1/L)$, since discrepancies require centers
within $\sup_E |y|$ of an endpoint. Use any full-row-rank
$F_T$ independent of $u$, with $r_T/n_T\to1$. Both $r_T$ and $n_T$
then tend to infinity. Use
$$
S(v)=\frac{\sin\pi v}{\pi v},\quad S(0)=1,\qquad
K_\alpha(v)=\alpha S(\alpha v),\qquad
\mathcal S_{k,\alpha}(f)=\int_{\mathbb R^k} f(y)
     \det[K_\alpha(y_a-y_b)]_{a,b=1}^k\,dy .
$$
The following are equivalent.

1. The full local zero process has the sine correlations
   $\mathcal S_{k,1}(f)$ for every fixed $k\ge1$ and every continuous
   compact test.
2. The averaged retained minor statistics $C_T^{P_T}(f)$ converge to
   $\mathcal S_{k,1}(f)$ for every such order and test.
3. For every finite union $E$ of bounded half-open intervals with rational endpoints,
   the single signed quotient comparison holds:
   $$
   \lim_{T\to\infty}\mathbb E_u
   \frac{\det(G_T-2F_T J_{A_u}F_T^*)}{\det G_T}
      =\det(I-2S_E).
   $$
   Here $J_{A_u}$ is diagonal on labels, and $S_E$ is the unit sine
   operator restricted to $E$ on Lebesgue measure.
4. The full and retained point processes both converge locally in law
   to the unit sine process.

In items 1 and 2 one can use all Schwartz tests instead. One can also
use all anchored differences with target
$\int h(y)\det[S(y_a-y_b)]\,dy_2\cdots dy_k$ evaluated at $y_1=0$.
In all statements $k$ is fixed before the height limit. The theorem
makes no uniform claim for $k=k_T\to\infty$.

**Proof.** The deletion bound and edge estimates prove $1\Leftrightarrow2$.
Schwartz and anchored equivalences follow from §5 and uniform compact
approximation by smooth tests. For $2\Rightarrow3$ convergence for
$\mathbf1_{E^k}$ follows by approximating above and below, since
the sine measure has no mass on these boundaries. Put $N=N_D(E)$.
The exact parity series is
$$
\mathbb E(-1)^N=\sum_{j\ge0}\frac{(-2)^j}{j!}\mathbb E(N)_j,
\qquad (m)_j=m(m-1)\cdots(m-j+1).
$$
Its absolute tail past $b$ is bounded by
$\mathbb E[3^N\mathbf1_{N>b}]$ uniformly tending to zero, since
$N\le (1+\sup_E |y|^2)W$ and Rodgers gives all exponential moments.
For sine, Hadamard bounds the absolute series by $e^{2|E|}$.
The finite quotient equals the retained parity average by `minor_law`.
The sine series is the indicated Fredholm determinant. The same
domination works for bounded complex activities on a fixed window.
No unjustified interchange of a growing determinant and the height limit
is needed.

For $3\Rightarrow4$ the local coupling first transfers the parity
limits to the full process. For any fixed bounded rational interval
$I$, its full mean count tends to $|I|$ by averaging the individual
exposures, using $n/L\to1$ and trimming the ends by Riemann–von Mangoldt.
Indeed every site farther than $\sup_I |y|$ from the ends inside
$[0,L]$ has exposure $|I|/L$ and only $o(n)$ sites can be exceptional.
The full process here can equally use all zeros, by §5.

Partition $I$ into finitely many rational cells $I_b$ with mesh $\eta$.
For every subcollection, parity on its union is a character of the vector
of cell counts modulo two. Walsh inversion therefore gives convergence of
the entire parity vector. Write $O=\sum_b (N(I_b)\bmod 2)$. Then
$$
2\Pr(\exists b:N(I_b)\ge2)\le\mathbb E[N(I)-O]
\ \longrightarrow\ |I|-\mathbb E_{\rm sine} O
\le\sum_b\int_{I_b^2}(1-S(x-y)^2)\,dx\,dy .
$$
The last bound is at most $|I|\eta$ and even $O(|I|\eta^3)$ by
$1-S(z)^2\ll z^2$. Thus multiple occupancy disappears in the successive
limits, including any hidden even clusters. Replace each odd cell by one
atom at its midpoint. Off the collision event the change in a compact
continuous linear statistic is bounded by its modulus of continuity
at $\eta$ times $N(I)$, of bounded mean. Applying this to nonnegative
tests and their Laplace functionals yields local convergence in law.
The coupling gives the retained limit too. This argument uses finite
unions, not just parity of one interval at a time.

Finally $4\Rightarrow1$: compactly supported continuous factorial sums
are continuous at simple locally finite limits by matching the finitely
many atoms in a larger interval whose endpoints are avoided. A uniform
moment of order $k+1$ on that larger interval gives uniform integrability.
The sine process is simple, diffuse and has the displayed correlations.
This proves the equivalence. For related forms of the zeta GUE conjecture
see [Arias de Reyna and Rodgers, Theorem 2](https://arxiv.org/pdf/2311.13441).
The total variation estimate compares the two coupled atomic processes.
It does not give total variation convergence to sine. At finite height
pairs in the finite process have only finitely many possible differences.

### Two limits and the actual open comparison

Take $r=\lfloor\alpha n\rfloor$, $0<\alpha<1$, and let $P_{T,\alpha}$
come from one common row system for that block. Item 1 is equivalent to
$$
\lim_{\alpha\uparrow1}\limsup_{T\to\infty}
 |C_T^{P_{T,\alpha}}(f)-\mathcal S_{k,\alpha}(f)|=0
$$
for every fixed order and test. Equivalently it suffices to show for
every rational finite union $E$
$$
\boxed{\quad
\lim_{\alpha\uparrow1}\limsup_{T\to\infty}
\left|\mathbb E_u\frac{\det(G-2FJ_{A_u}F^*)}{\det G}
      -\det(I-2(K_\alpha)_E)\right|=0 .
\quad}
$$
Indeed $\delta\in[1-\alpha,1-\alpha+1/n)$, the deletion costs vanish
in these successive limits, and the sine targets are continuous in
$\alpha$ by the determinant bounds. Both assertions follow in each
direction by the triangle inequality and the preceding equivalence
applied to full statistics. No assertion at a fixed positive deletion
fraction is required. A fixed height matrix can be formed using the first
$r$ rows of an invertible unrestricted Pareto sample, choosing a
sufficient cutoff separately for each block. This is an existence
argument with no uniform estimate in the cutoff.

For the Fourier choice of the original note let $V=L+2H$ and use the
first $r$ frequencies on the circle of length $V$. The *continuum*
comparison has kernel, up to phase,
$\sin(\pi r v/V)/(V\sin(\pi v/V))$, with removable values at zero.
It tends locally uniformly to $K_\alpha(v)$. Gram positivity bounds
the absolute $j$-th Fredholm term by $(2r|E|/V)^j/j!$. Use padding
containing $E$ or discard the negligible cropped centers. Consequently
the box above is precisely the remaining averaged atomic versus continuum
signed quotient discrepancy. The constant and linear terms agree
asymptotically by the trace and exposure computation. The original note's
positive normalized Hilbert–Schmidt discrepancy for $G-I$ rules out an
argument assuming that discrepancy vanishes. Full rank alone just returns
the original labels. A unit lattice would satisfy the finite deletion
theorems while retaining its lattice differences.

### Known Fourier support at every fixed order under RH

The same argument removes a known band **at each fixed order**.
Use $\widehat h(\eta)=\int h(y)e^{-2\pi i y\cdot\eta}\,dy$ on the
$k-1$ differences. Set
$$
\Omega_k=\{\eta:|\eta_2+\cdots+\eta_k|+
                         \sum_{j=2}^k|\eta_j|<2\}.
$$
For $k\ge2$ and $h$ Schwartz or integrable with compact support, choose $\chi\in C_c^\infty(\Omega_k)$ equal to one on
any specified compact subset of the band, and let
$h_0=\mathcal F^{-1}(\chi\widehat h)$.
The translation-invariant lift has hyperplane frequency vector
$(-\sum\eta_j,\eta_2,\ldots,\eta_k)$. Symmetrize over slots if necessary.
The ordered sum and the sine integral are unchanged by this
symmetrization (a change of anchor has absolute Jacobian one).
A compact smooth extension off the hyperplane inside the same open
$\ell^1$ ball exists by a cutoff in the normal coordinate.

The restricted correlation theorem of
[Rudnick and Sarnak, Theorems 1.1–1.2](https://www.math.tau.ac.il/~rudnick/papers/RudnickSarnakCRAS1994.pdf#page=3)
therefore gives the full sine limit for $h_0$ under RH.
Specifically, use the height
factors $\mathbf1_{[1,2]}(\gamma_i/T)$ at scale $\ell_T$ in the
interval version of the theorem. The interval approximation under RH
appears in the [full paper, proof of Theorem 3.2, pp. 36–37](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/rudnick-sarnak.pdf#page=37).
The upper and lower smooth cutoffs there work for $[1,2]$ by translation
and dilation. The leading multiplier after division by $L$ is
$\int\mathbf1_{[1,2]}^k=1$. The delta mass at the mean coordinate
is precisely anchor integration in difference coordinates, since
$(s,y_2,\ldots,y_k)\mapsto(s,s+y_2,\ldots,s+y_k)$ has Jacobian one
and the mean has derivative one in $s$. Endpoint choices and padding
affect $o(n)$ sites and are harmless by the incident-mass argument of §5.

By deletion, the retained comparison for $h_0$ follows in either
rank limit. Thus one may subtract $h_0$ on both sides of every
fixed-order anchored comparison. At order two this is exactly the
open-band restriction $|\eta_2|<1$. For a compactly supported overlap
test with nonsmooth boundary the Fourier cutoff still gives a Schwartz
function, since its transform is smooth. This reduction does not say
that every frequency outside the band is unknown, or that a separate
theorem is needed for each coefficient. The one signed comparison for
finite unions suffices. It encodes the actual unknown spatial law, which
no projection identity establishes.

### A finite error bound for joint count tests

The Walsh step also works with imperfect signed comparisons. Partition a
bounded interval $I$ into $m$ cells, and let $\varepsilon$ bound the
absolute discrepancy of every union parity between the retained process
and sine. Put $a=\big|\mathbb E N_D(I)-|I|\big|$ and
$B=\sum_b\int_{I_b^2}(1-S(x-y)^2)\,dx\,dy$.
The total variation distance between the two vectors of *counts*
on these cells is at most
$$
\frac{\sqrt{2^m-1}}{2}\varepsilon+\frac a2
    +\frac{m}{4}\varepsilon+B .
$$
Indeed, Parseval on the Boolean cube and Cauchy–Schwarz bound the distance
between the parity vectors by the first term. The empty character has
zero error. Each singleton parity changes the expectation of its odd-cell
indicator by at most $\varepsilon/2$. Thus the retained collision
probability is at most $(a+m\varepsilon/2+B)/2$ and the sine collision
probability at most $B/2$. Couple each count vector to its own parity
vector. For the *full* count vector versus sine add at most
$|I|(n-r)/L$ by §2. The same estimate holds for any coarsening.
For example $1-S(z)^2\le\pi^2z^2/3$ by averaging
$1-\cos(2\pi z(s-t))$ over the unit square, whence
$B\le\pi^2|I|\eta^3/18$. This quantifies exactly what a uniform
signed comparison on a finite partition would buy.

## 7. Scope of the formal statements

[GramProjectionDeletion](Analysis/GramProjectionDeletion.lean) uses the
ordered law from [GramDeletion](Analysis/GramDeletion.lean) in the
namespace `RiemannResearch.Analysis.VandermondeParity`.

- `retained_pgf`, `omitted_pgf`, `projection_inclusion` and
  `projection_avoidance` identify the principal determinants.
- `gramDefect_diagonal`, `sum_gramDefect`, `lost_bounds` and
  `gram_local_coupling` control the probability of a mismatch by
  measurable site exposures. Passing from that probability to total
  variation of point process laws is the coupling argument of §2.
- `factorial_identity`, `factorial_charge` and `factorial_holder` apply
  to any finite family of complex weights indexed by arbitrary objects
  with an attached finite set of labels. For order $k$ take ordered
  injections $a:\{1,\ldots,k\}\to\{1,\ldots,n\}$, attach their images
  and give each its test value. Multiple tuples can have the same image.
- `GramTest.normalized_bound` and `GramTest.growing_rank_iff` use the
  actual projected determinants and an eventual bound on the uniform
  label moment of incident mass. The finite index type, sizes and
  matrices may all vary along the filter. For a sliding statistic one
  can absorb $n$ times the center-averaged test into each weight.

The moment input from the literature, its optimization, the Schwartz and
boundary arguments, the Walsh step and the zeta/sine specialization
are paper proofs. The transfer theorem supplies no provider of the open
signed comparison.
