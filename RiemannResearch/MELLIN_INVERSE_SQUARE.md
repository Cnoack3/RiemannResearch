# Mellin majority at degree 1.687 log X

The question is whether RH and GRH imply $E_d(X)\ge X^{-2}$ on unbounded
windows when $d$ is eventually odd and $d/\log X\to 1687/1000$.
**Open.** Below, the threshold equivalence is unconditional. A localized
sieve proves $E_d(X)\ge X^{-18}$ on **every** sufficiently large window.
A separate GRH calculation recovers the entire expected main term as a
positive projection. Its signed remainder can still cancel the main term.

[Lean source](Analysis/MellinInverseSquare.lean) covers the finite
inequalities and equivalence in §1 and the finite quarter-density expansion
in §3. The sieve, asymptotics and comparison example are paper arguments.
The problem and preliminary cofinal estimate come from the supplied
*Mellin_Window_Lower_Bounds.pdf*, §§1–2. For the Fourier normalization see
[Mellin window majority](MELLIN_WINDOW_MAJORITY.md).

## 1. An explicit sufficient degree for the inverse-square test

Use $P=[X,9X/8]\cap\mathbb P$, $u=X\log(q/p)$,
$r(u)=\operatorname{sinc}^4(\pi(u-2)/2)$, with unnormalized sinc,
and $B_d(r)=\Pr\{\operatorname{Bin}(d,r)>d/2\}$. Write

$$
E_d(X)=\sum_{p,q\in P}\log p\log q\,B_d(r(u)).
$$

**Theorem.** If $X>2$, $\log X\ge 10^6$, $d$ is odd and
$d\ge(42/25)\log X$, then

$$
E_d(X)\ge X^{-2}\quad\Longleftrightarrow\quad
\exists p\in P,\ p+2\in P.
$$

The large numerical cutoff makes the elementary budget convenient.
For $t\ge1$ the binomial theorem gives $B_d(r)\le[(1+(t^2-1)r)/t]^d$.
If $q\ge p$, integrating $X/s$ gives $8(q-p)/9\le u\le q-p$.
For gap four, $v=\pi(u-2)/2\in[7\pi/9,\pi]$.
Thus $|\sin v|\le\pi-v$ gives $|\operatorname{sinc}v|\le2/7$.
Take $t=12$ to get $B_d\le6^{-d}$.
Except for gaps two, four and zero, oddness of the primes gives
$|u-2|\ge10/3$, using reversed coordinates for $q<p$.
Now $|v|\ge5$ and $t=24$ gives $B_d\le12^{-d}$. The diagonal vanishes.

At most one site per row has gap four. With no twins we obtain

$$
E_d(X)\le (2\log X)^2\left(2X\,6^{-d}+4X^2\,12^{-d}\right).
$$

Put $L=\log X$. The elementary inequality $\log(L/1000)\le L/1000-1$
gives $\log(2L)\le L/500$ in the stated range. Using $\log6>34/19$,
$\log12>12/5$, we get $4X^3(2L)^2<6^d$ and
$8X^4(2L)^2<12^d$. Each term in the bound is below $X^{-2}/2$.
Conversely the existing twin loss bound gives $1-r\le7/64$.
By complementarity and the tilt $t=2$, each twin contributes at least
$L^2(1-(85/128)^d)\ge (43/128)L^2$.

The asymptotic schedule eventually satisfies the degree condition.
An unbounded sequence of threshold crossings therefore gives unbounded
twin starts. In the reverse direction take $X=p$ for each twin start
$p\ge16$. This proves the exact equivalence for an arbitrary such schedule.
The argument does not assert that a crossing takes place.

## 2. An independent lower bound for all sufficiently large X

Let $H=246$, $t_0=H/(H-1)$ and
$r_*=(2/(\pi(H-3)))^4$. We prove

$$
\liminf_{X\to\infty}\frac{\log E_{d(X)}(X)}{\log X}
\ \ge\ 1+\frac{1.687}{2}\log(4r_*(1-r_*))\ > -18 .
$$

**Localization of the sieve.** For each fixed $1<a<b<9/8$,
there are at least $X^{1-o(1)}$ prime pairs $p,p+h$ in $[aX,bX]$
with $2\le h\le H$ even, counted across these gaps. Here we need the
weighted argument in [Polymath8b](https://arxiv.org/pdf/1407.4897),
Lemma 3.4, Theorems 3.5(i), 3.6(i), 3.12(i), 3.13(i), §5.3 and Figure 1.
The bare liminf theorem for prime gaps would be insufficient.

Use the admissible 50-tuple in Figure 1, $\vartheta=0.4999$,
$\varepsilon=1/25$. We have $1+\varepsilon<1/\vartheta$ and
$M_{50,\varepsilon}>4.0043>2/\vartheta$. Keep $X$ as the scale of all
weights. Restrict translates to $[aX,bX-H]$. In Theorem 3.6(i) the
progression counts become $(b-a)X/m+O_H(1)$ for modulus $m$.
The same support inequality $(1+\varepsilon)\vartheta<1$ keeps their
total error negligible. In §5.3 the pointwise minorant (91) still holds
on the restricted interval. The applications of Theorem 3.5(i) use
progression estimates below a fixed exponent less than $1/2$. Apply
maximal Bombieri–Vinogradov at both shifted endpoints, using the same
Cauchy–Schwarz treatment of divisor weights as in Theorem 3.5(i). Alternatively,
under the hypotheses of the question one can sum the uniform GRH errors
$O(\sqrt X\log^2 X)$ with the divisor multiplicities $X^{o(1)}$.
All coefficient integrals are unchanged and both leading terms acquire
the same factor $b-a$. Fixed endpoints and the bounded shifts contribute
only negligible errors. The strict surplus survives the smooth
approximations in §5.3, chosen once.

More explicitly, for the weight $\nu$ on the allowed class modulo $W$,
with $B=\varphi(W)\log X/W$ and $\theta$ equal to log on primes and
zero elsewhere, the restricted sum is

$$
\sum_n \nu(n)\left(\sum_{i=1}^{50}\theta(n+h_i)-\log(3X)\right)
\gg_{a,b}\frac{X\log X}{WB^{50}}=X^{1-o(1)}.
$$

Each fixed truncated divisor sum is $O(\tau(n+h_i))$, so the finite
weight in (18) has supremum $X^{o(1)}$. Positive summands require two
primes. One pair accounts for at most $50^2$ translates, proving the claim.

**One center for every gap.** At $p/X=t_0$ the limiting coordinate is
$u_0=h(1-1/H)$. For even $4\le h\le H$,

$$
|\sin(\pi(u_0-2)/2)|=\sin(\pi h/(2H))\ge h/H,\qquad
0<u_0-2\le(h/H)(H-3).
$$

The sinc magnitude is at least $2/(\pi(H-3))$.
For $h=2$ it is at least $2/\pi$ by concavity. For any fixed
$0<r'<r_*$, choose $[a,b]$ sufficiently close to $t_0$ and containing it
in its interior. Since there are only finitely many gaps and
$X\log(1+h/p)=h/(p/X)+O_H(1/X)$, all the selected pairs have $r\ge r'$.
The interval is fixed before taking $X$ large.

Monotonicity of the binomial tail and its first term, for $d=2m+1$, give

$$
B_d(r)\ge {2m+1\choose m+1}(r')^{m+1}(1-r')^m
\ge \frac{r'}{2m+1}[4r'(1-r')]^m.
$$

Sum over the pairs, take the liminf, then let $r'\uparrow r_*$. The lower
exponent is about $-17.88790$. For a rational check take $r'=384^{-4}<r_*$
by $\pi<22/7$. Then $4r'(1-r')>1/5500000000$ and
$(271/100)^{45}>5500000000^2$. Since $e>271/100$ the exponent exceeds
$1-1.687(45/4)=-17.97875$. This proves the all-window bound.
It gives no control on which gap provides the pairs.

## 3. GRH gives a positive projection of the predicted size

Here $T$ counts twin starts **without** logarithmic weights.
Write $I=[X,9X/8-2]\cap\mathbb Z$, $Y=X/8$, $L=\log X$ and

$$
\mathfrak S_2=\prod_\ell\frac{1-\nu_\ell/\ell}{(1-1/\ell)^2},
\qquad \nu_2=1,\quad \nu_\ell=2\ (\ell>2),\qquad
Z=\frac{\mathfrak S_2Y}{L^2},
$$

where $\ell$ ranges over primes. All estimates are as $X\to\infty$.
Set $R=\lfloor X^{1/4}/L\rfloor$. Define, with $c_d$ the Ramanujan sum,

$$
G=\sum_{d\le R}\frac{\mu^2(d)}{\varphi(d)},\qquad
A(n)=\frac1G\sum_{d\le R}\frac{\mu(d)c_d(n)}{\varphi(d)},\qquad
w(n)=A(n)A(n+2).
$$

For primes $p>R$, $A(p)=1$. On $I$ let $P_0,P_2$ be the indicators of
$n,n+2$ being prime, respectively, and put

$$
M=\sum_I w^2,\quad L_j=\sum_I w^2 P_j,\qquad
T=\sum_I w^2 P_0P_2.
$$

The last equality holds exactly since $w=1$ on twins. The use of $M$ here
is local to this section. It denotes the total square weight.

**Projection theorem under GRH.** One has

$$
M\sim16Z,\qquad L_0\sim L_2\sim4Z.
$$

Consequently the component of $\langle wP_0,wP_2\rangle$ projected onto
the single direction $w$ equals $L_0L_2/M\sim Z$. Under the probability
law assigning mass $w(n)^2/M$ to $n$, write $\rho_X$ for the correlation
of the two indicators. They have nonzero variance for all large $X$.
Exactly,

$$
T=\frac{L_0L_2}{M}+
 \frac{\sqrt{L_0L_2(M-L_0)(M-L_2)}}{M}\,\rho_X,
\qquad
\frac T Z=1+3\rho_X+o(1).
$$

The asymptotic uses $|\rho_X|\le1$. For just one twin the exact sign is
essential. The necessary and sufficient condition is

$$
\rho_X>-\sqrt{\frac{L_0L_2}{(M-L_0)(M-L_2)}}.
$$

For this choice of $R$ the right side of the strict test equals

$$
-\frac13+\frac{16}{9}\frac{\log L}{L}+O(1/L).
$$

In particular $\rho_X\ge -1/3+(16/9+\delta)(\log L)/L$ for any fixed
$\delta>0$ would give $T\gg_\delta Z(\log L)/L$ on those windows.
The cut at the limiting constant $-1/3$ loses a relevant lower-order term.
A fixed margin $\rho_X\ge-1/3+\delta$ on unbounded windows would yield
$T\gg_\delta Z$ there, a much stronger conclusion than the requested one.
A single twin only changes the correlation by order $1/Z$ at fixed
marginals. The asymptotic formula alone cannot detect that change.

An equivalent finite test avoids division and square roots. Define

$$
F=4(L_0+L_2)-M,\qquad
C=\sum_I w^2(4P_0-1)(4P_2-1).
$$

Expansion gives $16T=F+C$ and GRH gives $F\sim16Z$.
The Lean declarations `quarter_identity` and `inverse_square_of_quarter`
work for arbitrary real weights and any finite set of candidate starts.
The remaining inequality $C>-F$ on unbounded windows is open.

### Proof of the three estimates

For each prime $\ell$ let $x_\ell(n)=-c_\ell(n)/(\ell-1)$.
It is $-1$ when $\ell\mid n$ and $1/(\ell-1)$ otherwise. Multiplicativity
of Ramanujan sums and expansion of $x_\ell$ give

$$
A(n)=\sum_{e\le R,\ e\mid n}\lambda_e,\qquad
\lambda_e=\frac{\mu(e)e}{\varphi(e)G}
\sum_{\substack{k\le R/e\\(k,e)=1}}\frac{\mu^2(k)}{\varphi(k)} .
$$

For squarefree $e$, multiplying the inner sum by $e/\varphi(e)$ counts
the terms of $G$ indexed by $kf$ for $f\mid e$, without repetition.
Thus $|\lambda_e|\le1$. In $M$, expand four such divisor sums. Each
compatible system of congruences has its ordinary uniform density with
counting error $O(1)$, by CRT. The total error is $O(R^4)=o(Z)$.

In $L_0$, $A(n)=1$ on the primes being counted, leaving just two
divisor sums for $A(n+2)^2$. For $m=[e,f]\le R^2$ one needs primes
$n\equiv-2\bmod m$. A nonreduced class here contributes zero. Otherwise
the count is

$$
\frac{J}{\varphi(m)}+O(\sqrt X L),\qquad
J=\int_X^{9X/8-2}\frac{dt}{\log t}\sim Y/L .
$$

This follows by partial summation from the uniform GRH estimate for
$\theta(t;m,a)$, as recalled in [Hooley, ICM 1974, Eq. (3)](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1974.1/ICM1974.1.ocr.pdf#page=416).
For $L_2$ look at primes $n+2\equiv2\bmod m$ on the shifted interval
and use the correspondingly shifted integral. The total error for either
sum is $O((R/L)^2\sqrt X L)=O(Z/L)$. To see the saving here, note that

$$
\sum_{e\le R}|\lambda_e|
\le\frac1G\sum_{k\le R}\frac{\mu^2(k)}{\varphi(k)}
        \sum_{e\le R/k}\frac e{\varphi(e)}
\ll \frac R G\ll R/L.
$$

Indeed $e/\varphi(e)=\sum_{f\mid e}\mu^2(f)/\varphi(f)$ and
$\sum_f\mu^2(f)/(f\varphi(f))<\infty$ by the Euler product.
The estimate $G\sim\log R$ is justified below. The progression estimate
is the only GRH input.

The CRT main terms can now be evaluated by independent uniform residues
modulo each prime. For the prime-restricted sums take uniform residues
conditional on the prime variable being nonzero modulo that prime.
These are exact models for the main terms of the expanded sums, without
any independence assumption for actual primes.

Here are details of the Euler products to account for the sharp cutoffs.
For $M$, write $x=x_\ell(n),y=x_\ell(n+2)$ in the uniform local model.
The multivariate Dirichlet series for the four unnormalized factors has
local factor, with $z_i=\ell^{-s_i}$,

$$
D_\ell=\mathbb E[(1+x z_1)(1+x z_2)(1+y z_3)(1+y z_4)] .
$$

For odd $\ell$, $\mathbb Ex=\mathbb Ey=0$,
$\mathbb Ex^2=\mathbb Ey^2=1/(\ell-1)$, and
$\mathbb E|x|^i|y|^j=O(\ell^{-2})$ for $1\le i,j\le2$.
The last estimate follows by separating $n=0,-2$ from the other residues.
Multiplication by $(1-z_1z_2/\ell)(1-z_3z_4/\ell)$ therefore leaves
a polynomial whose nonconstant coefficients have absolute sum
$O(\ell^{-2})$. The prime 2 contributes a single finite factor. Thus after
extracting $\zeta(1+s_1+s_2)\zeta(1+s_3+s_4)$ the residual series has
absolutely summable coefficients $b(\mathbf d)$ at the origin, with sum

$$
\prod_\ell(1-1/\ell)^2\mathbb E[(1+x)^2(1+y)^2]=\mathfrak S_2 .
$$

Indeed $1+x$ equals $\ell/(\ell-1)$ on the nonzero residues and zero
at zero. Put $H(t)=\sum_{j\le t}1/j$ for $t\ge0$. The truncated raw sum
is exactly

$$
\sum_{\mathbf d} b(\mathbf d)
H(R/\max(d_1,d_2))\,H(R/\max(d_3,d_4)).
$$

Divide by $\log^2R$ and use dominated convergence. This yields
$(\mathfrak S_2+o(1))\log^2R$ before normalization.

For $L_0$, work with $y$ given $n\ne0\bmod\ell$.
For odd $\ell$ its mean is $-1/(\ell-1)^2$ and its second moment is
$1/\ell+O(\ell^{-2})$. Extracting one zeta factor leaves absolutely
summable coefficients whose sum is

$$
\prod_\ell(1-1/\ell)\mathbb E[(1+y)^2\mid n\ne0\bmod\ell]
=\mathfrak S_2.
$$

The same convolution argument gives $(\mathfrak S_2+o(1))\log R$,
and the change of shift gives the same result for $L_2$.
Finally $G\sim\log R$ follows by extracting $\zeta(1+s)$ from the local
factors $1+\ell^{-s}/(\ell-1)$, with residual product 1 at zero.
Dividing the first main term by $G^4$, and the two prime main terms by
$G^2$, gives $M\sim Y\mathfrak S_2/\log^2 R$ and
$L_j\sim Y\mathfrak S_2/(L\log R)$. Since $\log R\sim L/4$, this proves
the leading terms.

For the refined cut, the residual Euler products above have finite
absolute logarithmic moments. In fact, weighting coefficients by
$(d_1\cdots d_j)^{1/16}$ for $j=1,2,4$ still gives convergence, since
the local polynomial degrees are at most eight and the nonconstant
coefficient sum is $O(\ell^{-2})$. For $D\ge1$,
$|H(R/D)-\log R|\ll1+\log D$ even when $D>R$. The harmonic convolutions
therefore give errors $O(\log R)$ in the four-variable raw sum and
$O(1)$ in each of the others. The CRT error $O(R^4)$ is $O(Z/L)$,
and $J=(Y/L)(1+O(1/L))$ for either interval. Consequently

$$
\frac{L_j}{M}=\frac{\log R}{L}+O(1/L)
=\frac14-\frac{\log L}{L}+O(1/L).
$$

In the exact cut, replacing both marginals by $1/4-(\log L)/L$ costs
$O(1/L)$ by smoothness. Now expand $-t/(1-t)$ at $t=1/4$ to get the
stated correction. This computation does not bound $\rho_X$ itself.

## 4. A limitation of a zero-location argument

There is a useful comparison showing why the one-prime information above
does not by itself give strict positivity. It is an example among **weighted**
Euler products. The standard Dirichlet series have additional structure.

**Claim.** There are two sets of prime multiplicities $m_\pm(p)\in\{0,1,2\}$
with $m_++m_-=2$ pointwise and with no twins above 7 in either support.
For every Dirichlet character $\chi$ the products

$$
L_\pm(s,\chi)=\prod_p(1-\chi(p)p^{-s})^{-m_\pm(p)}
$$

continue meromorphically to $\Re s>0$, have exactly the zeros and poles
of $L(s,\chi)$ there including orders, and satisfy
$L_+(s,\chi)L_-(s,\chi)=L(s,\chi)^2$. Both can be chosen to preserve the
GRH scale for prime counts in progressions. Their single-prime Mellin
sums can also approximate the ordinary ones to square-root accuracy
up to logarithms throughout the detector band.

**Proof.** The prime edges $(p,p+2)$ above 7 are disjoint since one of
three successive odd integers is divisible by three. Put
$m_\pm=1\pm\Delta$ and $\Delta=0$ off these edges. Give each edge the
values $(\epsilon,-\epsilon)$ in order, for a sign $\epsilon$.
Group the edge starts in $[N,2N)$, $N=2^k$, by residue modulo
$D_k=\lfloor\sqrt k\rfloor!$. Within a class pair consecutive starts
(first and second, third and fourth, etc.) and give each pair opposite
signs. An unpaired last start can have either sign.

Fix a modulus $q$. Eventually $q\mid D_k$ and $D_k=2^{o(k)}$. In every
class, the values of $\chi(p)^j$ and $\chi(p+2)^j$ are each constant.
Complete pairs of starts cancel in any prefix, leaving at most one
start per class, plus at most a bounded number of straddling endpoints.
Summing dyadic blocks, for every $\eta>0$,

$$
\left|\sum_{p\le x}\Delta(p)\chi(p)^j\right|\ll_{q,\eta}x^\eta
\quad (j\ge1).
$$

Consequently
$K_\chi(s)=\sum_{j\ge1}j^{-1}\sum_p\Delta(p)\chi(p)^j p^{-js}$
is holomorphic on $\Re s>0$. On a compact subset with $\Re s\ge\sigma>0$,
use partial summation for finitely many $j$ and absolute convergence for
$j\sigma>2$. On $\Re s>1$ the Euler products are
$L(s,\chi)\exp(\pm K_\chi(s))$. This proves the continuation and
divisor claims.

For uniform control choose independent fair signs for the first edge of
each pair and each leftover edge, imposing the opposite sign on its
partner. In a dyadic block consider the prefix discrepancies

$$
\sum_{N\le p\le x}\Delta(p)b(p)p^{it}\log p,\qquad N\le x<2N,
$$

where $b$ is a residue indicator or a character modulo $q$. Endpoints
crossing the dyadic boundary cost $O(\log N)$. Otherwise these are sums
of independent signs with coefficients of modulus at most $4\log(2N+2)$
and at most $N$ signs. The elementary inequality
$\cosh u\le\exp(u^2/2)$ applied to the real and imaginary parts gives
a tail at $V$ bounded by $4\exp(-cV^2/(N\log^2 N))$ for an absolute $c>0$.

Use a mesh $N^{-2}$ on each unit interval $[j,j+1]$, $j\in\mathbb Z$.
Per $q,j$ there are $O(qN^3)$ tests including all integer cutoffs.
Take $V=C\sqrt N\log N\sqrt{\log(Nq(2+|j|))}$ with $C$ large. The union
bound is summable over $k,q,j$. The mesh error is
$O(N^{-1}\log^2N)$ by differentiation. Hence a sign choice exists giving
the bound simultaneously, with an enlarged constant for finitely many
exceptions. Summing dyadically gives
$O(\sqrt X\log X\sqrt{\log(Xq(2+|t|))})$ through $X$. In particular at
$t=0$, $q\le X$, the discrepancy is within the ordinary GRH error.
For $q=1$, $|t|\ll X\log X$, this also controls the whole physical
Mellin band at the same scale.

In §3, replace the indicators in the **linear** expressions $L_j$ by
the multiplicities times the indicators. For $q\le R^2$, partial summation
turns the additional log-weight discrepancy into $O(\sqrt X L^{1/2})$
for ordinary prime counts. Its total cost is $O((R/L)^2\sqrt X L^{1/2})=O(Z/L^{3/2})$, within the refined marginal error in §3. These modified
observables need not be Boolean. The analogous joint
sum is identically zero on large windows for either choice. Thus even
the predicted positive main term and exact twist zero divisors can
coexist with exact cancellation in this larger class. The comparison
changes the unit Euler multiplicities and does not supply the standard
functional equations. It gives no counterexample to any implication for
the actual primes. An argument for the requested lower bound still has
to use arithmetic information that distinguishes the actual joint sum.
