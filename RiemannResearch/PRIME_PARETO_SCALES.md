# Varying the Pareto width at consecutive zeta ordinates

## What is proved

Let $G$ denote the gap to the **next occurrence**, unfolded by
$L_T=\log T/(2\pi)$. Give equal weight to every start
$T<\gamma_i\le 2T$ and use its global successor. This gives $P_T$.
Tied labels contribute zero. Let $Q$ be the first right gap under
the unit-intensity sine Palm law. For $a>0$ write

$$
p_a(x)=\frac{x^2}{a^2+x^2},\quad f_a(x)=1-p_a(x),\quad
U_\mu(a)=\mathbb E_\mu p_a(G),\quad
\mathcal E_T=\int_0^\infty[U_Q(a)-U_{P_T}(a)]_+\,da .
$$

The normalization here is Lebesgue measure in the unfolded width.
The shortfall in [the earlier prime determinant note](PRIME_PALM_DEFICIT.md)
uses a different test function and integration weight.

* **Inversion.** The full gap law is equivalent to convergence of the
  calibrated readings at any set of squared widths $1+t$ with $t>0$
  accumulating at zero. The choice $t=1/n$ suffices.
* **One-sided criterion.** The gap law is equivalent to
  $\mathcal E_T\to0$, or to $\liminf_T U_{P_T}(a)\ge U_Q(a)$ for every
  fixed $a>0$.
* **Estimate on paper under RH.** Retaining all fixed successor ranks in
  Montgomery's small-support theorem gives
  $\limsup_T \mathcal E_T<0.266$. This is a positive upper bound.
  The comparison needed for the sine–Palm gap law remains open.

The inversion and area criteria are proved in
[PrimeParetoInversion](Analysis/PrimeParetoInversion.lean) and
[PrimeParetoArea](Analysis/PrimeParetoArea.lean).
The estimates for the actual zeros in Sections 3–6 use an external
theorem of Montgomery under RH. Simplicity, the pair correlation
conjecture and a GUE hypothesis for the zeros are never inputs.

## 1. From a prime pair to an arbitrary gap test

Fix any two distinct primes and let $b=\log(p/r)\ne0$. With
$d=\gamma_{i+1}-\gamma_i$ the physical width is $a/L_T$. The
[calibrated minor](Analysis/PrimePalmTwoRanks.lean) gives exactly

$$
\Re\int_{\mathbb R}e^{-2|x|}
\left(1-e^{i(2xL_T/(ab))\,db}\right)\,dx
=\frac{d^2}{(a/L_T)^2+d^2}=p_a(G).
$$

It is the normalized two-point Mellin determinant of the Pareto probes
at the two actual ordinates and real part $(1+a/L_T)/2$. On the prime
side the real integrand is the cosine loss obtained by dividing the
unordered Gram minor by $2w_pw_r$. On RH the prime columns are the
reweighted critical-line Pareto rows in the earlier note.

The cancellation of $b$ is exact. Averaging the calibrated expression
over many choices of the primes with weights summing to one leaves
the same reading. Changing $a$ gives new information about the gaps.
Changing the pair after calibration gives no further information.

For the inversion let $Y=(1+G^2)^{-1}$ and set
$R_n(t)=\mathbb E[Y^n/(1+G^2+t)]$. Then

$$
U_\mu(\sqrt{1+t})=1-(1+t)R_0(t),\qquad
R_n(0)-R_n(t)=tR_{n+1}(t),\qquad 0\le R_n(0)-R_n(t)\le t .
$$

The last estimate is uniform over all laws. Given convergence at the
specified $t$'s, take the height limit at fixed $t$ and then let $t$
approach zero. This gives convergence at zero, and the difference
identity then gives convergence of the next row at all the same fixed
$t$'s. Induction recovers every moment of $Y$, starting with
$R_0(0)=\mathbb E Y$. Polynomial approximation on $[0,1]$ gives weak
convergence of the compactified laws. If $O\subset\mathbb R$ is open,
the set $\{y>0:\sqrt{1/y-1}\in O\}$ is open with the real square root
extended by zero at negative arguments. Its preimage under $G\mapsto Y$
is $O$ on the nonnegative half-line. The open-set criterion gives
convergence of the gap laws, including their possible atom at zero.
The converse follows from bounded continuity of each test.

## 2. Exact area balance

For $g\ge0$ integration of $p_a(g)$ in $a$ gives $\pi g/2$.
This also holds for $g=0$. Tonelli gives the exact signed balance

$$
\int_0^\infty |U_{P_T}(a)-U_Q(a)|\,da
=\frac{\pi}{2}\left(\mathbb E_{P_T}G-1\right)+2\mathcal E_T .
$$

Both means are finite. The first tends to one by telescoping, and
the model mean is one. A difference $e>0$ at $a$ costs at least
$ae^2/16$ in absolute area. Indeed, for $b\ge a>0$ each reading changes
by at most $2(b-a)/a$ and on $[a,a+ae/8]$ at least $e/2$ remains.
Thus vanishing shortfall forces convergence at every width, and
Section 1 inverts the readings. The one-sided pointwise condition
implies vanishing shortfall by domination by the integrable $U_Q$.
Weak convergence in turn implies the pointwise condition.

## 3. A positive mixture of the proved pair tests

Use the Fourier transform with phase $e^{-2\pi i v x}$, and write
$S(x)=\operatorname{sinc}(\pi x)$, with $S(0)=1$. Fix $a>0$ and take

$$
M_a(x)= f_a(x)
\frac{\cosh(2\pi a)-\cos(2\pi x)}{\cosh(2\pi a)-1}.
$$

This majorizes $f_a$, agrees with it at integers and has value one at
zero. Since $\widehat f_a(v)=\pi a e^{-2\pi a |v|}$, the three
translated exponentials cancel outside $[-1,1]$ and

$$
\widehat M_a(v)=g(|v|),\qquad
g(v)=\pi a\frac{\sinh(2\pi a(1-v))}{\cosh(2\pi a)-1}
\quad(0\le v\le1).
$$

The identity $g(v)=-g'(1)(1-v)+\int_v^1(q-v)g''(q)\,dq$ implies

$$
M_a(x)=-g'(1)S(x)^2+\int_0^1 q^2g''(q)S(qx)^2\,dq .
$$

The coefficients are nonnegative, and evaluating at zero gives total
weight one. Every bandwidth needed here is at most one.

For $j\ge1$ write $R_j=G_1+\cdots+G_j$ for the span of $j$ consecutive
gaps. In the finite list of $m=N(2T)-N(T)$ gaps use cyclic shifts, so
$\mathbb E R_j=j\mathbb E G_1$. In the stationary model the same
expectation is $j$ by Palm invariance under the successor shift.
This follows by summing a bounded gap test over starts in $[0,R]$,
shifting by $j$ ranks, and dividing the boundary error of at most
$2j$ test norms by $R$. Use the [stationary Palm formula (15)](https://arxiv.org/pdf/1512.05871#page=14)
and truncate before passing to unbounded gap tests.

For each fixed $n$ and $0<q<1$, [Montgomery, Corollary 1, formula (6)](https://public.websites.umich.edu/~hlm/paircor1.pdf#page=2),
including his removal of the weight under RH, gives

$$
\limsup_T\sum_{j=1}^n\mathbb E_{P_T}S(qR_j)^2
\le\frac12(1/q-1+q/3).
$$

Here and below expectations involving several gaps use the indicated
rank coupling. For clarity, in the notation of Section 4 of
[the earlier note](PRIME_PALM_DEFICIT.md), subtract the two prefixes
at the same physical scale. With $u_T=q\log T/\log(2T)$, the exact
finite upper bound is
$(F_{2T}(u_T)-F_T(q)-m)/(2m)+n(n+1)/(2m)$ for $m\ge n$.
The last term allows the $j$ missing internal starts at rank $j$.
The two orientations and all distinct labels, including ties, are kept.
The triangle transform makes $v^2 F_X(v)$ increasing, so the change
from $u_T$ to $q$ in the larger prefix is harmless for this upper bound.
The endpoint $q=1$ follows by the uniform modulus of the squared sinc
test in its dilation, with $n$ still fixed.

For the model the same upper bound follows by summing over all positive
points with [reduced Palm intensity $1-S(x)^2$](https://arxiv.org/pdf/1806.07347#page=6).
The elementary triangle transform gives precisely
$\int_0^\infty S(qx)^2(1-S(x)^2)\,dx=(1/q-1+q/3)/2$.

Integrate against the positive mixture. For each fixed $n$ the
integrands on the sample side are bounded by $n$, so reverse Fatou
applies. There is no moving small-support assertion. For both laws
the upper bound for the sum of the first $n$ expected $M_a$ readings
is consequently

$$
B(a)=\int_0^\infty M_a(x)(1-S(x)^2)\,dx
=\frac12\left[\pi a\coth(\pi a)-
\frac{\cosh(2\pi a)-\sinh(2\pi a)/(2\pi a)}
     {\cosh(2\pi a)-1}\right].
$$

For the sample this is a limsup bound. The second term in brackets is
$2\int_0^1 (1-v)g(v)\,dv$.

## 4. Retaining the rank errors

For $j\ge1$ the exact tangent remainder is

$$
\Gamma_{a,j}(x)=f_a(x)-f_a(j)-f'_a(j)(x-j)
=\frac{a^2(x-j)^2(2jx+j^2-a^2)}
{(a^2+x^2)(a^2+j^2)^2}.
$$

It is nonnegative whenever $x\ge0$ and $j\ge a$.
For $0<a\le2$ keep rank one intact. At each higher rank take the
tangent at $j$. The linear terms vanish in the height limit for
each fixed $n$. Dropping the nonnegative remainders and $M_a-f_a$
gives an upper bound $B(a)-\sum_{j=2}^n f_a(j)$ for the first
$f_a$ reading. Only now send $n$ to infinity.

The uniformly convergent periodization of $M_a$ has all nonconstant
Fourier coefficients zero, including at $\pm1$. Evaluating it at zero
gives $1+2\sum_{j\ge1} f_a(j)=\pi a\coth(\pi a)$. Consequently, with
$U_*(a)=\min(U_Q(a),\liminf_T U_{P_T}(a))$,

$$
U_*(a)\ge \frac{1}{1+a^2}-\delta(a),\qquad
\delta(a)=\frac14\left(\frac{\coth(\pi a)}{\pi a}
                         -\operatorname{csch}^2(\pi a)\right).
$$

At $a=1$ this gives $U_*(1)>0.4219$. The first tangent also gives
$U_Q(1),\limsup_T U_{P_T}(1)\le1/2$. This interval alone does
not identify either reading.

### A coupled improvement at $b=8/5$

Put $A=b^2=64/25$ and abbreviate $\Gamma_j=\Gamma_{b,j}$. We claim
that for $x,y\ge0$,

$$
\Gamma_2(y)+\Gamma_3(x+y)\ge\frac16\Gamma_1(x).
$$

If $x\le39/50$ the right side is nonpositive. Otherwise it suffices
to take $y\le9/4$. Indeed both terms on the left increase beyond
that point, since $y\ge2$, $x+y\ge3$ and $f_b''(t)\ge0$ for $t\ge2$.

Write $\Gamma_j(t)=(t-j)^2/K_j(t)$ with
$K_j(t)=(A+j^2)^2(A+t^2)/(A(2jt+j^2-A))$. The relevant denominators
are now positive. We have $K_2(y)\le30$ by $y^2\le9y/4$. Write
$z=x+y$, $M=x+9/4>3$. Since $z\le M$ and $A\le M(9-A)/6$,
$A+z^2\le M(6z+9-A)/6$. Hence
$K_3(z)\le(35/4)M$. Finally,

$$
(2x-39/25)(6K_1(x)-30-(35/4)M)
=\frac{9763}{800}x^2-\frac{3429}{40}x+\frac{1535541}{10000}>0 .
$$

The discriminant is negative. Weighted Cauchy–Schwarz applied to
$x-1=(z-3)-(y-2)$ proves the claim.

Use $x=G_1$ and $y=G_2+G_3$. The latter has the rank-two distribution
by the shift argument. In the preceding proof with $n\ge3$, keep the
second and third rank remainders. Their sum pays at least one sixth
of the first remainder. The first remainder has expectation
$\mathbb E f_b(G)-f_b(1)+o(1)$, with zero error in the model.
Moving this term to the left gives

$$
U_*(b)\ge \frac1{1+b^2}-\frac67\delta(b)
\ge\frac1{1+b^2}-\frac6{7\cdot4\pi b}>\frac5{21}.
$$

The middle step uses $1-e^{-2t}\le2t$ for $t=\pi b$, and the final
strict inequality uses $\pi>157/50$.

## 5. Propagation and integration

For $a\ge b$ put $c=(a/b)^2$. The change of scale is exact,

$$
p_a(x)=\frac{p_b(x)}{c-(c-1)p_b(x)} .
$$

This is increasing and convex in $p_b(x)$ on $[0,1]$. Jensen gives
$U_*(a)\ge 1/(1+(5/4)a^2)$ from the bound at $b$. Apply Fatou to
$\min(U_Q,U_{P_T})$ and use $\int U_Q=\pi/2$ to obtain

$$
\limsup_T\mathcal E_T
\le\int_0^b\delta(a)\,da+\arctan(1/b)
-\int_b^\infty\frac{da}{1+(5/4)a^2}.
$$

Here is a rational certificate. Differentiate the periodization
identity of Section 4, which is legitimate on compact positive
intervals by comparison with $\sum j^{-2}$. This gives

$$
\delta(a)=\pi^{-2}\sum_{j\ge1}\frac{j^2}{(j^2+a^2)^2}.
$$

Keep the first eight corrections to the upper bound $1/j^2$ and use
$\sum_{j\ge1}1/j^2=\pi^2/6$. The integral through $b$ is at most

$$
\frac b6+\frac1{\pi^2}\sum_{j=1}^8
\left(\frac b{2(b^2+j^2)}+\frac{\arctan(b/j)}{2j}-\frac b{j^2}\right)
<\frac{1632}{10000}.
$$

To check this inequality use the respective upper bounds
$(101220,67475,48996,38051,30971,26061,22472,19740)/10^5$.
Use $1/\pi^2>(7/22)^2$ on the negative sum. All arctangent bounds,
including $\arctan(5/8)<5586/10000$, follow from the alternating
polynomial $\sum_{k=0}^{36}(-1)^k x^{2k+1}/(2k+1)$.
For $8/5$ first use $\arctan(8/5)=\pi/4+\arctan(3/13)$ and
$\pi<355/113$.

For $c=5/4$ the first six terms of the geometric expansion at infinity
give the lower bound

$$
\int_b^\infty\frac{da}{1+c a^2}
\ge\sum_{k=0}^5\frac{(-1)^k}{c^{k+1}b^{2k+1}(2k+1)}
=\frac{662566853}{1453326336}.
$$

Thus
$$
\boxed{\limsup_T\mathcal E_T
<\frac{1632+5586}{10000}-\frac{662566853}{1453326336}<0.266 .}
$$

## 6. The unresolved arithmetic comparison

For every finite $n$ the following is an identity for each window.
Let $d_j=\max(a,j)$ and put $T_j(x)=f_a(d_j)+f'_a(d_j)(x-d_j)$.
The expectation is over the same cyclic starts. Write

$$
\begin{aligned}
B_{T,n}&=\sum_{j=1}^n\mathbb E M_a(R_j),\\
C_{T,n}&=\sum_{j=1}^n\mathbb E (M_a-f_a)(R_j)
       +\sum_{j=2}^n\mathbb E\big(f_a(R_j)-T_j(R_j)\big).
\end{aligned}
$$

Then
$$
U_{P_T}(a)=1-B_{T,n}+C_{T,n}
+\sum_{j=2}^n T_j(j\mathbb E_{P_T}G).
$$

Both parts of $C_{T,n}$ are nonnegative, including for $a>2$.
Define $C_{Q,n}$ by the identical formula for the model. On the
model side, $B_{Q,n}\uparrow B(a)$ by summing over all positive points.
The tangent series converges since only finitely many $d_j$ differ
from $j$. The limits are taken at each fixed $a$.

One sufficient new estimate, with no uniformity in $a$ required, is

$$
\lim_{n\to\infty}\liminf_{T\to\infty} C_{T,n}
\ \ge\ \lim_{n\to\infty} C_{Q,n}
\qquad(a>0).
$$

Indeed use $\limsup_T B_{T,n}\le B(a)$ from Section 3, let the
height tend to infinity first and then let $n$ increase. This would
give Section 2's one-sided inequality. The coupled bound above pays
only part of this cost. The prime identity and the RH pair estimate
do not in this argument control the entire rank-dependent remainder.

## 7. Why the restricted pair information cannot finish the proof

There is a concrete obstruction to using just Section 3 and the
calibrated identity. Consider the stationary, randomly shifted
half-lattice sine process of [Lagarias and Rodgers, Theorem 4.7](https://arxiv.org/pdf/1905.12123#page=9).
This comparison process is simple. Its occupation probability is
$1/2$ at each lattice site. Condition on occupation of site zero and
let $P$ be the law of the next gap. The two-site determinant gives

$
P(G=1/2)=\frac12\left(1-\frac4{\pi^2}\right)>0 .
$

Its mean gap is one. To see this, partition according to the last
occupied site at or before zero, which exists almost surely by
[ergodicity, Lemma 5.2](https://arxiv.org/pdf/1905.12123#page=10).
Translation by $n$ sites gives
$1=\sum_{n\ge0}\frac12 P(G>n/2)=\mathbb E_P G$.

The pair calculation can be checked at the precise bandwidths used
above. Put $h(x)=S(qx)^2(1-S(x)^2)$ for $0<q\le1$. The expected
Palm sum over positive points is $\tfrac12\sum_{n\ge1}h(n/2)$ by
the two-site determinant. The transform of $h$ is continuous and
supported in $[-1-q,1+q]$. In particular it vanishes at every
nonzero even integer, including the endpoints when $q=1$.
Periodize at spacing $1/2$ and use the uniform convergence from
$h(x)=O_q((1+|x|)^{-2})$. Since $h$ is even and $h(0)=0$,

$
\frac12\sum_{n\ge1}h(n/2)=\int_0^\infty h(x)\,dx .
$

Thus even the **full** pair sums used here agree at every one of
these bandwidths, hence also for every $M_a$. The calibrated prime
identity applies pointwise to every gap of this process. Yet
$\int_0^\infty[U_Q-U_P]_+\,da>0$ by the proved
`deficit_pos_of_atom` and the displayed atom. In fact for this process
the limiting $C_{P,n}$ in Section 6 falls strictly below the model
at some width, because both full $B$ sums agree and the mean gaps
are equal. This isolates information that must come from further
properties of the actual zeros. The example concerns the inputs
used in the estimate and makes no claim about a realization by zeta.

## 8. Verification scope

The formal inversion works for arbitrary nonnegative gap laws.
The application to the actual dyadic law uses the library's occurrence
sample and sine–Palm target. The Lean statements about the integrated
shortfall use their first moments. The rank tangent identity, its
nonnegativity in the stated range, the pointwise three-gap coupling,
the convex supporting line and the rational comparisons are separate
Lean lemmas. The Fourier mixture, Montgomery and Palm comparisons,
rank averaging, periodization, transcendental bounds and resulting
numerical limsup estimate in Sections 3–6 are paper arguments.
The strict positivity of the shortfall for distinct equal-mean laws,
including the atomic obstruction, is proved in Lean. The application
to the half-lattice process in Section 7 is on paper.
