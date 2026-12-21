# The prime determinant and the sine–Palm first gap

## Result and remaining question

Let $P_T$ be the dyadic empirical law of the unfolded gap to the next
occurrence and let $Q$ be the first right gap of the unit intensity
sine process under its Palm measure. The test below includes ties.
Write $L=\log T$, $S(x)=\operatorname{sinc}(\pi x)$ with $S(0)=1$,
and $H(x)=1-S(x)^2$. For a probability law $\mu$ on $[0,\infty)$ put

$$
H_\mu(q)=\mathbb E_\mu H(qG),\qquad
A_T(q)=\mathbb E_{P_T} D_T(qG),
$$

where $D_T$ is the finite two-point prime determinant in Section 1.
The one number that remains to be controlled is

$$
\Delta_T=\int_0^\infty [H_Q(q)-A_T(q)]_+\,\frac{dq}{q^2}.
$$

The following conclusions have different proof status.

- **Lean, unconditional.** The integral of $A_T$ against $dq/q^2$
  tends to $\pi^2/3$. More strongly,
  $P_T\Rightarrow Q$ if and only if $\Delta_T\to0$. The integrated
  determinant approximation used to prove this has error $O(1/L)$.
- **Paper proof under RH.** Montgomery's small-support theorem implies
  $\limsup_{T\to\infty}\Delta_T<0.884$. This improves the trivial
  upper bound $\pi^2/3$. Lean verifies the final comparison with a common
  lower profile and the rational certificate, conditional on the analytic
  lower profile and its area. Sections 4–6 supply those inputs on paper.
- **Open.** Prove $\Delta_T\to0$ for the actual ordinates. The signed
  area limit alone holds even for comparison laws with the wrong shape.

The RH horizontal excess vanishes termwise since
$(\Re\rho-\sigma)_+=0$ for $\sigma\ge1/2$. The determinant here depends
on the **vertical order** of the occurrences. The only use of RH in the
paper estimate is through Montgomery's theorem. We assume neither
simplicity nor the pair correlation conjecture nor any GUE law for zeros.

## 1. Conventions and the exact determinant

Order all positive ordinates with analytic multiplicity. For each start
$T<\gamma_j\le 2T$ use the gap

$$
G_j=\frac{L}{2\pi}(\gamma_{j+1}-\gamma_j).
$$

Give each of the $M=N(2T)-N(T)$ starts mass $1/M$. This is the convention
of [dyadicLaw](Analysis/DyadicFirstGapContourTransform.lean). It keeps
the outgoing gap at the last start. Removing just that start changes the
mean of every bounded test by at most $2\|f\|_\infty/M$, so the weak limit
is the same for the internal-pair convention. We use
[dyadicLaw_mean](Analysis/SinePalmDilationModel.lean) for
$\mathbb E_{P_T}G\to1$, including the outgoing gap. The
[model](Analysis/SinePalmMarginal.lean) has mean one and no atom at zero.

Let $w_p=\log p/(pL)$ and $x_p=\log p/L$ for primes $p\le T$. Define

$$
K_T(h)=\sum_{p\le T}w_p e^{2\pi i h(x_p-1/2)},\qquad
D_T(h)=|K_T(0)|^2-|K_T(h)|^2 .
$$

The finite diagonal must be retained. Expanding the determinant gives
the exact positive sum

$$
D_T(h)=\sum_{p,r\le T}w_pw_r\bigl(1-\cos(2\pi h(x_p-x_r))\bigr).
$$

In particular, $D_T(0)=0$ and tied occurrences cause no singularity.
See [rawDet_eq_cosPair](Analysis/PrimeGramCurvature.lean) and
[det_at_gap](Analysis/DyadicPrimeDeterminantError.lean).

## 2. All positive dilations with an absolute error inside the mean

There are absolute constants $A,B>0$ such that for all sufficiently
large $T$ and every $h\ge0$,

$$
|D_T(h)-H(h)|\le \frac{A}{L}H(h)+B H(h/L). \tag{1}
$$

**Proof.** For $0\le h\le1$, the double-angle identity for sine and
Jordan's inequality give
$H(h)\ge\sin^2(\pi h/2)\ge h^2$. For $h\ge1$, $|S(h)|\le1/(2h)$,
so $H(h)\ge1/2$. The earlier moving estimate gives
$|D_T(h)-H(h)|\ll h^2/L$ up to $h=1$. For $1\le h\le L$, write
$e=||K_T(h)|-|S(h)||\ll h/L$. The contribution from the two moduli
is bounded by $2|S(h)|e+e^2\ll 1/L+h^2/L^2$. The diagonal contributes
$O(1/L)$. For $h\ge L$ both determinants are bounded and $H(h/L)\ge1/2$.
These three bounds give (1).

The exact [dilation sum rule](Analysis/PalmDilation.lean) is

$$
\int_0^\infty H(qy)\frac{dq}{q^2}=\frac{\pi^2}{3}y
\qquad(y\ge0).
$$

It follows by the triangular Fourier representation of $S^2$.
Applying this identity at $y$ and $y/L$ to (1) and using Tonelli gives

$$
\int_0^\infty\mathbb E_\mu\left|D_T(qG)-H(qG)\right|
 \frac{dq}{q^2}\le\frac{(A+B)\pi^2}{3L}\mathbb E_\mu G. \tag{2}
$$

This holds for every nonnegative integrable gap law, which may change
with $T$. Retaining the decay of $S$ in the mixed term prevents a
$\log L$ loss. The integral includes $q\gg L$ and requires no second
moment. The Lean declarations are
[two_scale_bound](Analysis/PrimeDeterminantDilation.lean) and
[integrated_absolute_error and integrated_error](Analysis/PrimeDeterminantIntegrated.lean).

## 3. What the signed area recovers

Put $I_T=\int_0^\infty A_T(q)\,dq/q^2$. Equation (2) gives

$$
I_T=\frac{\pi^2}{3}\mathbb E_{P_T}G+O\!\left(\frac{\mathbb E_{P_T}G}{L}\right)
\longrightarrow\frac{\pi^2}{3}.
$$

A direct calculation also explains the limitation. Integrating each
cosine loss yields exactly
$I_T=\pi^2\mathbb E_{P_T}G\sum_{p,r\le T}w_pw_r|x_p-x_r|$.
This finite formula uses $\int_0^\infty(1-\cos u)\,du/u^2=\pi/2$.
For fixed $T$ the entire signed area depends only on the gap mean.
For example the deterministic law $\delta_1$ gives the same limiting
area and is distinct from the atomless sine–Palm law.

The identity $|z|=z+2[-z]_+$ now gives the exact balance

$$
\int_0^\infty |A_T(q)-H_Q(q)|\,\frac{dq}{q^2}
= I_T-\frac{\pi^2}{3}+2\Delta_T. \tag{3}
$$

Consequently the left side tends to zero exactly when $\Delta_T\to0$.
By (2) the same is true with $A_T$ replaced by $H_{P_T}$. To see why
this metric determines the gap law, set $C_\mu(q)=1-H_\mu(q)$.
For $q>0$ the modulus
$|C_\mu(q)-C_\mu(v)|\le4|q-v|/q$ is independent of the law.
A fixed nonzero discrepancy at any positive $q$ therefore costs positive
area on an interval. Pointwise convergence of these profiles identifies
the cosine transforms via

$$
\frac{d^2}{dq^2}\bigl(q^2 C_\mu(q)\bigr)
=2\int\cos(2\pi q y)\,d\mu(y).
$$

To justify inversion under convergence, one can first take a weakly
convergent subsequence by tightness from the bounded first moments and
then differentiate the common limiting profile. The second derivative
inside the integral is bounded by two, even at $y=0$. Cosine uniqueness
on $[0,\infty)$ identifies the subsequential limit. Conversely weak
convergence gives pointwise convergence of the bounded continuous
tests and the sum rule gives convergence of their nonnegative weighted
integrals. This implies $L^1$ convergence by the minimum identity.

Lean uses [PalmDilationInversion](Analysis/PalmDilationInversion.lean)
and the existing rational-dilation criterion in
[SinePalmDilationModel](Analysis/SinePalmDilationModel.lean).
The new [DyadicPrimePalmDeficit](Analysis/DyadicPrimePalmDeficit.lean)
contains `determinant_area_limit`, `determinant_balance` and `prime_deficit_iff_gap`.

## 4. A lower bound from the proved part of Montgomery's theorem

The rest of the argument is on paper, with the comparison step at the end
formalized. Let

$$
h(q)=\frac32-\frac{1}{2q}-\frac q6,\qquad a=\frac59 .
$$

For each fixed $a\le q\le1$ we show that

$$
\liminf_{T\to\infty} H_{P_T}(q)\ge h(q),\qquad H_Q(q)\ge h(q). \tag{4}
$$

**Zeta zeros under RH.** Write $F_X(u)$ for the sum of
$S^2(u(\gamma_i-\gamma_j)\log X/(2\pi))$ over all ordered occurrence
pairs with positive heights through $X$. By
[Montgomery (1973), Corollary 1, formula (6) and the remark following it](https://public.websites.umich.edu/~hlm/paircor1.pdf#page=2),
for fixed $0<u<1$ the unweighted sum satisfies

$$
F_X(u)/N(X)\longrightarrow 1/u+u/3.
$$

We must put the two prefixes on the same scale. The triangle transform gives

$$
u^2 F_X(u)=\int_{-u}^u (u-|v|)
   \left|\sum_{0<\gamma\le X}e^{iv\gamma\log X}\right|^2\,dv.
$$

Thus $u^2F_X(u)$ is increasing. Set $u_T=q\log T/\log(2T)<q$.
We have $F_{2T}(u_T)\le(q/u_T)^2F_{2T}(q)$ with $q/u_T\to1$.
In $F_{2T}(u_T)-F_T(q)$ retain the $M$ new label diagonals
and both orientations of the $M-1$ internal adjacent pairs. The cross
pairs with the earlier prefix are nonnegative. The outgoing gap adds
at most one to the one-sided sample sum. Therefore

$$
M+2M C_{P_T}(q)-2\le F_{2T}(u_T)-F_T(q).
$$

Since $N(2T)/M\to2$ and $N(T)/M\to1$, we get
$\limsup C_{P_T}(q)\le(1/q+q/3-1)/2$. Distinct labels at a tied
height are still counted. The uniform profile modulus from Section 3
allows $q\uparrow1$ after the height limit.

**Sine–Palm model.** In the unit intensity sine process, the reduced
Palm intensity at $x$ is $1-S(x)^2$ by the
[reduced Palm kernel formula, Møller and O'Reilly, Section 2.1.3, (3)](https://arxiv.org/pdf/1806.07347#page=6).
The first positive point contributes at most the entire positive-point sum
for the nonnegative test $S(qx)^2$. Hence for $0<q\le1$,

$$
C_Q(q)\le\int_0^\infty S(qx)^2(1-S(x)^2)\,dx
=\frac12\left(\frac1q-1+\frac q3\right).
$$

For the last equality, the Fourier transform of $S^2$ with frequency in
cycles is $(1-|v|)_+$. The full-line cross integral equals
$2\int_0^q(1-v/q)(1-v)\,dv/q=1-q/3$. The model calculation
uses no assumption on the statistics of the zeta zeros.

## 5. Extend the lower bound to the two tails

### Small dilations

Put $f(y)=1-(\sin y/y)^2$ with $f(0)=0$. We claim

$$
f(y)-\frac{y}{2}f'(y)\ \ge\ \frac25 f(y)^2,\qquad y>0. \tag{5}
$$

For $r=\sin y/y$ the left side is $1+r\cos y-2r^2$.
When $y\ge\pi$ it is at least $1-1/\pi-2/\pi^2>2/5$.
For $0<y\le\pi$ put $d(y)=2y+y\cos y-3\sin y$. Since
$d'''(y)=y\sin y$ and $d(0)=d'(0)=d''(0)=0$,

$$
\frac{d(y)}{y}=\frac1{2y}\int_0^y(y-u)^2 u\sin u\,du
\ge\frac{y^4}{60}(1-y^2/21).
$$

Here $\sin u\ge u-u^3/6$. The alternating Taylor bound through degree
seven and $y^2<10$ also give

$$
0\le1-r\le\frac{y^2}{6}
\left(1-\frac{y^2}{20}+\frac{y^4}{840}\right)
\le\frac{y^2}{6}(1-y^2/30).
$$

As $1-y^2/21\ge(1-y^2/30)^2$ on this range,
$d(y)/y\ge3(1-r)^2/5$. It follows that

$$
1+r\cos y-2r^2=(1-r)^2+r\,d(y)/y
\ge (1-r)^2(1+3r/5)
\ge \frac25(1-r^2)^2.
$$

For the last step use $3-r-2r^2=(1-r)(3+2r)\ge0$.
This proves (5). Integrate $(y^2/f(y))'\ge4y/5$ from $\theta y$ to $y$
to obtain for $0<\theta\le1$

$$
f(\theta y)\ge
\frac{\theta^2 f(y)}{1-(2/5)(1-\theta^2) f(y)}.
$$

At $y=0$ both sides vanish. The right side is increasing and convex in
$f(y)\in[0,1]$. Apply Jensen with $y=\pi aG$ and use (4) at $a$.
For $0<q<a$, put $\theta=q/a$, $h_a=h(a)=137/270$ and $B=2h_a/5=137/675$.
A common lower bound for $H_Q(q)$ and $\liminf H_{P_T}(q)$ is

$$
\ell(q)=\frac{\theta^2 h_a}{1-B(1-\theta^2)}.
$$

### Large dilations

For $q\ge1$ put

$$
b(q)=\min\left\{\frac{1}{(1+\pi)^2},\frac{16}{9\pi^2q^2}\right\}.
$$

For every $x\ge0$,

$$
H(qx)\ge (1-b(q))H(x).
$$

Indeed $S$ decreases on $[0,1]$ by the sign of
$\sin t-t\cos t$ for $0\le t\le\pi$. If $qx\le1$ this suffices.
For $z\ge1$, $|S(z)|\le\min(1,\pi(z-1))/(\pi z)\le1/(1+\pi)$.
So when $qx>1$ and $x\le3/4$, we still have
$|S(qx)|\le S(3/4)=2\sqrt2/(3\pi)\le S(x)$.
If $x>3/4$ and $qx>1$, the sidelobe estimate and
$|S(qx)|\le1/(\pi qx)$ give $S(qx)^2\le b(q)$, as required.
Using (4) at one gives the common lower bound $\ell(q)=(1-b(q))5/6$
for $q>1$. On $[a,1]$ set $\ell(q)=h(q)$.

## 6. Integrating the overlap

By (2) we may replace $A_T$ in the shortfall by $H_{P_T}$ at a cost
$O(1/L)$. Equivalently the fixed-dilation moving estimate gives
$A_T(q)-H_{P_T}(q)\to0$ for each fixed $q>0$, since the gap mean is bounded.
Use $A_T\ge0$ and apply Fatou to the common part
$\min(H_Q(q),A_T(q))/q^2$. Then

$$
\limsup_T \Delta_T\le\frac{\pi^2}{3}
-\int_0^\infty\ell(q)\frac{dq}{q^2}. \tag{6}
$$

Here are rational lower bounds for the three pieces of the overlap.

1. On $(0,a)$ expand $1/(1-z)\ge\sum_{j=0}^4z^j$ with $z=B(1-\theta^2)$.
   The integral is at least
   $$
   \frac{h_a}{a}\left(1+\frac{2B}{3}+\frac{8B^2}{15}
     +\frac{16B^3}{35}+\frac{128B^4}{315}\right)
   =\frac{10408160952220321}{9808823144531250}.
   $$
2. On $[a,1]$ the primitive is $-3/(2q)+1/(4q^2)-(\log q)/6$.
   Use $\log(9/5)<147/250$ to get a lower bound $271/500$.
   The exponential series at $147/250$ through degree five exceeds $9/5$.
3. On $(1,\infty)$ the two branches of $b$ meet at $k=4(1+\pi)/(3\pi)>1$.
   The integral is
   $$
   \frac56\left(1-\frac1{(1+\pi)^2}
      +\frac{2}{3k(1+\pi)^2}\right)
   \ge \frac{42742465}{53218458}.
   $$
   For the inequality replace $\pi$ by $157/50$ in both branches of
   $b$ before integrating. This increases their minimum.

Using $\pi<355/113$ in (6) gives

$$
\boxed{\limsup_T\Delta_T
\le\frac{2693088921377094809004059}{3047805825733130273437500}
<\frac{221}{250}=0.884.}
$$

The Lean theorem `CommonLower.deficit_bound` uses the **weighted** lower
profile $F(q)=\ell(q)/q^2$ on $q>0$. The value at zero is immaterial.
The paper derivation of this specific profile and its three integrals
is separate from the conditional Lean certificate
`deficit_lt_884_of_overlap`.

## 7. Where the proof stops

The loss in Section 4 has a concrete origin. The pair sum includes every
later rank. We only retained the immediate successor. For the model we
also bounded the first point by the sum over all positive points.
A bound on this discarded contribution, precise enough to match the
model, would give a stronger result. In particular, all that is needed
is $\liminf_T A_T(q)\ge H_Q(q)$ for every positive rational $q$,
by [first_dilation_iff_gap](Analysis/SinePalmDilationModel.lean) and the
fixed-dilation error. The common lower bound proved here is smaller.
Eliminating horizontal displacement does not control those other ranks.
