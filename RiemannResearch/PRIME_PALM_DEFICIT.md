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

**Prime–ordinate identities.** Under RH the prime determinant equals the
Gram determinant of explicitly reweighted Pareto rows at those same zeros
(Section 12). A single prime ratio calibrated by its logarithm recovers
the continuous two-point Mellin determinant exactly after integration.
The entire prime sum uses one common Gamma average, with uniform error
at most $10/\log T$ (Section 13).

The following conclusions have different proof status.

- **Lean, unconditional.** The integral of $A_T$ against $dq/q^2$
  tends to $\pi^2/3$. More strongly,
  $P_T\Rightarrow Q$ if and only if $\Delta_T\to0$. The integrated
  determinant approximation used to prove this has error $O(1/L)$.
- **Paper proof under RH.** Montgomery's small-support theorem implies
  $\limsup_{T\to\infty}\Delta_T<0.782$ using two successors and the split
  $\alpha=1/3$ in Section 8. Sections 4–6 give the original one-successor
  bound $0.884$. Lean verifies the three-point inequality and the
  comparison conditional on a common lower profile and its area. Section 9
  gives a direct bound for arbitrarily small fixed scales. Section 10
  allows any positive moving scale $q_T\to0$ using only the first gap
  moment and a fixed pair estimate. Section 11 gives the stronger
  unconditional lower bound $\pi^2/3$ using Fujii's gap moments.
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
later rank. There we only retained the immediate successor. For the model we
also bounded the first point by the sum over all positive points.
A bound on this discarded contribution, precise enough to match the
model, would give a stronger result. In particular, all that is needed
is $\liminf_T A_T(q)\ge H_Q(q)$ for every positive rational $q$,
by [first_dilation_iff_gap](Analysis/SinePalmDilationModel.lean) and the
fixed-dilation error. The common lower bound proved here is smaller.
Eliminating horizontal displacement does not control those other ranks.

## 8. A smaller split from the second successor

Under RH we can replace $a=5/9$ by $\alpha=1/3$ and obtain
$\limsup_T\Delta_T<391/500=0.782$. We retain every tied gap. The new
ingredient uses the span of **two** successive gaps in the same pair sum.
No independence of consecutive gaps is used.

### Two ranks in one pair sum

Use $G$ for a gap and $G'$ for the next one. For the empirical law
take the $M$ gaps of Section 1 and shift their indices cyclically to
obtain $G'$. For the sine–Palm model use the first two actual gaps to
the right of the origin. Write

$$
C=\mathbb E S(qG)^2,\qquad D=\mathbb E S(q(G+G'))^2.
$$

Here $D$ is a second-successor reading, distinct from the prime
determinant $D_T$. In both couplings $\mathbb E S(qG')^2=C$.
This is automatic for the cyclic shift. For the model apply the
[stationary Campbell formula (15)](https://arxiv.org/pdf/1512.05871#page=14) to the sums of the first and second gap
readings over starts in $[0,R]$ in the ordinary sine process.
The lists differ by at most two boundary terms. The expectations
are $R$ times the respective Palm expectations, so divide by $R$
and let $R\to\infty$. The reduced Palm kernel in Section 4 has void
probability on $(0,s]$ equal to the Fredholm survival function used
in [SinePalmMarginal](Analysis/SinePalmMarginal.lean). This identifies
the first marginal with $Q$.

For every fixed $0<q<1$ the pair bound becomes

$$
C+D\le 1-h(q)+o(1). \tag{7}
$$

For the empirical law an upper bound before taking limits is

$$
\frac{F_{2T}(u_T)-F_T(q)-M}{2M}+\frac3M.
$$

Indeed, for $M\ge 2$ there are $M-1$ internal first successors and
$M-2$ internal second successors. Each omitted one-sided test is at
most one, including the single artificial wrap. All retained ordered
pairs are different as pairs of labels. This proves (7) using the
same [Montgomery corollary](https://public.websites.umich.edu/~hlm/paircor1.pdf#page=2)
as in Section 4. For the model the first two points together contribute
at most the positive-point sum in Section 4, so the error is zero.

### A three-point Gram inequality

For real $x,y$ write $a=\operatorname{sinc}x$, $b=\operatorname{sinc}y$,
$c=a^2+b^2$, $d=\operatorname{sinc}(x+y)$ in radians. The exact identity

$$
\int_0^1 |a e^{itx}+b e^{-ity}-c|^2\,dt
=c+2abd-c^2
$$

implies $c^2\le c(1+|d|)$, hence $c\le 1+|d|$ even if $c=0$.
For any $r\ge0$ this gives the nonnegative remainder

$$
d^2-2r(c-1)+r^2=(|d|-r)^2+2r(1+|d|-c)\ge0.
$$

Set $x=\pi qG$, $y=\pi qG'$. Averaging gives
$D\ge 2r(2C-1)-r^2$. By (7) the common lower bound for
$\liminf_T H_{P_T}(q)$ and $H_Q(q)$ is now

$$
L_r(q)=\frac{h(q)+2r-r^2}{1+4r}. \tag{8}
$$

Taking $r=0$ recovers Section 4. The new anchor is

$$
h(1/3)=-1/18,\qquad
u=L_{6/11}(1/3)=1607/6930>0.
$$

More generally $r=1$ already gives a positive bound for
$(15-\sqrt{213})/2<q\le1$. This explains why the original positivity
threshold $(9-\sqrt{69})/2$ is avoidable. The split at $1/3$ is a
convenient rational choice. The estimates below include all $q>0$.

### The small-dilation area

There is additional slack in (5). In its proof for $0<y\le\pi$ put
$s=\sin y/y$. Then

$$
(1-s)^2(1+3s/5)-\frac25(1-s^2)^2-\frac18(1-s^2)^3
=\frac{(1-s)^4(5s^2+20s+19)}{40}\ge0.
$$

For $y\ge\pi$ use $|s\cos y|\le1/(2\pi)$, $s^2\le1/\pi^2$ and
$1-1/(2\pi)-2/\pi^2>21/40$. Thus on both ranges

$$
f(y)-\tfrac y2 f'(y)\ge\tfrac25 f(y)^2+\tfrac18 f(y)^3.
$$

Consequently $(y^2/f(y))'\ge4y/5+yf(y)/4$. Integrate from $\theta y$
to $y$, using $f(ty)\ge t^2 f(y)$ from Section 5. For $0<\theta\le1$
this gives

$$
f(\theta y)\ge
\frac{\theta^2 f(y)}
{1-\tfrac25(1-\theta^2)f(y)-\tfrac1{16}(1-\theta^4)f(y)^2}.
$$

The inequality extends to $y=0$. The right side is increasing and
convex in $f(y)\in[0,1]$ by its convergent series with nonnegative
coefficients. With $\theta=3q$, $B=2u/5$, $E=u^2/16$ and
$z=B(1-\theta^2)+E(1-\theta^4)$, Jensen supplies the lower profile
$\ell(q)=\theta^2 u/(1-z)$ on $(0,1/3)$. Using $1+z+z^2$ gives

$$
\int_0^{1/3}\ell(q)\frac{dq}{q^2}\ge
3u\left(1+\frac{2B}3+\frac{4E}5+\frac{8B^2}{15}
+\frac{128BE}{105}+\frac{32E^2}{45}\right)
=\frac{1427030418447045800543}{1917994772240316000000}.
$$

### The middle and large dilations

On $[1/3,1]$ use (8) and change variables to $v=1/q$.
Partition $[1,3]$ into eight equal intervals. From left to right use

$$
r=0,\ 0,\ 0,\ 1/20,\ 1/5,\ 3/10,\ 2/5,\ 1/2.
$$

On each interval $L_r(1/v)$ is concave because
$h(1/v)=3/2-v/2-1/(6v)$. Take its endpoint chord as the lower profile
in $v$. At a partition point either adjacent bound works. At $q=1/3$
use $u$ and at $q=1$ use $5/6$ by continuity as in Section 4. The
chords are nonnegative and their eight trapezoidal areas sum to
$1691279/1769040$.

For $q>1$ put $b(q)=\min(1/21,25/(16\pi^2q^2))$ and
$\ell(q)=(5/6)(1-b(q))$. To verify the sidelobe estimate, maximize
$(\sin t/t)^2$ on $[\pi,\infty)$. A positive maximum exists and has
$\tan t=t$, hence value $1/(1+t^2)$. Such a point has $t>\pi+4/3$.
Indeed, for $0\le v\le4/3$, $\tan v-v$ is increasing and at most
$13/3-4/3=3<\pi$, since the Taylor lower polynomial through degree
six gives $\cos(4/3)>3/13$. As $(\pi+4/3)^2>20$, the maximum is
less than $1/21$. Also $S(4/5)\ge(1-\pi^2/150)/4>1/\sqrt{21}$ by
$\sin t\ge t-t^3/6$. The argument of Section 5 with $4/5$ in place
of $3/4$ proves $H(qx)\ge(1-b(q))H(x)$ for all $x\ge0$. The branches
meet at $k=5\sqrt{21}/(4\pi)>1$, so the tail area is

$$
\frac56\left(1-\frac1{21}+\frac2{63k}\right)
\ge\frac{70006}{86625},
$$

using $\pi\ge157/50$ and $1/\sqrt{21}\ge12/55$.
Substitution in (6) gives

$$
\boxed{\limsup_T\Delta_T\le
\frac{(355/113)^2}{3}
-\frac{1427030418447045800543}{1917994772240316000000}
-\frac{1691279}{1769040}-\frac{70006}{86625}
<0.782.}
$$

[PrimePalmTwoRanks](Analysis/PrimePalmTwoRanks.lean) proves the Gram
inequality, the estimate for a coupled law given its two-rank budget,
the anchor arithmetic, the first-lobe cubic gain given the sine bound,
and the rational calculations. Its final comparison assumes the common
weighted profile and its area. The Montgomery and Palm inputs, dilation
and integral estimates above remain paper arguments. The estimate still
leaves the convergence $\Delta_T\to0$ open.

## 9. A direct lower bound at arbitrarily small fixed scales

A nonzero split is unnecessary for **positivity**. Here is a separate
paper argument which uses only the pair theorem at the scale in question.
For any fixed $0<q<1$ and integer $n\ge1$,

$$
\min\{H_Q(q),\liminf_T H_{P_T}(q)\}
\ \ge\
\frac{n-1+h(q)}{\sum_{j=1}^n j^2}.
$$

To see this let $R_j=G_1+\cdots+G_j$ for consecutive gaps with the
same conventions as in Section 8. Use the identity

$$
H(x)=\tfrac12\int_{-1}^1(1-|v|)
  |e^{2\pi i vx}-1|^2\,dv .
$$

Telescope the exponential along the partial sums and use finite
Cauchy–Schwarz to get $H(qR_j)\le j\sum_{i=1}^j H(qG_i)$ pointwise.
Every summand has the same expectation. Retaining ranks $1$ through
$n$ in the pair sum gives

$$
n-H_\mu(q)\sum_{j=1}^n j^2
\le \sum_{j=1}^n \mathbb E S(qR_j)^2
\le 1-h(q)+o(1).
$$

There are exactly $j$ missing internal starts at lag $j$ once $M\ge n$,
so the cyclic boundary allowance in the last estimate is at most
$n(n+1)/(2M)$. The model requires no allowance. This proves the claim.

In particular take $n=\lfloor1/q\rfloor$. Then
$n-1+h(q)=n+1/2-1/(2q)-q/6>n/2-q/6\ge n/3$.
Since $\sum_{j=1}^n j^2\le n^3$, the common lower bound is at least
$q^2/3$. This holds for each fixed $q>0$ up to one, with the endpoint
obtained by continuity. This rank argument alone does not justify a
scale $q=q(T)$ going to zero. The stronger area estimate in Section 8 still
uses its split at $1/3$.

## 10. Arbitrarily small moving dilations

Assume RH. For **every** $q_T>0$ tending to zero, however fast,

$$
\boxed{\liminf_{T\to\infty}\frac{A_T(q_T)}{q_T^2}
\ge \frac{9u}{1-2u/5-u^2/16}>2.3089,\qquad u=\frac{1607}{6930}.}
$$

Only the fixed dilation $1/3$ is needed from the pair theorem for this
claim. The shrinking scale occurs in the determinant and can be chosen
after seeing the gap list.

**Uniform transfer.** Keep the constants $A,B$ of (1). For sufficiently
large $T$, all $y\ge0$, $q>0$ and any real $p$ with
$p\le18$ and $pq^2\le H(qy)$,

$$
\frac{D_T(qy)}{q^2}\ \ge\
p-\frac{18A+(18+B\pi^2/3)y}{L}. \tag{9}
$$

For $y\ge L$ the right side is nonpositive. For $0\le y\le L$,
use $H(t)\le\pi^2t^2/3$ and $(y/L)^2\le y/L$. Equation (1) with
$L\ge A$ yields

$$
\frac{D_T(qy)}{q^2}\ge
(1-A/L)p-\frac{B\pi^2}{3}(y/L)^2,
$$

which suffices. This is the unconditional Lean theorem
[uniform_minorant](Analysis/PrimePalmTwoRanks.lean). In particular the
error in (9) averages to $O(1/L)$ without any gap second moment.

**Application.** For $0<q\le1/3$ define

$$
\Phi_q(s)=
\frac{9s}{1-\tfrac25(1-9q^2)s-\tfrac1{16}(1-81q^4)s^2},
\qquad 0\le s\le1.
$$

Take $p=\Phi_q(H(y/3))$. The denominator is at least $43/80$, so
$p\le720/43<18$. Section 8 gives $pq^2\le H(qy)$. Apply (9) and
Jensen to the increasing convex function $\Phi_q$. Uniformly over
$0<q\le1/3$ this proves

$$
\frac{A_T(q)}{q^2}\ge
\Phi_q(H_{P_T}(1/3))-O(1/L).
$$

Since $\liminf_T H_{P_T}(1/3)\ge u$, continuity at $q=0$ of the
displayed rational expression gives the stated moving lower bound.
For $H_{P_T}(q)$ and $H_Q(q)$ the same calculation applies directly
without the transfer error. Lean checks (9) and the final rational
comparison. The averaging and limiting argument here is on paper.

This controls one side of the normalized reading at small scales.
It does not identify the full profile at fixed scales or imply the
sine–Palm first-gap law.

## 11. What a shrinking scale measures with Fujii's moment bounds

For $m_j(T)=\mathbb E_{P_T}G^j$, the stronger statement is

$$
\boxed{\frac{A_T(q)}{q^2}
=\frac{\pi^2}{3}m_2(T)+O\!\left(\frac1{\log T}+q^2\right)
\quad(q>0).}
$$

The implied constant is independent of $q$. This paper consequence
of a published moment estimate needs no RH. It complements Section 10,
which uses no higher gap moments.

**Exact identity.** Put

$$
V_T=\tfrac12\sum_{p,r\le T}w_pw_r(x_p-x_r)^2,\qquad
c_T=4\pi^2 V_T,\qquad
R(t)=t^2/2-1+\cos t.
$$

For every $q>0$, the Section 1 cosine expansion gives

$$
c_T m_2(T)-\frac{A_T(q)}{q^2}
=\frac{1}{q^2}\mathbb E_{P_T}
\sum_{p,r\le T}w_pw_r R(2\pi qG(x_p-x_r)).
$$

Since $0\le R(t)\le t^4/24$ and $|x_p-x_r|\le1$,
the exact remainder lies between zero and
$(\pi^2/3)c_T q^2 m_4(T)$. There is no division by $G$.
For $M_j=\sum_{p\le T}w_p x_p^j$ one has $V_T=M_0 M_2-M_1^2$.
The [prime moment bounds](Analysis/PrimeGramMoments.lean) give
$M_j=1/(j+1)+O(1/L)$ for $j=0,1,2$. Hence
$c_T=\pi^2/3+O(1/L)$.

**External input.** Apply [Fujii (1975), Theorem 1](https://www.jstage.jst.go.jp/article/pjab1945/51/10/51_10_741/_pdf#page=1)
with $r=1$ and $k=2,4$. His sum uses $T<\gamma_n\le 2T$ and
$\gamma_{n+1}-\gamma_n$, with nondecreasing ordinates. It is normalized
by $N(T)$, whereas $P_T$ uses $M=N(2T)-N(T)$. Thus

$$
m_k(T)=\left(\frac{L}{2\pi}\right)^k\frac{N(T)}M
 S_{1,k}(T)=O(1)
$$

because $N(T)/M\to1$. This proves the displayed estimate. In particular
for every $q_T>0$ with $q_T\to0$,

$$
\liminf_T\frac{A_T(q_T)}{q_T^2}
=\frac{\pi^2}{3}\liminf_T m_2(T)
\ge\frac{\pi^2}{3},
$$

by $m_2(T)\ge m_1(T)^2$ and $m_1(T)\to1$.
This is a lower bound. There is no claim that the second moment tends
to one. At such scales the leading term sees only the second moment,
which cannot determine the gap distribution.

The Lean declarations `curvature_limit` and `scaled_second_moment` in
[PrimePalmTwoRanks](Analysis/PrimePalmTwoRanks.lean) establish the coefficient
limit and the two-sided remainder estimate for any law with the specified
integrability. Fujii's moment theorem and the asymptotic application to
the actual gaps are paper inputs and deductions.

## 12. Prime columns are reweighted Pareto rows at the ordinates

Three determinants occur here. The prime restriction of the reflected
Pareto rows gives an exact identity. The full residue determinant gives
a comparison on a moving window. Section 13 treats the continuous
Pareto–Mellin determinant by a positive average over dilations.

Let $\rho=\beta+i\gamma$, let $q$ be real, and put

$$
R_{\rho,q}(n)=\cosh((\beta-\tfrac12)\log(n+1))
              e^{iq\gamma\log(n+1)},\qquad
\nu_n=\frac1{(n+1)(n+2)}.
$$

This is the [reflected row](RH/ParetoReflectedGap.lean) with only the
ordinate dilated. Under RH, $R_{\rho,q}(p-1)=p^{iq\gamma}$. The exact
weight conversion at each prime is

$$
\nu_{p-1}\frac{(p+1)\log p}{L}=\frac{\log p}{pL}=w_p.
$$

Take the Gram matrix of the two columns for $\rho_i,\rho_j$ on the
prime sites $p-1$, $p\le T$, with these converted weights. With
$d=\gamma_j-\gamma_i$ and $G=Ld/(2\pi)$, its determinant is

$$
\left(\sum_p w_p\right)^2-\left|\sum_p w_p e^{iqd\log p}\right|^2
=D_T(qG)
=4\sum_{p<r\le T}w_pw_r\sin^2\!\left(\tfrac{qd}2\log(p/r)\right).
$$

The centering phase of $K_T$ cancels from the modulus. This is exact
at finite height, including the finite diagonal mass. The last sum is
Cauchy–Binet, with one term for each unordered pair of primes. At a
repeated ordinate the determinant vanishes. Conversely, for $T\ge5$
and $q\ne0$, vanishing forces $d=0$. Otherwise the ratios $3/2$ and
$5/2$ give a rational relation between their logarithms, contradicting
unique factorization. This detects a tie without assuming simplicity.

The occurrence labels can be consecutive. See
[OrdinateRows.consecutive](Analysis/PrimePalmTwoRanks.lean) and
[the dyadic rank convention](Analysis/DyadicParetoGap.lean). The
point extension outside the finite prefix is on the line by definition.
For fixed rank shifts the sample lies inside that prefix eventually.
The formula at $q=1$ uses the original reflected rows.

For the [complete square-period residue determinant](RH/ParetoResidueMovingSineLimit.lean)
write $H_0=M+1$, $M\ge2$. At $H_0\le c\le2H_0$ and
$2\pi|qG|\le\log H_0$, the Lean comparison
`OrdinateRows.square_period_compare` gives

$$
|D_T(qG)-\mathrm{squarePeriodPair}(M,c,qG)|
\le\frac{12\pi^2(qG)^2}{\log T}+\mathrm{squarePeriodPairError}(M).
$$

The second term is $O(1/\log H_0)$. For $T=H_0$, $c=\gamma_i$ and
$q=1$ both matrices use the same physical pair whenever the stated
window condition holds. The complete residue matrix and the restricted
prime-site matrix use different inner products.

## 13. Recovering the continuous Pareto determinant from prime ratios

The following uniform estimate is a paper result. For $s>0$ put
$P(t)=t^2/(1+t^2)$ and

$$
\mathcal B_T(s,G)=
\int_0^\infty D_T\!\left(\frac{s xG}{2\pi}\right)\frac{x^2e^{-x}}2\,dx .
$$

Then for every $T>1$, every real $G$ and every $s>0$,

$$
\boxed{\left|\mathcal B_T(s,G)-P(sG)\right|\le\frac{10}{\log T}.}
$$

**The Pareto side.** Set $a=2\pi/(sL)$ and
$z_j=(1+a)/2+i\gamma_j$. The [Mellin Gram matrix](RH/ParetoMellinFiniteGram.lean)
has entries $(z_i+\overline z_j-1)^{-1}$. They are the inner products
of the Pareto Mellin kernels on the half-plane of convergence. Multiplying
each entry by $a$ sets the diagonal to one. The two-point determinant is

$$
1-\frac{a^2}{a^2+d^2}=\frac{d^2}{a^2+d^2}=P(sG).
$$

The positive shift $a/2$ from the critical line is essential here.
Only the ordinates of the zeros are used in these two probes.

**One prime ratio, exactly.** Take any two distinct primes $p,r$ and put
$b=\log(p/r)$. Normalize the individual unordered minor of Section 12
by dividing by $2w_pw_r$. At dilation $q$ this gives $1-\cos(qdb)$.
Choose $q=2x/(ab)$ and integrate with the bilateral probability density
$e^{-2|x|}$. The exact result is

$
\int_{\mathbb R}e^{-2|x|}\big(1-e^{i(2x/(ab))db}\big)\,dx
=1-\frac4{4+(2d/a)^2}
=\frac{d^2}{a^2+d^2}.
$

The imaginary part vanishes by symmetry. Equivalently integrate only
over $x>0$ with twice the density and take the real part. Negative
dilations are harmless since the minor is even. The Lean theorem
[minor_to_mellin](Analysis/PrimePalmTwoRanks.lean) equates this integral
directly with the normalized two-point Mellin determinant for any real
ordinates and any nonzero $b$. For the prime choice $b$ the dilation
depends on the pair of primes. The next formula uses a single dilation
distribution for the full determinant.

**The prime side.** Define
$k(t)=1-\Re(1-it)^{-3}=1+(3t^2-1)/(1+t^2)^3$.
Integrating each cosine from Section 1 gives the finite identity

$$
\mathcal B_T(s,G)=\sum_{p,r\le T} w_pw_r\,
 k\!\left(sG\,\frac{\log(p/r)}{L}\right).
$$

In particular the argument is $s(\gamma_j-\gamma_i)\log(p/r)/(2\pi)$.
For continuous uniform frequencies $u,v\in[0,1]$ the same integral is

$$
\int_0^1\int_0^1 k(t(u-v))\,du\,dv
=2\int_0^1 (1-v)k(tv)\,dv=P(t).
$$

Indeed $(t^2P(t))''=2k(t)$ and both initial data at zero vanish.
Equivalently one may average $1-\operatorname{sinc}^2(tx/2)$ against
$x^2 e^{-x}/2$ and integrate the cosine.

**A uniform error including very small and very large scales.** Put
$\eta_T=\sum_{p\le T} w_p\delta_{x_p}$ and let $m$ be Lebesgue measure
on $[0,1]$. The [one-sided prime CDF bound](Analysis/PrimeGramSharp.lean)
gives $0\le v-\eta_T([0,v])\le2/L$ throughout $[0,1]$.
Hence $\eta_T([0,1])\le1$ and
$|(\eta_T-m)(I)|\le2/L$ for every subinterval $I$, by subtraction of
two errors in the same interval, using left limits for open ends.

As a function of $t^2$, the derivative of $k$ is
$6(1-t^2)/(1+t^2)^4$. Thus $0\le k\le5/4$ and every strict superlevel
set of $u\mapsto k(t(u-v))$ on $[0,1]$ is a union of at most two
intervals. Layer cake bounds the error of replacing one marginal by
$(5/4)(4/L)=5/L$. Replace the two marginals successively in the exact
identity
$\eta_T^{\otimes2}-m^{\otimes2}=(\eta_T-m)\otimes\eta_T+
m\otimes(\eta_T-m)$. This proves the bound with no gap moment or
bounded-window hypothesis.

**Consequence for the law.** Let $B_T(s)=\mathbb E_{P_T}\mathcal B_T(s,G)$.
Then

$$
P_T\Rightarrow Q
\quad\Longleftrightarrow\quad
B_T(s)\to \mathbb E_Q P(sG)\ \text{for all rational }s>0 .
$$

The forward implication uses the uniform estimate. For the converse,
the bounded first moments give tightness. Every subsequential limit
has the same readings as $Q$ by continuity, first for rational $s$
and then for all $s>0$. Since $1-P(sG)=1/(1+s^2 G^2)$, this determines
the distribution of $G^2$. For example push both laws forward under
$Y=1/(1+G^2)$. With $b=s^{-2}>0$ the readings determine
$\mathbb E[Y/(1+(b-1)Y)]$. Its power series at $b=1$ gives all positive
integer moments of $Y$. The constant moment is one. Polynomial density
on $[0,1]$ identifies the law of $Y$, hence of $G\ge0$.

At fixed $T$ there is also an exact tie check. As $s\to\infty$,

$$
B_T(s)\to
\left(\left(\sum_p w_p\right)^2-\sum_p w_p^2\right)
(1-P_T\{0\}).
$$

This follows from $k(0)=0$ and $k(t)\to1$ as $|t|\to\infty$.
For $T\ge3$ the coefficient is positive. The ordering of the ordinates
is still supplied by the sample. Neither the matrix identity nor the
uniform approximation evaluates the required limiting frequency of
the prime-ratio readings at those ordered pairs.

## 14. Changing the dilation and the prime cutoff directly

Keep the occurrence pair in $(T,2T]$ with the outgoing convention.
Write $G_Y=d\log Y/(2\pi)$ for its separation on scale $Y$.
Take $X=T^\alpha$ for $\alpha>0$. Exactly $G_X=\alpha G_T$.
The two prime sums use different sets of primes and different weights,
but the [uniform curvature bound](Analysis/PrimeGramSineProfile.lean)
applied at the same argument gives, for $T,X>1$,

$$
\frac{|D_X(G_X)-D_T(\alpha G_T)|}{\alpha^2}\le
12\pi^2 G_T^2\left(\frac1{\log X}+\frac1{\log T}\right).
$$

Thus the normalized mean error tends to zero if $\alpha\log T\to\infty$,
using only the bounded second moment of Section 11. Changing the zero
window to $(X,2X]$ would replace the empirical law as well. This
calculation keeps the same physical pair throughout.

There is also a direct small-scale comparison to the continuous
Pareto determinant, without integrating over dilations. For a prime
cutoff $Y>1$ with $c_Y>0$ as in Section 11 put

$$
a=\frac{2\pi}{\alpha L\sqrt{c_Y}},\qquad
z=c_Y\alpha^2 G_T^2,\qquad P_a(d)=\frac{d^2}{a^2+d^2}=\frac z{1+z}.
$$

The exact comparison is

$$
D_Y(\alpha G_T)-P_a(d)
=\frac{z^2}{1+z}-\big(z-D_Y(\alpha G_T)\big).
$$

The two terms on the right are nonnegative. The first is at most $z^2$
and the second at most $(\pi^2/3)c_Y\alpha^4 G_T^4$ by the finite
cosine remainder in Section 11. It follows that

$$
\frac{\mathbb E|D_Y(\alpha G_T)-P_a(d)|}{\alpha^2}
\le \max(c_Y^2,\pi^2c_Y/3)\,\alpha^2 m_4(T).
$$

For $Y=T$ this permits a prescribed fixed Pareto width $a>0$ by taking
$\alpha=2\pi/(aL\sqrt{c_T})\sim2\sqrt3/(aL)$. The last bound is
$O_a(L^{-2})$ after normalization. Here the prime cutoff stays at $T$.
For $Y=X=T^\alpha$ with $\alpha\to0$ and $\alpha L\to\infty$ the
corresponding width tends to zero. For example $\alpha=L^{-1/3}$
gives $\log X=L^{2/3}$ and balances the two displayed error estimates.
Both comparisons are paper deductions from the finite bounds.

The direct change of scale identifies the leading quadratic term.
The Gamma average in Section 13 compares the entire determinant
profile, including arguments away from zero.
