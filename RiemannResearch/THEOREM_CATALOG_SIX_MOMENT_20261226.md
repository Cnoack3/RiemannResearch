# Prescribed six-moment lower bounds

Let $L=\log T/(2\pi)$ and take a **single** uniform $t\in(T,2T)$.
For a fixed interval $I$ in unfolded coordinates let $n_I$ count
the occurrences of $L(\gamma-t)$ in $I$, with multiplicities.
For $I=(a,a+\delta]$ and $J=(b,b+\delta]$ write $h=b-a\ge\delta$,
$p(n)=n(n-1)$ and
$$
 H_T(\delta,h;a)=\mathbb E_T[n_In_J-p(n_I)-p(n_J)] .
$$
The exact formula `pair_mean` in
[PrescribedHardyDescendants](Analysis/PrescribedHardyDescendants.lean)
identifies this expression with `six T a b δ` at all sufficiently large
heights. Its mixed term uses four single-interval moments. The local
penalties account for the other two. By `six_moment_lower` the probability
that Hardy's real function has opposite endpoint signs in **both**
specified dyadic cells is at least this number. No selection of neighboring cells occurs.

## Verification and outstanding hypotheses

The two analytic estimates below are paper results under RH. **The
general prescribed pair inequality and GUE remain open here.** The
Lean statements which consume analytic inputs are conditional research
reductions. No theorem assumes GUE.

| Module | Checked content | Remaining formal inputs |
| --- | --- | --- |
| [UnitSixMoment](Analysis/UnitSixMoment.lean) | `unit_majorant`, `unit_minorant`, `unitCost_lt`, `shiftCost_ge`, `six_unit`, `unit_flips` | Open in Lean. Supply `UnitComparison` for the actual windows using the restricted theorem, Fourier integrals and physical overlap below. |
| [HalfCellSpectrum](Analysis/HalfCellSpectrum.lean) | `restrictions`, `cost_exact`, `mass_exact`, `curvature_exact` by integer kernel reduction | None for these finite claims. The grid is a separate exact Python computation. |
| [HalfCellHighMode](Analysis/HalfCellHighMode.lean) | `high_mode_offdiag` and the signed list estimate `spectral_lower` | The first holds for arbitrary finite samples. For the limit estimate the slab normalization and low-mode limits are open in Lean. |
| [HalfCellTransfer](Analysis/HalfCellTransfer.lean) | `half_alias`, `half_cost`, `half_target`, `fixed_half_threshold`, `score_half_eq`, `half_from_modes`, `prescribed_half` | Open in Lean. Instantiate `hd`, `hn`, `hlo` and `hphy` of `half_from_modes` on the actual slab. This includes the continuous comparison, interpolation and translated copies. Its conclusion supplies `HalfComparison`. |
| [TripleInteraction](Analysis/TripleInteraction.lean) | `nonnegative_weight`, `cancel_weight`, `expansion_eq`, `band_cancellation`, `pair_cancellation` | Open in Lean. The point-process construction and limiting argument are on paper. |

The dyadic equivalence at the end is a paper argument. The unit cell
estimate is useful for positivity even though the normalized allowance
at width one leaves no positive level in the fixed test. At width one
half the result covers separation one. Other nonvacuous separations
there and the finer widths are still unproved by this method.

## Physical overlap and the restricted input

Put $\tau_\delta(x)=(\delta-|x|)_+$ and
$$
 W_{\delta,h}(x)=\tfrac12[\tau_\delta(x-h)+\tau_\delta(x+h)]-2\tau_\delta(x).
$$
Write $\theta(y)=y\log|y|/(2\pi)$, $D=[\theta(T),\theta(2T)]$,
$z_j=\theta(\gamma_j)$ and
$$
 \nu_T(f)=|D|^{-1}\sum_{i\ne j:\ z_i,z_j\in D}f(z_j-z_i),\qquad
 S(x)=\frac{\sin\pi x}{\pi x},\quad S(0)=1 .
$$
Under RH we use the two transfers below.
$$
 H_T(\delta,h;a)=\nu_T(W_{\delta,h})+o(1),\qquad
 \nu_T(f)\longrightarrow\int f(x)(1-S(x)^2)\,dx
$$
for the continuous band-limited tests below with support of $\widehat f$
in $[-1,1]$ and $f(x)=O((1+|x|)^{-2})$. We use Fourier phase $2\pi i$. For the cross moment and the two local
moments separately, use just their respective tent summands in the first
transfer, with the indicated weights.
We justify the cutoffs in four steps.

1. [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123)
   gives the restricted limit for Schwartz tests $\psi(x)f(y-x)$ with
   $\int\psi=1$ and $\widehat f$ compactly supported in $(-1,1)$.
   The transform has the factor $\widehat f(\xi_2)$, so the restriction
   on the zero-sum hyperplane is satisfied. Dyadic summation gives the
   same normalized mean on $D$ and on $D$ enlarged or shrunk by $O(\sqrt T)$.
   Indeed the integral from zero to $Y$ is $Y$ times the limiting value
   plus $o(Y)$ by geometric summation and local integrability.
2. Use nonnegative band-limited Schwartz factors strictly positive on
   $[-2,2]$, obtained by squaring and dilating a function nonzero at zero.
   Integrate over $D$ enlarged by two. This bounds the sum of squared
   counts of the unit bins in $D$ by $O(|D|)$, after adding the diagonal
   from Riemann–von Mangoldt. Cauchy–Schwarz for the shifted bin counts
   now gives $\sup_v\nu_T([v,v+1])=O(1)$.
3. Replacing the $\psi$ weight by the sharp cutoff on the first coordinate,
   then restricting the second coordinate to $D$, costs $o(1)$ for Schwartz
   factors. A boundary strip of length $O(\sqrt T)$ contributes
   $O(\sqrt T\log^2 T/|D|)$ by Riemann–von Mangoldt, which bounds unit
   bin counts by $O(\log(2+|z|))$. Outside the strips the Schwartz tails
   are negligible by summing that same bound. Approximate a closed-band
   test by $f((1-r)x)A(rx)$ for a Schwartz $A$ with $A(0)=1$ and Fourier
   support compact in $(-1,1)$. The products are Schwartz since $f$ has
   compactly supported integrable transform. For $0<r<1/2$ the bound
   from step 2 makes their tails uniformly negligible. Let $r\downarrow0$.
4. Two physical intervals for the center overlap for length exactly
   $\tau_\delta(L(\gamma_j-\gamma_i)-h)/L$ before clipping. At the ends
   only $O_{a,b,\delta}(\log^2 T)$ pairs are affected, and the diagonal
   does not contribute to the cross count. Symmetrize the two ordered
   labels. The same calculation at $h=0$, deleting the diagonal,
   gives each penalty. Since $|D|\sim TL$ and $\theta'=L+O(1)$ on this
   slab, the coordinate replacement has error $O_{h,\delta}(1/\log T)$
   per pair in the tent argument. Only bounded normalized lags occur,
   so step 2 proves the first transfer. All widths and offsets are held
   fixed during the height limit.

These are paper arguments. The external restricted-support result is
not assumed to cover the unmodified tent functions.

## A uniform positive score for all separated unit cells

For $\delta=1$ and any integer $q=h\ge2$, we get
$$
 \liminf_{T\to\infty} H_T(1,q;a)
 \ \ge\ \frac{749}{900}-2\frac{103}{250}>\frac1{125}.
$$
Thus the actual sign probability in this regime is eventually at least
$1/125$. The bound is uniform in value, while the height threshold may
depend on the two prescribed locations. Here and below RH is sufficient
for the external analytic input. The assumptions on other L-functions
and simplicity are unnecessary for these bounds.

**Upper estimate for the two local penalties.** For $c=21/40$ let
$$
 g_c(x)=S(x)+\frac c2[S(x-1)+S(x+1)]
       =S(x)\frac{1-(1-c)x^2}{1-x^2}
$$
with removable endpoint values. Its transform is
$(1+c\cos 2\pi u)\mathbf1_{[-1/2,1/2]}(u)$. The pointwise inequality
$g_c^2\ge\tau_1$ is `unit_majorant` on $[0,1)$, with the rest immediate
by symmetry and nonnegativity. For $0\le x\le1/2$ use Euler's product
bound $S(x)\ge(1-x^2)(1-2x^2/3)$. For $1/2<x<1$ first reflect to $y=1-x$
using $\sin(\pi x)=\sin(\pi y)$. The two polynomial comparisons in Lean
then use the variables $1-2x$ and $4y-1$ respectively.

Since $\widehat{S^2}(u)=(1-|u|)_+$, Plancherel gives
$$
 \int g_c^2(1-S^2)
 =\frac13-\frac c{\pi^2}+c^2\left(\frac12-\frac1{4\pi^2}\right)
 = C <\frac{103}{250}.
$$
Indeed, writing $f=\widehat g_c$, the cost is $\int f^2-1+
\iint |u-v| f(u)f(v)\,du\,dv$. The integral operator on $[-1/2,1/2]$
with kernel $|u-v|$ sends the constant one to $u^2+1/4$ and
$\cos(2\pi v)$ to $-(1+\cos(2\pi u))/(2\pi^2)$. This gives the displayed
coefficients by elementary integration. The transfer bounds each local
penalty in limsup by $C$.

**Lower estimate for the cross count.** Put
$$
 \ell(x)=S(x)g_1(x)=\frac{S(x)^2}{1-x^2},\qquad
 \widehat\ell(u)=1-|u|+\frac{\sin(2\pi|u|)}{2\pi}
 \quad (|u|\le1),
$$
zero outside the band in frequency. This follows by convolving the two
transforms. The function $\ell$ is nonpositive outside $[-1,1]$.
On $0\le x<1$, Euler's product gives
$$
 0\le g_1(x)\le\frac1{1+5x^2/9},\qquad
 (21/25)(1+x)<(1+5x^2/9)^2.
$$
For the first estimate the partial product over $j=2,\ldots,n+1$
is at most $1/(1+(7/12-1/(n+2))x^2)$ by induction. The constant is at
least $5/9$ for $n\ge34$. Hence $(21/25)\ell\le\tau_1$ by
`unit_minorant`. At the nonzero integer lag $q\ge2$, integration gives
$$
 \frac{21}{25}\int\ell(x-q)(1-S(x)^2)\,dx
 =\frac{21}{25}\left[1-\frac{q^2-2}{2\pi^2 q^2(q^2-1)}\right]
 \ge\frac{749}{900}.
$$
For clarity, the two terms of $\widehat\ell$ paired with
$(1-|u|)_+\cos(2\pi qu)$ integrate to $1/(\pi^2 q^2)$ and
$-1/(2\pi^2(q^2-1))$, respectively. The scalar lower estimate uses
$(q^2-3)(q^2-4)\ge0$. Apply the physical transfer to the translated
minorant. In Lean `UnitComparison` requests the two upper bounds and
the cross lower bound with tolerance $1/20000$ each. `six_unit` and
`unit_flips` include this tolerance.

## Half cells with one intervening cell

For every fixed $a\in\mathbb R$ the paper bound under RH is
$$
 \liminf_{T\to\infty} H_T(1/2,1;a)
 \ge \frac{1029251659875298301}{43456908000000000000}
 > \frac{5921}{250000} > \frac18-\frac1{\pi^2}.
$$
This covers the entire threshold in the order-two fixed test when
$m=1$ and $j_1=j_0+2$. Indeed the pair determinant is $1-S(y_1-y_0)^2$.
The distance ranges over $(1/2,3/2)$, so $|S|$ has supremum $2/\pi$
as the distance decreases to $1/2$. For an allowed level $b$ this
implies $b/4\le1/8-1/\pi^2$ after the normalized loss $2(1/2)^2$.
There are strictly positive allowed levels. Swapping the cells does
not affect the score or the event. All statements are pointwise in
the prescribed pair.

### A finite minorant on the central interval

Write $W=W_{1/2,1}$. Put $N=88$, $D_0=10^{12}$ and use the exact
integers $C_j$ in [the checker](#exact-integer-checker).
The [Lean list](Analysis/HalfCellSpectrum.lean) omits zero entries.
Set
$$
 B_j(x)=S(x/N)^2\cos(2\pi jx/N),\qquad
 G(x)=\sum_{j=0}^{704}(C_j/D_0)B_j(x).
$$
The transform of $B_j$ is the average of two mass-one triangular
densities $N(1-N|u\mp j/N|)_+$. Consequently
$$
 \|G''\|_\infty\le \frac{4\pi^2}{N^2D_0}
 \sum_j |C_j|(j+1)^2 <17.
$$
The weighted integer sum is $3161464840586587$ and the unweighted
absolute sum is $1060088159201$. We claim $G\le W$ on $[-44,44]$.
The following is a reproducible finite integer calculation with
analytic error bounds.

* Run the Python 3 code at the end of this note with assertions enabled. Use $K=8192$, $M=NK$. The checker visits $x=i/K$ for
  $0\le i\le M/2$. For the cosine it first reduces $ij$ modulo $M$
  and reflects the index into $[0,M/2]$. All angles lie in $[0,\pi]$.
* Machin's formula for $\pi$ using arctangents at $1/5$ and $1/239$,
  with 16 and 17 terms of the alternating series, brackets $\pi$
  within $10^{-15}$ of $3.141592653589793$ and gives $\pi^2<9.87$.
  The formula follows by the tangent addition rule and the first
  quadrant of $4\arctan(1/5)-\arctan(1/239)$.
  For cosine use the Taylor polynomial through degree 25 (the last
  nonzero term has degree 24). Integrating the cosine polynomial
  in the scaling parameter from zero to one gives the sinc table.
  The checker uses the rational angle and rounds down to multiples
  of $D_0^{-1}$. Both functions are 1-Lipschitz in the angle. Thus
  either entry has error at most
  $e=10^{-15}+9.87^{13}/26!+1/D_0<2/D_0$.
* The integer comparison, including the two sinc factors, gives
  a minimum of $W-G_{\rm table}$ at $i=262079$ of at least
  $4\cdot10^{-8}$ over all 360449 points. Propagating the three
  factor errors costs at most
  $(\sum |C_j|/D_0)((1+e)^3-1)$. All corners of $W$ lie on the
  grid. Linear interpolation costs at most $17/(8K^2)$, by bounding
  the error by the quadratic with constant second derivative and zero
  endpoints on each interval. The sum of the two costs is below the
  grid margin. Evenness completes the central comparison.

### Removing translated copies

If $|x|>44$, write $x=kN+z$, $|z|\le44$, $k\ne0$ integral.
The exact identity $G(x)=(z/x)^2 G(z)$ follows from periodicity of
the cosine sum and the squared sine numerator. Here $W(x)=0$.
Only $1/2<|z|<3/2$ can give positive $G(x)$. In that case
$v=||z|-1|\le1/2$ gives
$$
 z^2 W(z)\le (1+v)^2(1/4-v/2)\le (251/1000)S(v)^2.
$$
For the second inequality use $S(v)^2\ge 1-10v^2/3$ from the sine
cubic bound and $(S(v)-1)^2\ge0$. The remaining difference is
$$
 \frac1{1000}-\frac{13}{150}v^2+\frac12 v^3
 =(v-26/225)^2(v/2+13/450)+\frac1{1000}-(26/225)^2(13/450)>0.
$$
This is the estimate in `half_alias`. Define
$$
 Q(x)=\frac{251}{1000}\sum_{k\in\mathbb Z\setminus\{0\}}
 \left(\frac{S(x-kN-\operatorname{sgn}k)^2}{(|k|N)^2}
 +\frac{S(x-kN+\operatorname{sgn}k)^2}{(|k|N-3/2)^2}\right).
$$
For $k,z$ of like signs use the first term, and for opposite signs the
second. In either case the numerator equals $S(v)^2$ and the indicated
denominator is at most $x^2$. Thus $G-Q\le W$ everywhere. The sum
converges absolutely in $L^1$ and uniformly, with Fourier support
in $[-1,1]$. It decays as $O((1+|x|)^{-2})$ since the terms with
$|k|N\le |x|/2$ have small sinc factors and for the remaining terms
the weights are $O(|x|^{-2})$ with uniformly summable translates of
$S^2$. Using $\int S^2=1$ gives
$$
 \int Q(1-S^2)\le \int Q
 \le \frac{502}{1000}\frac{9.87}6
 \left(\frac1{88^2}+\frac4{173^2}\right)
 =\frac{1005894799}{4635403520000}=:A.
$$
We used $kN-3/2\ge k(N-3/2)$ for positive $k$.

### Pricing each frequency

For $j<N$, the closed-band limit for $B_j$ is
$\widehat B_j(0)-\int\widehat B_j(u)(1-|u|)_+du$.
At zero the hat has height $N$ and absolute first moment $1/(3N)$.
For $1\le j<N$ the two hats have mean absolute frequency $j/N$ and
zero value at the origin. At $j=N$ the coefficient is zero. At
$j>N$ the coefficients are nonnegative and we retain the full diagonal
cost. Indeed the sum of $B_j$ over **all** ordered pairs is nonnegative,
being the integral of an absolute square against $\widehat B_j$.
Deleting the diagonal costs the number of points. Dividing by $|D|$
and applying Riemann–von Mangoldt gives a liminf of at least $-1$.
Thus set
$$
 M_0=N-1+\frac1{3N},\quad
 M_j=j/N-1\quad(1\le j<N),\quad M_j=-1\quad(j\ge N).
$$
The low modes have actual limits, so their signed coefficients cause
no reversal of an inequality. The exact finite lower budget is
$$
 \liminf_{T\to\infty}\nu_T(G)\ \ge\
 \frac{\sum_j C_j(264M_j)}{264D_0}
 =\frac{6309975570158}{264D_0}.
$$
The physical comparison gives $H_T\ge\nu_T(G)-A-o(1)$. Subtracting
$A$ gives the asserted rational lower bound. This argument uses no
extrapolation of Montgomery's equality to the high modes.

## What remains for all prescribed pairs

Under RH, the order-two fixed test for **all** dyadic pairs is equivalent
to unrestricted pair correlation in the formulation
$\nu_T\to(1-S^2)\,dx$ vaguely. This explains the strength of extending
the estimate through all resolutions. Here is a direct paper proof.

Suppose the order-two test holds. Take any subsequential vague limit
$\nu$, available by the uniform local bounds above, and put $g=1-S^2$.
For $h=q\delta$, $q\ne0$, write
$m_{\delta,h}=\inf_{|u-h|\le\delta}g(u)$. Since each penalty is nonnegative,
the physical transfer and symmetry give
$$
 \nu(\tau_\delta(\cdot-h))\ge
 \delta^2(m_{\delta,h}-2\delta^2)_+ .
$$
Indeed approach a positive right-hand level from below in the test,
and use nonnegativity if the level vanishes. The inequality also holds
for $q=0$ since $g(0)=0$. For a nonnegative continuous compact probe $f$
multiply by $f(q\delta)/\delta$ and sum over $q\in\mathbb Z$. The
result on the left tests the piecewise linear interpolant of $f$ against
$\nu$. This converges to $\nu(f)$ by uniform approximation on a fixed
compact interval. On the right the Riemann sums tend to $\int fg$.
Hence $\nu-g\,dx$ is a positive measure. Its integral against the
strictly positive band test $S(x)^2+S(x-1/2)^2$ vanishes by the
restricted theorem and the uniform tail estimate. It must be zero.
Uniqueness of the subsequential limit gives convergence.

Conversely, unrestricted vague convergence gives the limit of each
score by compact support. The normalized cross term is at least
$m_{\delta,h}$. Each penalty in the limit is bounded by
$$
 \int \tau_\delta(x)g(x)\,dx
 \le \frac{\pi^2}{3}\int\tau_\delta(x)x^2\,dx
 =\frac{\pi^2}{18}\delta^4 .
$$
Indeed $1-S^2\le2(1-S)$, and use $1-\cos u\le u^2/2$ in the integral
representation of $S$. The two penalties cost strictly less than
$2\delta^4$. This supplies slack even if the normalized level equals
the infimum less the allowed loss. The eventual inequality follows.

Unrestricted pair correlation concerns only order two. The
[triple interaction construction](SIX_MOMENT_TRIPLE_INTERACTION_20261226.md)
separates even full sine pair data plus all restricted correlations from
full GUE for general point processes. No claim about logical independence
for actual zeros follows. The existing `conditionI_of_fixed` uses
all orders and `UpperSineCovers`. The full target here is the correlation
formulation of [Arias de Reyna and Rodgers, Theorem 2(i)](https://arxiv.org/abs/2311.13441).

## Exact integer checker

Save this block as `half_pair_certificate.py` and run it with
`python3 half_pair_certificate.py`. The code uses integer and rational
arithmetic throughout. The analytic implications of the grid comparison
are proved above.

```python
"""Exact arithmetic certificate for the half-cell score at separation one.

Run with plain Python 3. No third-party dependencies. The test is a
trigonometric polynomial times sinc(x/N)^2. Integer coefficients in this
file are divided by COEFF. See the accompanying note for the Fourier,
alias-removal and pair-correlation arguments.
"""

from fractions import Fraction as F
from math import factorial


N, GRID, COEFF, D = 88, 8192, 10**12, 10**12
M = N * GRID
PI_NUM = 3141592653589793
PI_DEN = 10**15
PI2_UPPER = F(987, 100)
C = [
    -6566368876, -13137139192, -13153181493, -13181252334, -13223214355, -13280061000, -13352826986, -13442262550,
    -13548904815, -13673093322, -13815323661, -13975653543, -14153933651, -14349153250, -14559951500, -14784589095,
    -15021103194, -15267351570, -15520919248, -15779356940, -16039443339, -16298234928, -16552217267, -16798196482,
    -17033522975, -17255271869, -17460904403, -17647811971, -17813521322, -17955751750, -18072460583, -18162126229,
    -18223679443, -18256284870, -18259370637, -18232510086, -18175334299, -18087574445, -17969476989, -17821402196,
    -17644134899, -17438227522, -17204644251, -16944305869, -16658206727, -16347914265, -16014731225, -15660493863,
    -15286792868, -14895325214, -14487516054, -14064852102, -13628680608, -13180894463, -12722889516, -12256465657,
    -11783218637, -11304682626, -10822219409, -10337142275, -9850664677, -9363988398, -8877841669, -8393038482,
    -7910363925, -7430404582, -6954146439, -6482730404, -6017772045, -5560487744, -5112465506, -4674988608,
    -4249543799, -3837342531, -3439803830, -3058303541, -2694093104, -2348255729, -2022021286, -1716448714,
    -1432745983, -1171673768, -933868570, -719607148, -528966628, -361971846, -218462208, -98028729,
    0, 76514450, 133258150, 172386240, 196162350, 206818010, 206676010, 197903220,
    182678300, 162979350, 140843430, 117921030, 95525010, 74620130, 55809960, 39508100,
    26030220, 15560450, 8094630, 3389520, 962650, 82050, 0, 0,
    0, 0, 0, 0, 7080, 0, 0, 287810,
    1564370, 4154540, 8233150, 13852420, 20892160, 29317780, 39207120, 50897410,
    64786440, 81121010, 99988890, 121110000, 144067130, 168596480, 194648530, 222344430,
    251748710, 282684390, 314625470, 347109880, 379508220, 411349290, 442304570, 471783760,
    499106320, 523470570, 543893700, 559505000, 569873160, 574844800, 574201720, 567789830,
    555551740, 537384660, 513467650, 484279250, 450712300, 413807060, 374737310, 334553120,
    294127950, 254337860, 215978620, 179728450, 146205720, 115916610, 89253880, 66485880,
    47471360, 32041080, 20123970, 11430050, 5583210, 2109840, 475100, 0,
    0, 98890, 184690, 203720, 88970, 0, 0, 0,
    0, 13730, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 30680, 0, 0, 0, 0, 114420, 426780,
    646860, 780150, 690430, 427000, 163370, 0, 0, 191110,
    352210, 483160, 403030, 198580, 49060, 0, 0, 13190,
    0, 0, 0, 0, 0, 0, 0, 451150,
    1960340, 5236840, 10874320, 19369890, 30894730, 45248030, 62152710, 81446530,
    102750990, 125767270, 150091260, 175221940, 200466180, 225162370, 248684310, 270562570,
    290465650, 308239100, 323606600, 336483250, 346654560, 354024940, 358764300, 361157870,
    361577500, 360476010, 358113970, 354698350, 350489780, 345774670, 340911720, 336353540,
    332327300, 328986470, 325973230, 322914480, 319401620, 314999620, 309288780, 302041140,
    292873640, 281736310, 268351020, 252672900, 234803920, 215109150, 194257940, 172737380,
    150974990, 129471530, 108547030, 88587050, 69961280, 53180430, 38622360, 26545300,
    16962430, 9790700, 4935890, 1976530, 501570, 0, 0, 104460,
    133070, 127780, 65040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 192530, 610820, 1544460, 2896370, 4825520, 7116130,
    9608020, 11992790, 14007520, 15426690, 16092640, 15919590, 15091580, 13590730,
    11724840, 9527770, 7271730, 5113580, 3280770, 1851180, 830360, 252010,
    46590, 0, 0, 0, 0, 0, 0, 0,
    0, 23120, 0, 0, 23650, 21510, 15840, 0,
    0, 85700, 526730, 1452170, 2958810, 4893460, 7242440, 9919410,
    13018340, 16607680, 20762830, 25558430, 30834310, 36357880, 41647750, 46564550,
    50923710, 54648620, 57599930, 59643270, 60594840, 60286790, 58608750, 55654200,
    51595130, 46613910, 40874940, 34609400, 28130090, 21835920, 16043490, 10961780,
    6904910, 3855320, 1855590, 733600, 163870, 0, 0, 0,
    7480, 12520, 80220, 79720, 47820, 4890, 9760, 0,
    0, 30340, 23880, 53670, 0, 0, 0, 0,
    0, 3080, 24590, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    48910, 283070, 839490, 1779210, 3059410, 4692680, 6449460, 8307940,
    10152390, 11913800, 13549950, 15044720, 16241000, 17170840, 17685060, 17851240,
    17644920, 17078380, 16051280, 14605190, 12719180, 10653170, 8532940, 6617380,
    4986380, 3546260, 2412180, 1508810, 851900, 365510, 104580, 0,
    0, 0, 0, 0, 0, 2310, 96860, 216680,
    303620, 306520, 223000, 135550, 24380, 0, 0, 77560,
    111460, 75940, 53530, 0, 0, 3830, 66730, 126710,
    190250, 166390, 74280, 0, 0, 0, 0, 0,
    81610, 242410, 525340, 835130, 1112440, 1322990, 1319140, 1128560,
    835360, 500900, 244620, 80140, 0, 0, 0, 0,
    0, 124600, 307740, 473680, 553770, 555620, 453940, 332240,
    203870, 130090, 91270, 65770, 44930, 26830, 16260, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 97030, 353400, 783490, 1405850, 2223160, 3236490, 4268080,
    5338360, 6300500, 7231900, 8041610, 8837800, 9586030, 10327170, 11058570,
    11769110, 12482700, 13228750, 13915480, 14545120, 14873130, 14930200, 14613250,
    13935290, 12897030, 11499720, 9847210, 8012940, 6120750, 4318640, 2726930,
    1442760, 558580, 122770, 0, 0, 0, 0, 0,
    4680, 0, 13510, 0, 20540, 0, 35060, 70790,
    112660, 96360, 52570, 30710, 0, 0, 0, 36690,
    63760, 57490, 20850, 0, 0, 0, 0, 0,
    0, 12770, 0, 0, 0, 0, 0, 12280,
    12020, 26260, 14700, 0, 830, 0, 0, 0,
    39630, 204180, 523470, 1039590, 1781480, 2658920, 3582140, 4382540,
    5038420, 5451870, 5592310, 5431050, 5015010, 4354030, 3487960, 2567720,
    1668080, 932950, 404060, 115760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 6220, 46390,
    130970, 320400, 568870, 934770, 1377360, 1892250, 2361450, 2734010,
    2941330, 2993100, 2852200, 2600130, 2314010, 2063580, 1847230, 1635110,
    1403150, 1166520, 912850, 700710, 496870, 329700, 223010, 198900,
    247820, 394760, 548510, 699500, 805870, 877900, 877380, 808810,
    672900, 475950, 276100, 109840, 0, 0, 47890, 140720,
    203240, 289610, 350920, 385830, 386690, 342680, 293580, 210250,
    125470, 45570, 0, 0, 0, 0, 2950, 0,
    12650,
]


def taylor_table(b):
    # For i = 0,...,M/2 tabulate the floors of D times the 13-term
    # Taylor polynomial for cos(2*pi*i/M) if b=0, sinc(i/M) if b=1.
    # The angle uses the rational PI_NUM/PI_DEN.
    base = ((M // 2) * (1 + b) * PI_DEN) ** 2
    denominator = factorial(24 + b) * base**12
    coeffs = [(-1)**n * (factorial(24 + b) // factorial(2*n + b)) * base**(12-n)
              for n in range(12, -1, -1)]
    values = []
    for i in range(M // 2 + 1):
        z = (i * PI_NUM)**2
        p = 0
        for c in coeffs:
            p = p*z + c
        values.append((D*p) // denominator)
    return values


def moment(j):
    if j == 0:
        return N - 1 + F(1, 3*N)
    if j < N:
        return F(j, N) - 1
    return F(-1)


def atan_partial(n, terms):
    return sum((-1)**j * F(1, (2*j + 1) * n**(2*j + 1)) for j in range(terms))


def verify():
    # Machin's identity and the alternating-series enclosure.
    lo = 16*atan_partial(5, 16) - 4*atan_partial(239, 17)
    hi = 16*atan_partial(5, 17) - 4*atan_partial(239, 16)
    assert 0 < lo - F(PI_NUM, PI_DEN) < hi - F(PI_NUM, PI_DEN) < F(1, 10**15)
    assert hi**2 < PI2_UPPER
    assert C[N] == 0
    assert len(C) == 8*N + 1 and min(C[N:]) >= 0
    mass = F(sum(map(abs, C)), COEFF)
    curvature = (4 * PI2_UPPER * sum(abs(c) * (j+1)**2 for j, c in enumerate(C))
                 / (N*N*COEFF))
    assert mass < 2 and curvature < 17
    assert sum(map(abs, C)) == 1060088159201
    assert sum(abs(c) * (j + 1)**2 for j, c in enumerate(C)) == 3161464840586587
    restricted = sum(c * moment(j) for j, c in enumerate(C)) / COEFF
    tail = F(502, 1000) * PI2_UPPER / 6 * (F(1, N*N) + F(4, (2*N-3)**2))
    assert restricted * (3*N*COEFF) == 6309975570158
    lower = restricted - tail
    assert lower > F(5921, 250000) > F(1, 8) - 1 / PI2_UPPER

    table_err = F(1, 10**15) + PI2_UPPER**13 / factorial(26) + F(1, D)
    assert table_err < F(2, D)
    value_err = mass * ((1 + table_err)**3 - 1)
    grid_slack = F(4, 10**8)
    assert grid_slack > value_err + curvature / (8 * GRID**2)

    cosines = taylor_table(0)
    cosines += cosines[-2:0:-1]
    sinc = taylor_table(1)
    terms = [(j, c) for j, c in enumerate(C) if c]
    denominator = 2 * GRID * COEFF * D**3
    minimum = None
    for i in range(M // 2 + 1):
        w = max(GRID // 2 - abs(i - GRID), 0) - 4 * max(GRID // 2 - i, 0)
        p = sum(c * cosines[(i*j) % M] for j, c in terms)
        gap = w * COEFF * D**3 - 2 * GRID * sinc[i]**2 * p
        if minimum is None or gap < minimum[0]:
            minimum = (gap, i)
    margin = F(minimum[0], denominator)
    assert margin >= grid_slack
    print("grid points", M // 2 + 1)
    print("grid minimum", margin, "at index", minimum[1])
    print("second derivative bound", curvature)
    print("spectral lower", restricted)
    print("alias cost upper", tail)
    print("certified lower", lower)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so certificate assertions are enabled.")
    verify()
```
