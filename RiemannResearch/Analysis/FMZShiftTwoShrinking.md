# A shrinking window for distinct labels

Assume RH. Use the continuous detector, $H_X$, $q$, $J_q$, $T_X$ and the angular
Fourier convention of [the triple-logarithmic window](FMZShiftTwoWindow.md).
The next argument is a second option. It gives a considerably narrower interval
of gaps at the price of losing the uniform bound on the transform. This is a
paper result.

## Statement

Write $L=\log((2X+3)^2)$, $U=L/\log L$, $n=\lceil\sqrt U\log L\rceil$ and $r=100n$.
There exist real signed kernels $K_X$ with the following properties for all
sufficiently large $X$:

$$
 \int K_X=1,\qquad \int K_X(u)e^{-|u|}\,du=1,\qquad
 \|K_X\|_1\le e^{2r},\qquad
 \operatorname{supp}\widehat K_X\subset[-8r/U,8r/U].
$$

Define

$$
 Q_X[K]=\frac2X\int_X^{2X}\sum_{i\ne j}
 \frac{m(\gamma_i/v)m(\gamma_j/(v+2))}{\sqrt{v(v+2)}}\,
 \Re\!\left[e^{i(\gamma_i\log v-\gamma_j\log(v+2))}
 \widehat K(\gamma_j-\gamma_i)\right]\,dv .
$$

Then

$$
 \boxed{O_X=1+C_*-2J_q+2Q_X[K_X]+o(1).}
$$

The retained absolute gap is $O((\log L)^{3/2}/\sqrt L)$, hence it is at most
$L^{-0.49}$ eventually. This is still much wider than the mean spacing.
The constants can be very large. The transform is generally complex, and its
imaginary part enters the real part displayed above. Equal-height pairs with
different labels have multiplier exactly one.

The signed weights are chosen using approximation bounds, independently
of the observed ordinates and of any prime-pair lower bound. The construction
does not assert a similar truncation of the original unmodified weights.

## 1. Subtract a known background

Write $b(u)=e^{-|u|}$ and $R_X(u)=H_X(u)+b(u)$. We will use

$$
 \begin{aligned}
 |R_X(u)|&\ll L^2 &&(u\in\mathbb R),\\
 |R_X(u)|&\ll e^{3u}+X^{-1/5} &&(-U-2\le u\le0),\\
 |R_X(u)|&\ll e^u &&(0\le u\le U+2),\\
 R_X(u)&=\tfrac12 T_X+O(|u|+X^{-1/5}) &&(|u|\le1).
 \end{aligned}
$$

Indeed $a=e^u$ and $a^{-1}$ are at most $X^{o(1)}$ on the enlarged interval.
The dilation calculation in the previous note remains uniform. Every fixed
power of these scale factors and $L$ costs $X^{o(1)}$. In particular the
pointwise approximation to the detector still has error $O(X^{-1/2})$
by its $X^{-4/5}$ Taylor bound over $X^{1/10+o(1)}$ terms. The PNT errors
are $X^{-1/2+o(1)}$, and the endpoint and lattice-tail bounds still give
$O(X^{-1/4})$ in the integrated formula. Sieve shifts above $X^{1/5}$ are
negligible by increasing the Schwartz exponent. For $u\le0$, $b(u)=a$
cancels the term $-a$ exactly. The remaining coefficients at $h\ne0$
satisfy $|G(h/a-2)|\ll a^3/|h|^3$, and $G(-2)=0$. This gives the stronger
negative-side decay. The other estimates follow directly from that note.

## 2. Chebyshev approximation with one-sided control

Let $Z$ be the difference of independent Poisson variables of mean $U/2$,
so $\mathbb E e^{tZ}=\exp(U(\cosh t-1))$. For $k=n,r$ use the Chebyshev
polynomials $\mathcal T_j(\cos t)=\cos(jt)$ and define

$$
 B_k(u)=\mathbb E\!\left[\mathbf1_{|Z|\le k}\mathcal T_{|Z|}(1-2u/U)\right],
 \qquad A_k(u)=B_k(u)\operatorname{sinc}^{2k}(4u/U).
$$

The bandwidth of $A_k$ is at most $8k/U$. Each sinc is the characteristic
function of a uniform distribution on $[-4/U,4/U]$. Multiplication by a
polynomial differentiates the compactly supported transform in the sense
of distributions and preserves its support. The same is true for $P A_k$
for every fixed polynomial $P$ when $k>\deg P+1$, in which case the tails
below also show integrability.

On $[0,U]$, the untruncated expectation is $e^{-2u}$ by the characteristic
function of $Z$. Since the Chebyshev argument is in $[-1,1]$, the error
is at most $2e^{-k^2/(4U)}$ by the Chernoff bound at $t=k/(2U)$ and
$\cosh t-1\le t^2$ for small $t$. For $0\le y\le U$, put
$t=\operatorname{arcosh}(1+2y/U)$. By nonnegativity and the moment
generating function,

$$
 0\le B_k(-y)\le\min(e^{2y},e^{2k\sqrt{y/U}}).
$$

For fixed $y$ the omitted negative-side tail tends to zero by Cauchy–Schwarz,
since $\mathbb E\cosh(2tZ)=O_y(1)$. Also the sinc power tends to one at
each fixed argument. Thus $A_k(u)\to e^{-2u}$ on compact intervals.
For $z=|u|/U\ge1$ one has
$|B_k(u)|\le(6z)^k$, so $|A_k(u)|\le(3/8)^k z^{-k}$.

## 3. Recovering the central value

For fixed real $P$, the preceding bounds show that

$$
 \int P(u)A_n(u)R_X(u)\,du
 =\int_{-U}^U P(u)e^{-2u}R_X(u)\,du+o(1).
$$

For $u>0$ use the global $O(L^2)$ bound on $R_X$ against the Chernoff error,
which decays faster than every power of $L$. For the remaining sinc error
use $e^{-2u}|R_X(u)|\ll e^{-u}$. On the negative side the corresponding
majorant is $O(e^u)$ plus an error whose integral against $|P|$ is at most
$O_P((1+U)^{\deg P+1} e^{2U}X^{-1/5})=o(1)$. Outside $[-U,U]$ use the global
bound and the power tail of $A_n$. The same reasoning bounds the integrals
of $A_r R_X$ and $A_r(u+1)R_X(u)$ by $O(1)$, using the enlarged interval.

Polynomials are dense in $L^1(e^{-|u|}\,du)$. Indeed if a bounded function
annihilates them, its product with the weight has a bilateral Laplace
transform analytic for $|\Re z|<1$ with every derivative at zero equal
to zero. Analytic uniqueness and Fourier uniqueness force the function
to vanish almost everywhere. Apply Hahn–Banach duality.

Choose a nonnegative smooth function of integral one supported in
$[-\delta,\delta]$, $0<\delta<1$, then a polynomial $P$ within $\delta$
of this function in that weighted norm. Since $T_X=O(1)$ by the sieve,
the central estimate and the preceding majorants yield

$$
 \limsup_X\left|\int P A_n R_X-\tfrac12 T_X\right|\ll\delta .
$$

The implicit constant is independent of the fixed polynomial. The rate
at which the omitted errors tend to zero may depend on it. Two exact
normalizations are still needed before passing to distinct labels.

## 4. Two small corrections to the coefficients

Let $M_0(f)=\int f$, $M_1(f)=\int f b$, $F=P A_n$, $V=A_r$ and
$D(u)=V(u+1)-V(u)$. We record the estimates that make both corrections
possible. For $p=\deg P$, as $X$ tends to infinity,

$$
\begin{aligned}
 \|F\|_1&\ll_P (1+U)^{p+2}6^n,& |M_1(F)|&\ll_P (1+U)^{p+2}e^{n^2/U},\\
 M_0(V)&\ge e^{0.1r},& M_1(V)&\ge e^{0.008r^2/U},\\
 M_0(D)&=0,& M_1(D)&=(e^{-1}-1)M_1(V)+O(1).
\end{aligned}
$$

For the upper bounds use $|\mathcal T_j(x)|\le6^j$ on $[-1,3]$, the tail
estimate, and $2n\sqrt{y/U}-y\le n^2/U$. Translation gives the last line
since $b(u-1)=e^{-1} b(u)$ for $u\le0$ and $V$ is bounded on the positive
half-line. The same upper bounds for $P=1$, $n$ replaced by $r$, apply
to $V$.

For the first lower bound integrate on $u=-y$, $0.010\le y/U\le0.011$.
There $\mathcal T_r(1+2y/U)\ge e^{0.19r}/2$, and the sinc power is at
least $e^{-0.002r}$ for large $r$. The probability $\mathbb P(Z=r)$ is
at least $e^{-o(r)}$. Indeed take just the event that the second Poisson
variable equals $\lfloor U/2\rfloor$ and the first is larger by $r$.
Stirling gives logarithm $-O(\log U+r^2/U)=-o(r)$. The whole negative
interval down to $-U$ contributes nonnegatively. Possible negative parts
on the positive half-line or in the far tail cost $O(U)$.

For $M_1(V)$ take $y\in[0.01r^2/U,0.01r^2/U+1]$ and the same hyperbolic
angle $t$ as above. By symmetry,
$B_r(-y)=e^{2y}\mathbb P_t(|Z|\le r)$ under exponential tilting by
$e^{tZ}/\mathbb E e^{tZ}$. The tilted mean is $U\sinh t=(0.2+o(1))r$
and variance $U\cosh t=O(U)=o(r^2)$. Hence the probability tends uniformly
to one. The sinc power is $1+o(1)$ there since $r y^2/U^2=o(1)$.
Multiplying by $e^{-y}$ proves the stated bound, as all potentially
negative pieces have bounded weighted integral.

Now set

$$
 \alpha=\frac{1-M_0(F)}{M_0(V)},\qquad
 \beta=\frac{1-M_1(F)-\alpha M_1(V)}{M_1(D)},\qquad
 K_X=F+\alpha V+\beta D.
$$

Both coefficients tend to zero since $r=100n$ and $n^2/U\ge(\log L)^2$.
Both moments are exactly one. Translation preserves bandwidth, and
$\|K_X\|_1\le e^{2r}$ eventually. The two added terms have $o(1)$ effect
against $R_X$ by the bounded integral estimates. This is why it is possible
to impose the diagonal and background normalizations simultaneously.

## 5. The remaining signed inequality

For each fixed precision we now have

$$
 \limsup_X\left|\int K_X H_X+1-\tfrac12T_X\right|\ll\delta .
$$

The sum branch contributes $o(1)$ since the bandwidth tends to zero and
the first positive ordinate is bounded away from zero. The difference
diagonal contributes $-J_q+o(1)$ by $M_0(K_X)=1$. Thus the integral is
$Q_X[K_X]-J_q+o(1)$. Take $\delta=1/j$ for increasing integers $j\ge2$,
choosing a polynomial at each stage. Use stage $j$ beyond a sufficiently
large cutoff that the error is at most $(C+1)/j$ and all norm and
support bounds hold, until the next increasing cutoff. These cutoffs
can be chosen by the uniform estimates without knowing the sign of any
pair statistic. This gives one family with error $o(1)$. The original
comparison $O_X=T_X-1+C_*+o(1)$ proves the statement.

The resulting task is exactly $\limsup Q_X[K_X]>J_q-1$. In the conditional
Lean transfer take the near sequence $2Q_X[K_X]$ and the constant $2J_q$.
The shrinking-window estimates are outside that formal transfer. No
bound for an unweighted gap count, and no ordinary weak convergence
against a fixed bounded test, automatically controls these changing
signed coefficients.
