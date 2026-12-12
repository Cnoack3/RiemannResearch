# A two-scale prime inequality for the Riemann hypothesis

**Paper results, 12 December 2026.** A Gaussian prime sum at two scales gives a single sign test. Its proof uses two successive limits and does not require any spacing estimate. The sign itself remains open. The later sections also give a single complex reading, polynomial schedules with $O_F(\log j/\log\log j)$ real readings outside an exceptional set, and a version using consecutive logarithmic centers.

## The main test

For integers $j\ge4$, $L\ge1$, put $H=jL^2+L$, $W=L^2$ and $E=e^{H+W/4}$. Use only the two finite prime sums

$$
 P_m=\frac1{\sqrt{\pi mW}}\sum_{p\le e^{2mH}}(\log p)
                 e^{-(\log p-mH)^2/(mW)},\qquad m=1,2 .
$$
**Theorem.** RH is equivalent to the inequality

$$
 \boxed{\quad P_1^2+P_2\le 2E P_1\quad}
$$
holding for arbitrarily large $j$ and, at each such $j$, arbitrarily large $L$. More precisely, on RH the inequality is eventually strict for each fixed $j$. If RH fails, the reverse strict inequality holds for every sufficiently large $j$ and, at each such $j$, all sufficiently large $L$. The threshold on $L$ can depend on $j$.

The difference $2EP_1-P_1^2-P_2$ is the determinant

$$
 \det\begin{pmatrix}1&E-P_1\\ E-P_1&E^2-P_2\end{pmatrix}.
$$
The first entry is the time-zero limit of these centered prime sums. The proof below isolates a single dominant conjugate pair with its multiplicity.

## Common notation and contour input

Take $F=\zeta$ or a fixed primitive nonprincipal Dirichlet character $\chi$. Use $c_\zeta(p)=1$, $c_\chi(p)=\Re\chi(p)$, $\delta_\zeta=1$, $\delta_\chi=0$, and $b_\zeta=1$, $b_\chi=1/2$. The multiset $\mathcal Z$ consists of all signed nontrivial zeros with multiplicity, taking the disjoint union for $\chi,\bar\chi$ in the character case. This gives conjugate pairs of equal multiplicity. Put $D=\sup_{\rho=\beta+i\gamma\in\mathcal Z}(\beta-1/2)$. Reflection identifies it with the supremum of the absolute displacement.

For $\eta\in\{0,1\}$, $w\ge1$ and $n/w\ge4$, use the finite reading

$$
 B_\eta(n,w)=e^{-n/2-w/16}
 \left(\delta_F e^{n+i\eta+w/4}
 -\frac1{\sqrt{\pi w}}\sum_{p\le e^{2n}}c_F(p)(\log p)
 e^{-(\log p-n-i\eta)^2/w}\right).
$$
The cutoff and normalization are real in both cases. The complex reading weights each real Gaussian by $e^{1/w}e^{2i(\log p-n)/w}$ when $\eta=1$. Define

$$
 \lambda_j(\rho)=\rho-\tfrac12+\frac{\rho^2-1/4}{4j},
 \qquad d_j=\max_{\rho\in\mathcal Z}\Re\lambda_j(\rho).
$$
The maximum exists by Gaussian damping and discreteness. We have $d_j\to D$ since $d_j\le D+3/(16j)$ and each fixed zero gives a lower bound tending to $\beta-1/2$.

The contour identity of [the heat test](HeatPrimeTest.md), section 3, gives

$$
 B_\eta(n,w)=b_F\sum_{\rho\in\mathcal Z}
 e^{\,n(\rho-1/2)+w(\rho^2-1/4)/4+i\eta\rho}+E_\eta(n,w).
$$
For $w\to\infty$, uniformly in $n\ge4w$,

$$
 E_{\eta,\zeta}=\tfrac12 e^{i\eta/2}+o(1),\qquad
 |E_{\eta,\chi}|\le\tfrac12+o(1).
$$
Here are the details for the imaginary shift. The transform is $e^{(n+i\eta)s+ws^2/4}$ by analytic continuation of the Gaussian integral. The new factor on the shifted contour has modulus at most $e^{|\Im s|}$, absorbed by $e^{-w(\Im s)^2/4}$. The left-edge estimate after normalization is $O_F(e^{-n})$, and any residue at zero is exponentially small after normalization. The absolute weight on real prime arguments increases by at most $e^{1/w}$. Hence the cutoff and all powers of order at least three still contribute $o(1)$ after normalization. For squares, apply the untwisted full prime-power formula with center $(n+i\eta)/2$ and squared bandwidth $w/4$, and divide by two. The extra even powers are negligible. The normalized pole now gives $e^{i\eta/2}/2$. The zero terms have modulus bounded before the factor $1/2$ by

$$
 e^{-(1-\beta)n/2-w\gamma^2/16+|\gamma|/2},
$$
so dominated convergence applies. Character squares are bounded in modulus by the untwisted real squares times $e^{1/w}$. This proves the stated remainder estimates without any critical-line assumption.

## 1. Separating the leading pair

Fix an integer $j\ge4$. For integer $L\to\infty$ set

$$
 H=jL^2+L,\quad W=L^2,\qquad n_m=mH,\quad w_m=mW.
$$
The effective parameter $n_m/w_m$ is $j+1/L$. Alongside the main test, consider the three statistics

$$
 \begin{aligned}
 A^{(1)}_{j,L}&=\frac{\log(1+|B_1(H,W)|)}H,\\
 A^{(2)}_{j,L}&=\max_{1\le m\le2}
 \frac{\log(1+|B_0(n_m,w_m)|)}{n_m},\\
 A^{(4)}_{j,L}&=\max_{1\le m\le4}
 \frac{\log(1+[B_0(n_m,w_m)]_+)}{n_m}.
 \end{aligned}
$$
**Theorem.** For each choice $q=1,2,4$,

$$
 \lim_{L\to\infty} A^{(q)}_{j,L}=[d_j]_+,\qquad
 \lim_{j\to\infty}\lim_{L\to\infty} A^{(q)}_{j,L}=D .
$$
For zeta, RH is equivalent to the following finite inequalities holding for arbitrarily large $j$ and, for each of those $j$, arbitrarily large $L$. Choose just one row.

| Readings | Required inequalities |
| --- | --- |
| One complex | $\lvert B_1(H,W)\rvert\le1$ |
| Two real | $\lvert B_0(n_m,w_m)\rvert\le1$ for $m=1,2$ |
| Four real | $B_0(n_m,w_m)\le1$ for $m=1,2,3,4$ |

For each fixed character, replace 1 by $j$ in the chosen bound. The resulting criterion is equivalent to criticality of that character, allowing central zeros. These are iterated quantifiers. The argument supplies no uniform lower threshold on $L$ as a function of $j$.

**Proof.** Among the maximizers of $\Re\lambda_j$ choose the greatest real part $\beta_0$. The only remaining possible ordinates are $\pm g$ for a single $g\ge0$. Indeed, the real exponent of each term is

$$
 mL^2j\Re\lambda_j(\rho)+mL(\beta-1/2)-\eta\gamma.
$$
After division by $e^{mP}$, where $P=L^2j d_j+L(\beta_0-1/2)$, every other zero contribution tends to zero. This also holds for their sum. For fixed $j$ and large $|\gamma|$ the divided modulus is at most $e^{-\gamma^2/16+|\gamma|}$ for all sufficiently large $L$, by absorbing the bounded real-part terms into $-mL^2\gamma^2/4$. The remaining set is finite.

For $g>0$, write $M$ for the multiplicity at $\beta_0+ig$ and $\theta$ for the imaginary part of $H(\rho-1/2)+W(\rho^2-1/4)/4$ at that zero. The two surviving terms of the divided trace are

$$
 b_F M e^{i\eta\beta_0}
 \left(e^{-\eta g+im\theta}+e^{\eta g-im\theta}\right).
$$
For $\eta=1$ their modulus is at least $b_F M(e^g-e^{-g})>0$. For $\eta=0$ they give $2b_F M\cos(m\theta)$. Either $|\cos\theta|\ge1/2$ or $\cos(2\theta)\le-1/2$. Also, among the five points $0,\theta,\ldots,4\theta$ modulo $2\pi$, two have circular distance at most $2\pi/5$, so some $m\le4$ gives $\cos(m\theta)\ge\cos(2\pi/5)>0$. For $g=0$ a single nonzero constant $b_F M e^{i\eta\beta_0}$ remains, positive in the real readings.

If $d_j>0$, the bounded remainder disappears on this scale. Each statistic is bounded above by $P/H+o(1)$ and below by the same quantity up to $o(1)$. If $d_j\le0$, the upper bound $O_F(1)+O_{F,j}(e^{mP})$ on each absolute reading gives zero logarithmic rate. This proves the limits. On the critical line all terms with $\gamma\ne0$ go to zero by Gaussian domination. Zeta has no central zero, so its complex modulus tends to $1/2$ and its real reading to $1/2$. The character readings stay bounded by the central multiplicity plus $1/2+o(1)$. Conversely $D>0$ forces $d_j>0$ for all large $j$ and hence failure for all sufficiently large $L$ at each such $j$.

### Proof of the two-scale sign test

Write $B_m=B_0(mH,mW)$ in this paragraph. For zeta $B_m=e^{-m(H/2+W/16)}(E^m-P_m)$, so the proposed determinant has the sign of $B_2-B_1^2$. On RH this tends to $1/2-1/4=1/4$. Otherwise fix any sufficiently large $j$ with $d_j>0$. Zeta has no real zero in the strip, so $g>0$. Let $\mu=2M\ge2$. The preceding pair calculation gives

$$
 e^{-2P}(B_1^2-B_2)
 =\mu^2\cos^2\theta-\mu\cos(2\theta)+o(1)
 =\mu\bigl(1+(\mu-2)\cos^2\theta\bigr)+o(1).
$$
This is bounded away from zero uniformly in the phase. It proves the reverse strict sign at every sufficiently large $L$. In particular no subsequence chosen to avoid a phase cancellation is needed.

For a fixed character the analogous test is $2B_1^2-B_2\le j$, with the same iterated quantifiers. Under criticality the left side stays bounded by a constant depending on the character. If $d_j>0$ and $g>0$, the paired coefficient is $\mu=2b_FM=M\ge1$. The normalized difference becomes $\mu(1+(2\mu-2)\cos^2\theta)+o(1)$. If $g=0$, use $\mu=b_FM$, where $M$ counts the copies of the real zero in both functions. The real zero has equal order for $\chi$ and $\bar\chi$, so $\mu\ge1$ and the normalized difference is $2\mu^2-\mu+o(1)>0$ eventually. This includes a possible real zero to the right of the critical line.

### Why positivity of the Gaussian alone is insufficient

The displayed Hankel determinant can have the opposite sign at short times, even for the actual prime measure. Extend $P_m$ to $P_t$ for real $t>0$ and put $T(t)=E^t-P_t$. Then $T(0)=\lim_{t\downarrow0}T(t)=1$. For

$$
 \frac{\log 2}{4H}\le t<\frac{\log 2}{2H}
$$
we have $P_t=0$ and $P_{2t}>0$, so $T(0)T(2t)-T(t)^2<0$. The same failure occurs for the full Gaussian without cutoff as $t\downarrow0$ with $H,W$ fixed. The term at 2 then dominates, giving

$$
 P_t^{\rm full}\sim\frac{\log 2}{\sqrt{\pi tW}}
 e^{-(\log 2-tH)^2/(tW)},\qquad P_{2t}^{\rm full}/P_t^{\rm full}\to\infty .
$$
For the dominance assertion, divide by the term at 2. The ratio for $p>2$ decays to zero, and for small $t$ it is bounded by a summable Gaussian in $\log p$ times $\log p$.

Even the sign at large times depends on the input measure.
Replace the prime measure $\sum_p(\log p)\delta_{\log p}$ by

$$
 \mathbf1_{\{v\ge\log 2\}}(e^v-a e^{v/2})\,dv,\qquad 0<a<\sqrt2 .
$$
This measure is positive and has mass $X-2a\sqrt X+O(1)$ through $\log X$. With the same finite Gaussian windows, the normalized readings tend to $a$ for both $m=1,2$. Indeed, the full-line transforms are $E^m$ and $e^{m(H/2+W/16)}$, and both excluded tails are negligible after normalization by completing the square. Thus the normalized determinant tends to $a(1-a)$, positive at $a=1/2$ and negative at $a=5/4$. The desired sign requires information about primes beyond positivity, the Gaussian convolution identity and even this size of counting error for a general measure.

## 2. Removing the perturbation at almost all integer parameters

Take the unperturbed schedule $W=H/j$ with $H\to\infty$ at fixed integer $j$. The same three inner limits hold outside a set of integers of natural density zero. More precisely, there are $O_F(\sqrt J\log J)$ possible exceptional integers in $[J,2J]$.

To see this, consider the upper envelope of the lines

$$
 \ell_\rho(x)=x(\beta-1/2)+(\beta^2-1/4-\gamma^2)/4 .
$$
On $[J/2,3J]$ every maximizer has $|\gamma|=O_F(\sqrt J)$ by comparison with one fixed zero. Thus only $O_F(\sqrt J\log J)$ lines can occur, by ordinary zero counting. Merge identical lines, which have the same $\beta$ and $|\gamma|$. Each remaining line can be maximal only on an interval, and the envelope has at most the number of lines minus one corners. Away from a corner the maximizing conjugate orbit is unique, and the proof in section 1 applies without the linear perturbation.

In particular, the unperturbed two-scale inequality or the inequalities from any one row, with arbitrarily large $H$ for each tested $j$, characterize criticality if the set $S$ of successful integers has positive upper natural density, meaning $\limsup_{X\to\infty}\#(S\cap[1,X])/X>0$. Under criticality the set is cofinite. Otherwise it has natural density zero.

## 3. A polynomial schedule with short one-sided lists

Now let $j\in[J,2J]$ be an integer, $H=j^2$ and $w=n/j$. Fix any real $r$ with $(\log J)^4\le r\le\sqrt J$. Call $j$ good when the interval $[j-r,j+r]$ contains no corner of the preceding envelope. At most $O_F(r\sqrt J\log J)$ integers fail this condition. In particular for $r=(\log J)^4$, every interval of length $\sqrt J(\log J)^6$ inside $[J,2J]$ contains good integers for all large $J$.

### Localizing the near-maximizers

Let $\rho_0=\beta_0+i t$ be a leader with $t\ge0$. Reflection gives $\beta_0\ge1/2$. Put

$$
 \epsilon=\frac{r}{100J^2},\qquad
 \mathcal M_j=\{\rho\in\mathcal Z:\ d_j-\Re\lambda_j(\rho)\le\epsilon\}.
$$
For good $j$, the affine gap $\ell_{\rho_0}-\ell_\rho$ is nonnegative at $j\pm r$ and at most $j\epsilon$ at $j$ for each $\rho\in\mathcal M_j$. Therefore

$$
 |\beta-\beta_0|\le j\epsilon/r,\qquad
 |\gamma^2-t^2|\le4j\epsilon+(4j+2)j\epsilon/r
 \le 0.16+0.04/J+0.08r/J<0.17
$$
for large $J$. The unit-interval bound gives $|\mathcal M_j|=O_F(\log J)$. The following refinement saves a factor $\log\log J$.

### A local zero count from the supporting line

Set $\delta=12/\log\log J$. We prove

$$
 |\mathcal M_j|\ll_F \frac{\log J}{\log\log J}.
$$
For $t\le1/\delta$ this follows from the unit-interval count. For $t>1/\delta$, all near-maximizers have $||\gamma|-t|<\delta$ and $|\beta-\beta_0|<\delta/2$. Treat the positive ordinates and use conjugation of the full multiset for the others.

For **every** zero with $|\gamma-t|\le3$, maximality at $j$ implies

$$
 (4j+\beta+\beta_0)(\beta-\beta_0)\le\gamma^2-t^2,
 \qquad \beta\le\beta_0+O_F(J^{-1/2}).
$$
Here $t=O_F(\sqrt J)$. For each individual function $Z=\zeta,L(\cdot,\chi)$ or $L(\cdot,\bar\chi)$ under consideration, let $f=Z'/Z$. In the disk centered at $2+it$ of radius $R=2-\beta_0-\delta/2$, $f$ is holomorphic for large $J$. The local product formula from the heat contour calculation gives

$$
 f(u+iv)=\sum_{|\gamma-v|\le1}\frac1{u+iv-\rho}+O_F(\log J)
$$
for the zeros of this individual function, throughout the disk. Indeed, subtract the completed logarithmic derivative at $2+iv$ and sum the distant differences using the unit counts. The same argument works to the right of 2 up to $7/2$. Every displayed summand has nonnegative real part because $|\gamma-t|\le 1+R<3$ and $u\ge\beta_0+\delta/2$. Consequently $\Re f\ge-A$ for $A=C_F\log J$ with a fixed sufficiently large positive $C_F$.

The analytic function $h=f/(2A+f)$ has modulus at most 1 there. In the concentric disk of radius $1/4$, absolute convergence gives $|h|\ll_F1/\log J$. At radius $a=2-\beta_0-\delta$, Hadamard's three-circles theorem gives

$$
 |h|\le(C'_F/\log J)^\theta,\qquad
 \theta=\frac{\log(R/a)}{\log(4R)}
 \ge\frac{\delta}{2R\log(4R)}\ge\frac{\delta}{6}.
$$
Thus $|h|\le e^{-2+o(1)}<1/2$ and $|f(\beta_0+\delta+it)|\le2A$. At this point every near-maximizer with positive ordinate contributes at least $1/(8\delta)$ to the real part of the local sum, since the horizontal distance lies between $\delta/2$ and $3\delta/2$. All its other terms have nonnegative real part. Summing over the functions proves the claimed count. No rate of convergence of $\beta_0$ to the global supremum is needed.

### Detection

Use $K_j=\lceil\log j/\sqrt{\log\log j}\rceil$ for a schedule independent of constants, or $\lceil C_F'\log j/\log\log j\rceil$ for a sufficiently large fixed constant. At each good integer $j$ form

$$
 A_j^+=\max_{1\le m\le K_j}
 \frac{\log(1+[B_0(mH,mH/j)]_+)}{mH}.
$$
Then $A_j^+\to D$ uniformly over good $j$ as $J\to\infty$. Indeed, truncate to $|\gamma|\le2\sqrt j$ as in the heat test, incurring only an exponentially small extra error. The total remainder is eventually at most $3/4$ in modulus. The truncated list contains the leader and $\mathcal M_j$ for all large $j$, by $d_j\to D\ge0$ and the discarded exponent bound $-1/4$. Divide the retained trace by $e^{mHd_j}$. The terms outside $\mathcal M_j$ together have modulus

$$
 O_F(\sqrt J\log J)e^{-H\epsilon}\ll_F\sqrt J\log J\, e^{-r/100}=o(1).
$$
Apply the [finite disk lemma](Analysis/DiskPowerDetection.lean) to $e^{H(\lambda_j(\rho)-d_j)}$ for $\rho\in\mathcal M_j$. At some $m\le8|\mathcal M_j|\le K_j$ the real power sum exceeds $1/4$. Thus the real scaled trace before the factor $b_F$ exceeds $1/8$. The upper bound follows by counting all truncated terms. As in the heat test, this sandwiches $A_j^+$ between $[d_j]_+-O_F(1/H)$ and $[d_j]_++O_F(\log J/H)$.

For this schedule, criticality is equivalent to the bound $B_0\le1$ for zeta, or $B_0\le j$ for a fixed character, at every listed index for a set of integers $j$ of positive upper natural density. Indeed, criticality gives all large $j$, and otherwise only the exceptional integers can succeed at large scales. Equivalently it suffices to check **every** integer in $[J,J+\sqrt J(\log J)^6]$ for arbitrarily large $J$. This last condition involves no unknown set of good integers.

## 4. Absolute readings in a short interval of logarithmic centers

The same $K_j$ readings may be taken at consecutive centers instead of multiples if absolute values are available. At the good parameters of section 3 put

$$
 A_j^{\rm loc}=\max_{H\le n<H+K_j,\ n\in\mathbb Z}
 \frac{\log(1+|B_0(n,n/j)|)}{n},\qquad H=j^2.
$$
Then $A_j^{\rm loc}\to D$ uniformly over good $j$. The positive-density and short-family criteria of section 3 apply with $|B_0|$ in the bound. For an alternative with **no exceptional parameters**, take $K_j=\lceil\sqrt j(\log j)^2\rceil$ instead. This gives the same limit through all integers and requires the bounds only for an unbounded set of $j$.

**Backward recurrence.** For any $k\ge1$ complex numbers $x_i$ of modulus at least one, repetitions permitted, put $U(n)=\sum_{i=1}^k x_i^n$. For every positive integer $H$,

$$
 \max_{H\le n<H+k}|U(n)|\ \ge\
 \left(2^k\binom{H+2k-2}{k-1}\right)^{-1}.
$$
Indeed set $p=H+k-1$ and $y_i=1/x_i$. The generating function $\sum_{\ell\ge0}U(p-\ell)z^\ell$ has denominator $Q=\prod_i(1-y_i z)$ and numerator of degree below $k$. If the maximum is $A$, each numerator coefficient has modulus at most $2^k A$ by multiplying the first $k$ terms by $Q$. The coefficient of $z^\ell$ in $1/Q$ has modulus at most $\binom{\ell+k-1}{k-1}$. The coefficient at $\ell=p$ in the original series is $U(0)=k$. Bounding it by convolution proves the assertion.

**Application.** For the truncated zeros define their nonnegative losses $a_\rho=H(d_j-\Re\lambda_j(\rho))$. Choose $P=H\epsilon$ for good $j$, so at most $M=O_F(\log J/\log\log J)$ of these losses are in $[0,P]$. In the version without exceptions take $P=j^{3/2}$ and the full count $M=O_F(\sqrt j\log j)$ as an upper bound. In both cases $P=o(H)$ and

$$
 \frac{P}{(M+1)M\log H}\longrightarrow\infty.
$$
By ordering the losses and adjoining the endpoints, some open gap $(u,u+\Delta)$ in $[0,P]$ is empty with $\Delta\ge P/(M+1)$. Keep the $k$ terms with $a_\rho\le u$, including a leader. Thus $1\le k\le M$ and $k\le K_j$ eventually. Set

$$
 x_\rho=\exp(\lambda_j(\rho)-d_j+u/H).
$$
The retained moduli are at least one. Every other truncated term satisfies $|x_\rho|^n\le e^{-\Delta}$ for $n\ge H$. The recurrence therefore gives some $n\in[H,H+k)$ at which the full scaled truncated trace has modulus at least

$$
 \exp(-O_F(M\log H))-O_F(\sqrt j\log j)e^{-\Delta}
 \ \ge\ \tfrac12\exp(-O_F(M\log H)).
$$
The unscaled trace is real by conjugation. Its factor $b_F$ is positive and the total additive remainder has modulus at most $3/4$. Restoring the scale and taking the logarithm gives

$$
 A_j^{\rm loc}\ge d_j-\frac PH-O_F(M\log H/H).
$$
The left side is nonnegative and the previous triangle upper bound still holds. This proves the limit without a lower bound for gaps between distinct zeros. Under criticality the same square and central-zero bounds apply uniformly since $n/j\ge j$.

## Scope and references

These are paper deductions from the contour bounds in [HeatPrimeTest.md](HeatPrimeTest.md) and the finite disk inequality. The short-interval recurrence is independent of the disk inequality. The local logarithmic derivative uses the classical completed-product and unit-count estimates in Titchmarsh, *The Theory of the Riemann Zeta-Function*, chapter IX, and Davenport, *Multiplicative Number Theory*, third edition, chapters 12 and 15–16. The analytic interpolation step uses [Hadamard's three-circles theorem](https://haroldpboas.gitlab.io/courses/618-2004a/apr23.pdf). None of these steps proves the required prime inequalities.
