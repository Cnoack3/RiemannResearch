# A sparse Gaussian sign criterion for RH

**Status on 12 December 2026.** This is a paper argument. It gives an equivalence and a quantitative obstruction. The eventual prime inequality remains open. The signed Cesàro Lean modules concern a different kernel and do not certify this note.

## A finite inequality involving primes alone

Put
$$
 t_k=(k+\tfrac12)^{2/3},\qquad w_k=\frac{2}{3\sqrt{t_k}},
 \qquad k=1,2,\ldots .
$$
For $t\ge1$, define
$$
 P(t)=\sum_{|\log p-t|\le 2\sqrt t}(\log p)e^{-(\log p-t)^2},
 \qquad D(t)=\sqrt\pi e^{t+1/4}-P(t),
$$
where $p$ ranges over primes. There are $O((\log X)^{3/2})$ test centers with $e^{t_k}\le X$.

**Theorem.** Each of the following assertions is equivalent to RH.

1. $D(t_k)\ge0$ for all sufficiently large $k$.
2. The quantities $e^{-t_k/2}D(t_k)$ are eventually bounded below by some finite constant.
3. $\sum_{t_k\le T} w_k e^{-t_k/2} [D(t_k)]_+ = O(T)$, where $[u]_+=\max(u,0)$.

In fact, on RH,
$$
 \lim_{T\to\infty}\frac1T\sum_{t_k\le T}
 w_k e^{-t_k/2}[D(t_k)]_+
 = \frac{\sqrt\pi}{2}e^{1/16}.
$$
If RH fails, the limsup is infinite. The first assertion is the simplest to state. The third tolerates occasional large deficits. The second allows the prime sum to overshoot its main term by a bounded multiple of the square root of the test center.

The sign comes from the omitted prime squares. Including them with the usual von Mangoldt weights would remove the deterministic term that gives the strict sign.

## 1. The sample transform retains every pole to the right of the line

First allow all primes, and write
$$
 A(z)=\sum_p (\log p)e^{-(z-\log p)^2}-\sqrt\pi e^{z+1/4}.
$$
The series is entire, by uniform convergence on compact sets. Grouping primes by the unit intervals containing $\log p$ and bounding their number by the count of all integers gives
$$
 |A(x+iy)|\ll(1+x)^2 e^{x+y^2}\quad(x\ge1).
$$
The same grouping, or completing the square in $v-(v-t)^2$ with $v=\log p$, bounds the omitted tail at real $t$ by
$O((1+t)^2 e^{-3t+O(\sqrt t)})$. In particular $-D(t)=A(t)+O(e^{-2t})$ as $t\to\infty$.

Let $f_s(z)=e^{-sz}A(z)$, take the principal branch of $\phi(z)=z^{3/2}$ in the right half-plane, and put
$$
 K(z)=(1+e^{-2\pi i\phi(z)})^{-1}.
$$
The only poles there are the real solutions of $\phi(z)\in\mathbb Z+1/2$. At $t_k$ the residue is $w_k/(2\pi i)$. For an integer $N>1$, set $R=N^{2/3}$ and use the positively oriented region
$1\le x\le R,\ |y|\le\sqrt{x}$. Let $U_R$ be its upper boundary from $R$ to $1$ and $L_R$ its lower boundary from $1$ to $R$, including the vertical segments. The residue theorem and a deformation of the integral of $f_s$ give the exact identity
$$
 \sum_{1<t_k<R} w_k f_s(t_k)=\int_1^R f_s(x)\,dx+
 \int_{U_R} f_s K\,dz+\int_{L_R}f_s(K-1)\,dz .
$$
Here are the boundary estimates. Since
$\partial_y\Im\phi(x+iy)=\frac32\Re\sqrt{x+iy}\ge\frac32\sqrt{x}$,
on the upper and lower curved arcs respectively $|K|$ and $|K-1|$ are at most $(e^{3\pi x}-1)^{-1}$. The two limiting arc integrals thus converge locally uniformly for $\Re s>2-3\pi$. The fixed left segments are entire in $s$. On the right segments with $|y|\le R^{-1/2}$,
$\Re\phi(R+iy)=N+O(y^2/\sqrt R)$, so both kernels stay bounded on their respective segments. For $R^{-1/2}\le |y|\le\sqrt R$, the relevant kernel is $O(e^{-3\pi\sqrt R |y|})$. This absorbs $e^{y^2+|\Im s| |y|}$ uniformly for $s$ in any compact set and $R$ sufficiently large. The right segments tend to zero for $\Re s>1$, where the initial equality is needed.

It follows that
$$
 G(s):=-\sum_{k\ge1} w_k D(t_k)e^{-s t_k}
 =\int_1^\infty e^{-st} A(t)\,dt+Q(s)
 \quad(\Re s>1),
$$
with $Q$ holomorphic for $\Re s>1/2$, including the finite-window correction. In fact that correction is holomorphic for $\Re s>-2$. The quadrature argument is why this discrete sampling introduces no additional poles in the region used below.

For the prime term extend the integration down to $-\infty$. The added integral is entire by Gaussian decay. The bilateral Gaussian integral is
$\sqrt\pi e^{s^2/4}p^{-s}$ for a single prime before multiplication by $\log p$. Consequently
$$
 G(s)=\sqrt\pi e^{s^2/4}\left(-\frac{\zeta'}{\zeta}(s)-H(s)\right)
 -\frac{\sqrt\pi e^{1/4}e^{1-s}}{s-1}+E(s),
 \quad H(s)=\sum_p\sum_{j\ge2}\frac{\log p}{p^{js}} ,
$$
where $E$ and $H$ are holomorphic for $\Re s>1/2$. This is a meromorphic identity there. The two residues at $1$ cancel. The alternating eta series excludes real zeros in $(0,1)$. Thus $G$ is regular at every real point $s>1/2$, and each zero $\rho$ there with nonzero imaginary part and multiplicity $m_\rho$ contributes residue
$$
 -m_\rho\sqrt\pi e^{\rho^2/4}\ne0.
$$
The Gaussian factor never vanishes. No minimum separation between zeros is needed.

## 2. Two short arguments for RH from the lower bounds

We use Landau's theorem for a positive generalized Dirichlet series. In the form needed here, if $\sum a_k e^{-s t_k}$ has $a_k\ge0$, $t_k\uparrow\infty$, and a finite abscissa of convergence $\alpha$, then $\alpha$ is a singularity. Indeed, analyticity at $\alpha$ would give a Taylor disk centered at a real $s_0>\alpha$ reaching a point $s_0-h<\alpha$. Expanding at $s_0$ toward the left and interchanging the nonnegative series gives $\sum a_k e^{-(s_0-h)t_k}<\infty$, a contradiction. Finite initial exceptions change the transform by an entire function.

**Assertions 1 and 2.** For assertion 2 choose $C\ge0$ so $D(t_k)+C e^{t_k/2}\ge0$ eventually. Assertion 1 has $C=0$. The transform of these weighted terms is
$$
 -G(s)+C\sum_k w_k e^{-(s-1/2)t_k}.
$$
The added series is holomorphic for $\Re s>1/2$. The real ray above $1/2$ is regular, so Landau gives convergence there and holomorphy on the full open half-plane. Every candidate right-hand zero would give a pole. Reflection then gives RH.

**Assertion 3.** Split $G=Y_+-Y_-$ where $Y_\pm(s)=\sum_k w_k[\mp D(t_k)]_+e^{-s t_k}$. Assertion 3 makes $Y_-$ holomorphic on $\Re s>1/2$ by partial summation. Then $Y_+=G+Y_-$ is regular on the real ray and has nonnegative coefficients. Landau again gives holomorphy in the half-plane, excluding every right-hand zero.

## 3. Why RH supplies the sign and the exact average

For real $t$ set
$$
 V(t)=\sum_{n\ge2}\Lambda(n)e^{-(t-\log n)^2}.
$$
Gaussian inversion gives $V(t)$ as the vertical integral of
$\sqrt\pi e^{s^2/4+st}(-\zeta'/\zeta)(s)$ on $\Re s=2$, divided by $2\pi i$. Shift to $\Re s=-1$. Standard heights with logarithmic derivative $O(\log^2 |\Im s|)$ suffice on the horizontal segments. Gaussian decay removes those segments and makes the sum over all nontrivial zeros absolutely convergent. The left edge is $O(e^{-t})$ by the functional equation. The point $s=0$ is regular. On RH this gives
$$
 V(t)=\sqrt\pi e^{t+1/4}
 -\sqrt\pi e^{t/2+1/16}\sum_{\gamma} e^{-\gamma^2/4} e^{i\gamma(t+1/4)}
 +O(e^{-t}),
$$
counting all signed ordinates with multiplicity.

The square contribution is
$$
 \sum_p(\log p)e^{-(t-2\log p)^2}
 = \frac{\sqrt\pi}{2}e^{t/2+1/16}+o(e^{t/2}).
$$
For details, put $X=e^{t/2}$ and $g(v)=e^{-4(\log v)^2}$. Divide the sum by $X$, integrate against $d\theta(Xv)/X$, and integrate by parts. The prime number theorem and $\theta(y)\ll y$ give dominated convergence using $v|g'(v)|$, yielding $\int_0^\infty g(v)dv=\sqrt\pi e^{1/16}/2$. The powers $j\ge3$ contribute $O((1+t)^3e^{t/3})$. Indeed, in the bin $m\le j\log p<m+1$ there are $O(m+1)$ possible exponents, at most $e^{(m+1)/3}$ bases per exponent and each weight is at most $m+1$. Summing with Gaussian decay gives the claimed bound.

Subtracting these powers and restoring the negligible window tails gives
$$
 e^{-t/2}D(t)=\sqrt\pi e^{1/16}
 \left(\frac12+\sum_\gamma e^{-\gamma^2/4}e^{i\gamma(t+1/4)}\right)+o(1).
$$
The classical Hadamard zero sum on RH is
$\sum_\gamma(1/4+\gamma^2)^{-1}=2+\gamma_E-\log(4\pi)$.
For $u\ge0$, $(u+1/4)e^{-u/4}\le4e^{-15/16}<2$. Therefore the oscillatory sum has modulus at most
$2(2+\gamma_E-\log(4\pi))<1/2$. This proves strict eventual positivity and boundedness after normalization. No numerical zero list enters.

Finally $t_{k+1}-t_k\sim w_k$ and the mesh tends to zero. For each fixed $\gamma\ne0$, the weighted average of $e^{i\gamma t_k}$ divided by $T$ tends to zero by comparison with its integral. The relative error from replacing $w_k$ by the gap is $o(1)$ on tails, and uniform continuity controls the Riemann-sum error. Also $\sum_{t_k\le T} w_k\sim T$. Absolute summability permits passage through the sum over ordinates. The resulting limit is $\sqrt\pi e^{1/16}/2$.

## 4. A one-sided character test and quantitative loss at a fixed zero

For a primitive nonprincipal character $\chi$, replace $P$ by the same finite prime sum with an additional factor $\Re\chi(p)$ and take $D_\chi=-P_\chi$, with zero main term. Write $D_\zeta=D$. All the sampling estimates remain valid. In the character formula the logarithmic derivative becomes
$$
 -\frac12\left(\frac{L'}{L}(s,\chi)+\frac{L'}{L}(s,\bar\chi)\right),
$$
the prime-power tail uses $\Re(\chi(p)^j)$, and there is no centering pole. Denote the effective multiplicity by
$m(z)=(\operatorname{ord}_zL_\chi+\operatorname{ord}_z L_{\bar\chi})/2$, or by the usual zeta multiplicity in the zeta case. The two residues have the same sign before the common Gaussian factor. An individual character zero cannot disappear by cancellation.

For real $b$ fix a channel $F\in\{\zeta,\chi\}$. Define
$$
 S_{F,b}(T)=\sum_{t_k\le T}w_k e^{-bt_k}[D_F(t_k)]_+,
 \qquad r(z)=m(z)\sqrt\pi\,|e^{z^2/4}|.
$$
For $1/2<b<1$, suppose $S_{F,b}(T)\le B+cT$ for all $T\ge0$, with $B,c\ge0$. Then there is no zero with real part greater than $b$, and every $\rho=b+i\gamma$ satisfies
$$
 r(\rho)+r(b)\le2c .
$$
Indeed the negative part $Y_-$ of the signed prime transform obeys
$Y_-(b+u)=u\int_0^\infty e^{-uT}S_{F,b}(T)dT\le B+c/u$ for $u>0$. For $Y_+$, if its abscissa were $\alpha>b$, Landau would force a singularity of $G_F+Y_-$ at the real point $\alpha$. The only possible singularity is a simple pole with strictly negative residue. Approaching from the right would give $Y_+(\sigma)\to-\infty$, contradicting positivity. This also handles a potential exceptional real character zero. Thus both transforms converge on $\Re s>b$, which excludes all zeros there. Now
$$
 u|G_F(\rho+u)|\le u(Y_++Y_-)(b+u)
 =uG_F(b+u)+2uY_-(b+u).
$$
As $u\downarrow0$, the left side tends to $r(\rho)$ and the first term on the right tends to $-r(b)$. This proves the bound. Equivalently, the excess $S_{F,b}(T)-cT$ is unbounded above for every $c<(r(\rho)+r(b))/2$.

In particular $S_{\chi,1/2}(T)=O_\chi(T)$ implies criticality for that character by applying the result to every $b>1/2$ and using functional-equation reflection. No nonvanishing assumption on the interior real interval is required. The reverse implication also holds, as shown next.

## 5. The fixed-character converse

Assume only that all nontrivial zeros of the fixed primitive nonprincipal $L(s,\chi)$ lie on the critical line. The zeros of $L(s,\bar\chi)$ are the conjugates, so the same holds there. Define
$$
 V_\chi(t)=\sum_{n\ge2}\chi(n)\Lambda(n)e^{-(t-\log n)^2}.
$$
As in section 3, shift the integral of
$\sqrt\pi e^{s^2/4+st}(-L'/L)(s,\chi)$ from $\Re s=2$ to $\Re s=1/4$. No pole at 1 or trivial zero is crossed. We obtain
$$
 V_\chi(t)=-\sqrt\pi\sum_{\rho_\chi}e^{\rho_\chi^2/4+\rho_\chi t}
 +O_\chi(e^{t/4})=O_\chi(e^{t/2}).
$$
Here are details justifying the shift. The classical logarithmic-derivative formula for a primitive character and the unit-interval zero count give, for $1/4\le u\le2$ and $|v|\ge2$,
$$
 \frac{L'}L(u+iv,\chi)=
 \sum_{|\gamma_\chi-v|\le1}\frac1{u+iv-\rho_\chi}
 +O_\chi(\log(2+|v|)).
$$
Indeed, subtract the completed-product formula at $2+iv$. The distant terms are bounded by a constant times $\sum_{|\gamma_\chi-v|>1}|v-\gamma_\chi|^{-2}$, which is $O_\chi(\log(2+|v|))$ by grouping in unit bins. Stirling's formula and absolute convergence on the starting line control the remaining terms. On the new line the horizontal distance from each zero is $1/4$. In each sufficiently high unit interval choose the upper and lower heights independently at distance $\gg_\chi 1/\log(2+|v|)$ from all ordinates by deleting short intervals around the $O_\chi(\log(2+|v|))$ nearby ordinates. The logarithmic derivative is then $O_\chi(\log^2(2+|v|))$ along the horizontal edges. The Gaussian removes both edges and makes the zero sum absolutely convergent, including a possible central zero.

Taking real parts and subtracting the powers $p^j$, $j\ge2$, costs at most the untwisted positive contribution from section 3, which is $O(e^{t/2})$ unconditionally by the prime number theorem. Window truncation is negligible. Hence $|D_\chi(t)|\ll_\chi e^{t/2}$, proving
$$
 \boxed{\text{all strip zeros of }L(s,\chi)\text{ lie on }\Re s=1/2
 \quad\Longleftrightarrow\quad S_{\chi,1/2}(T)=O_\chi(T).}
$$
Only a fixed character is involved. There is no averaging over conductors and no assumption about other characters.

## 6. The exact exponential growth rate

For either $F=\zeta$ or a fixed primitive nonprincipal $F=L(\cdot,\chi)$, write
$$
 \beta_*(F)=\sup\{\Re\rho:F(\rho)=0,\ 0<\Re\rho<1\}.
$$
Reflection gives $1/2\le\beta_*\le1$. In the character case adjoining the zeros of the conjugate does not change the supremum. Unconditionally,
$$
 \boxed{\displaystyle
 \limsup_{T\to\infty}\frac{\log(1+S_{F,1/2}(T))}{T}
 =\beta_*(F)-\frac12.}
$$
Here $T$ measures the logarithm of the prime test center. The right side is also the supremum of the absolute horizontal displacements.

**Upper bound.** If $\beta_*<1$, choose $\beta_*<\sigma<1$ and shift the full prime-power integral only to $\Re s=\sigma$. The fixed separation $\sigma-\beta_*$ and the local formula of section 5 control the logarithmic derivative on this vertical line. For zeta the residue at 1 cancels the centering term exactly. The removed powers cost $O(e^{t/2})$, so $D_F(t)=O_{F,\sigma}(e^{\sigma t})$. This gives
$S_{F,1/2}(T)\ll_{F,\sigma}(1+T)e^{(\sigma-1/2)T}$.
Let $\sigma\downarrow\beta_*$. If $\beta_*=1$, the elementary bound $D_F(t)\ll(1+t)^2e^t$ suffices.

**Lower bound.** Write $\lambda$ for the limsup, which is nonnegative. If $\lambda<\beta_*-1/2$, choose $\lambda<d<b-1/2<\beta_*-1/2$. Then $S_{F,1/2}(T)\ll e^{dT}$. With $a=b-1/2$, partial summation gives the exact identity
$$
 S_{F,b}(T)=e^{-aT} S_{F,1/2}(T)+
 a\int_0^T e^{-au} S_{F,1/2}(u)\,du=O(1).
$$
Section 4 excludes every zero to the right of $b$, contradicting the definition of the supremum. Attainment of the supremum is unnecessary.

Thus even subexponential growth of the weighted deficits suffices for criticality. The sharper linear bound then follows from the converse. The missing step is an unconditional subexponential upper estimate.

## 7. Fourier recovery at the extremal real part

Set $b=\beta_*(F)$, whether or not the supremum is attained. Put $\eta_F=1$ for zeta or for a character with principal square, and $\eta_F=0$ otherwise. For real $\tau$, define
$$
 C_F(\tau)=\sqrt\pi e^{(b+i\tau)^2/4}m(b+i\tau)
 +\mathbf 1_{\{b=1/2,\,\tau=0\}}\,\eta_F\frac{\sqrt\pi}{2}e^{1/16}.
$$
A missing zero has multiplicity zero. In the real character reading of section 4, $m$ is the average of the two multiplicities for $\chi$ and $\bar\chi$, including when $\chi$ is complex.

**Frequency and energy identities.** For every fixed real $\tau$,
$$
 \lim_{T\to\infty}\frac1T\sum_{t_k\le T} w_k
 e^{-(b+i\tau)t_k}D_F(t_k)=C_F(\tau),
 \qquad
 \lim_{T\to\infty}\frac1T\sum_{t_k\le T} w_k
 e^{-2bt_k}|D_F(t_k)|^2=\sum_{\nu}|C_F(\nu)|^2 .
$$
The sum runs over distinct frequencies with nonzero coefficient. For the **complex** reading obtained by using $\chi(p)$ in place of $\Re\chi(p)$, both identities hold with $m(z)=\operatorname{ord}_z L(\cdot,\chi)$. Thus each individual character multiplicity is recovered by subtracting the explicit square term when present and dividing by the nonzero Gaussian factor.

**Proof.** Shift the prime-power integral of section 3 or 5 unconditionally to $\Re s=-1/2$. The local logarithmic-derivative formula extends to this fixed strip for large heights by the same product argument. The functional equation bounds the logarithmic derivative on the left edge, since the reflected real part is $3/2$. A possible trivial character zero at 0 contributes only a constant. The left integral is $O_F(e^{-t/2})$, and all nontrivial zeros are crossed. For a complex character take the real part only after this calculation if the reading is real. The conjugate character contributes exactly the reflected frequencies and gives the indicated average.

The prime squares give
$$
 \sum_p\chi(p)^2(\log p)e^{-(t-2\log p)^2}
 =\eta_F\frac{\sqrt\pi}{2}e^{t/2+1/16}+o_F(e^{t/2}).
$$
This follows by the integration by parts in section 3 with $\theta_{\chi^2}(y)=\sum_{p\le y}\chi(p)^2\log p$. The fixed-modulus prime number theorem in arithmetic progressions gives $\theta_{\chi^2}(y)/y\to\eta_F$, and the ordinary Chebyshev bound dominates the absolute value. For zeta use the untwisted formula. Higher powers and finite-window corrections are $o(e^{t/2})$.

The centering removes the zeta pole. Each remaining zero contributes after normalization a coefficient of modulus at most $\sqrt\pi e^{1/4}e^{-\gamma^2/4}$ per occurrence times $e^{(\beta-b)t}\le1$. The unit-interval count makes this majorant summable. Dominated convergence eliminates the terms with $\beta<b$, even if those real parts approach $b$. Consequently
$$
 e^{-bt}D_F(t)=f_F(t)+o(1),\qquad
 f_F(t)=\sum_\nu C_F(\nu)e^{i\nu t},\qquad
 \sum_\nu|C_F(\nu)|<\infty.
$$
The series converges uniformly. Apply the mesh averaging argument of section 3 first to the individual characters $e^{i(\nu-\tau)t}$, then to the absolutely convergent double series for $|f_F|^2$. This proves both identities with no spacing or simplicity condition.

**Attainment from a single side.** For the real reading the limit
$$
 L_F=\lim_{T\to\infty} S_{F,b}(T)/T
$$
exists. Indeed, $f_F$ is real and bounded. Approximate $[u]_+$ uniformly on its range by real polynomials. Each polynomial of $f_F$ has an absolutely convergent Fourier expansion whose sampled average exists, and the normalized mass of the mesh tends to one. The error $o(1)$ also disappears since the positive-part map is Lipschitz. Using $|u|=2[u]_+-u$ gives
$$
 2L_F-C_F(0)=\lim_{T\to\infty}\frac1T\sum_{t_k\le T}w_k|f_F(t_k)|
 \ \ge\ |C_F(\tau)|\qquad(\tau\in\mathbb R).
$$
Since $C_F(0)\ge0$, any nonzero coefficient forces $L_F>0$. If $b>1/2$, the square term is absent, so $L_F>0$ holds **exactly when a zero attains the supremum**. In the nonattained case $e^{-bt}D_F(t)\to0$ while the limsup exponent of section 6 still detects $b$. For $b=1/2$ all strip zeros lie on that line and the explicit square atom must be kept.

## Continuation

The direct zeta target is the finite inequality in assertion 1. The less restrictive target in assertion 2 allows an arbitrary fixed multiple of $e^{t_k/2}$ on the upper side of the prime sum. For the character program start with the positive deficits in section 4. A bound averaged over characters or an averaged zero-density estimate does not by itself control a fixed character or a fixed pole.

For formalization, isolate the contour identity with its two remainder integrals, prove local uniform convergence on compact subsets, then formalize the positive-series abscissa lemma. Keep the prime-square subtraction explicit. The weighted positive-part argument can then be reused for real and complex characters.

## References and scope

- K. Mahatab and A. Mukhopadhyay, [Measure Theoretic Aspects of Oscillations of Error Terms](https://arxiv.org/abs/1512.03144), theorem 3.1, for Landau's positive Mellin principle. The discrete proof used above is included in section 2.
- H. Davenport, [Multiplicative Number Theory](https://link.springer.com/book/9780387950976), third edition, chapters 12, 15–16 and 20, for the completed-product logarithmic derivative, the local zero estimates for primitive characters and the fixed-modulus prime number theorem used in sections 5–7.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, chapter IX, especially §9.6, for the local logarithmic-derivative estimate and zero counts giving admissible horizontal heights. The Gaussian multiplier and sampling contour above are derived here.
- R. P. Brent, D. J. Platt and T. S. Trudgian, [Accurate estimation of sums over zeros of the Riemann zeta-function](https://arxiv.org/abs/2009.13791), remark 2 after equation (25), for the reciprocal zero sum under RH. Their displayed sum over positive ordinates is doubled here.
