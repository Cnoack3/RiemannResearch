# Common ordinate weights and recovery of shifted prime overlaps

## 01. Main results

Let $x\to\infty$ through real values, $\ell=\log x$, $W=(x,2x]\cap\mathbb{Z}$. Unless indicated otherwise, assume RH. Use a single nonnegative weight $w$ for all sites and count each positive zeta ordinate $\gamma$ with multiplicity. For a finite or infinite cutoff $T$ with finite positive mass, define

$$
 G_{rs}=\frac{\sum_{0<\gamma\le T} w(\gamma)\cos(\gamma\log(r/s))}
                  {\sum_{0<\gamma\le T} w(\gamma)},\qquad
 \mathcal{E}(U)=\max_{A,B\subseteq U}\left|\sum_{r\in A,s\in B}G_{rs}-|A\cap B|\right|.
$$

The two main universes are $U_1=W$ and $U_6=\{r\in W:r\equiv1\bmod6,\ r-2>x\}$. Write $g=1,6$ respectively. All estimates hold simultaneously on every subset of the specified universe.

**Main conclusions.** The proposed two Gaussians give errors smaller than every fixed negative power of $x$ at $T=2x^{1+\varepsilon}\ell$. Retuning the center and width gives $\mathcal{E}(U_g)=O_g(\ell^{-1/2})$ already at $T=(8/g)x\ell$. Among all common positive cosine averages, the optimal leading constant for bounded absolute error is $2/g$. The same constant holds for universal strict collision tests.

### Finite observation schedules

Let $h(t)=\mathrm{e}^{-(t-H)^2/D^2}+\mathrm{e}^{-(t+H)^2/D^2}$. In the first three rows $w=h$. The cutoff is part of each theorem and the denominator is recomputed after truncation.

| Width $D$ | Center $H$ | Last ordinate $T$ | Absolute error |
| --- | --- | --- | --- |
| $x^{1+\varepsilon}$ | $D\ell$ | $2H$ | $O_{A,\varepsilon}(x^{-A})$ for all $A$ |
| $4x\sqrt\ell/g$ | $D\ell$ | $2H$ | $O_g(1/\ell)$ |
| $4x\sqrt\ell/g$ | $D\sqrt\ell$ | $2H$ | $O_g(1/\sqrt\ell)$ |
| Different weight in §7 | — | $(2x/g)(\ell+2\log\ell)$ | $O_g(1/\sqrt\ell)$ |

### What the estimates decide

Every collision budget can be tested by the same matrix. In the aligned prime application a reading above $1/2$ on arbitrarily large windows is equivalent to unbounded twins. Independent positivity remains open. The upper bounds here are paper proofs. Section 13 separates the finite Lean declarations from the analytic inputs. Simplicity is optional throughout.

## 02. Exact formula and separation

For $\nu=|\log(r/s)|$ put $f(t)=w(t)\cos(\nu t)$ and use angular frequency
$\widehat f(v)=\int_{\mathbb{R}}f(t)\mathrm{e}^{-\mathrm{i} vt}\,\mathrm{d} t$. Define

$$
 \Omega(z)=\tfrac12\{\psi(1/4+\mathrm{i} z/2)+\psi(1/4-\mathrm{i} z/2)\}-\log\pi,
 \qquad \psi=\Gamma'/\Gamma .
$$

This meromorphic continuation matters. Taking a real part after shifting a contour would lose analyticity. On the real axis $\Omega(t)=\Re\psi(1/4+\mathrm{i} t/2)-\log\pi$.

### The signed identity

Let $S_w(\nu)$ sum over *both* signs of the ordinates, without a cutoff. For real even $w$ satisfying the strip hypotheses below, Guinand–Weil [1, Lemma 4] under RH reads

$$
\begin{aligned}
 S_w(\nu)&=2w(\mathrm{i}/2)\cosh(\nu/2)
  +\frac{1}{2\pi}\int_\mathbb{R} w(t)\Omega(t)\mathrm{e}^{\mathrm{i}\nu t}\,\mathrm{d} t \\
 &-\frac{1}{2\pi}\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
 \left[\widehat w(\log n-\nu)+\widehat w(\log n+\nu)\right].
\end{aligned}\tag{1}
$$

Indeed the transform in [1] is evaluated at $\pm\log n/(2\pi)$, and multiplication by the cosine gives two translates with coefficients $1/2$. Evenness absorbs the second copy. The $\log\pi$ term belongs to $\Omega$. There is no zero at $1/2$ since the alternating eta series there is positive. Thus $S_w(0)$ is twice the positive mass and $S_w(\nu)/S_w(0)$ is exactly the full kernel.

The test in [1] must be analytic for $|\Im t|\le1/2+\eta$ for some $\eta>0$, real on the real axis and $O((1+|t|)^{-1-\delta})$ uniformly there for some $\delta>0$. The Gaussian is entire. In a fixed strip of width $b$ each bump has modulus at most $\mathrm{e}^{b^2/D^2}\mathrm{e}^{-(\Re t\mp H)^2/D^2}$ and the cosine costs at most $\mathrm{e}^{b\log2}$. These checks are for each fixed $x$. A discontinuous truncation is never inserted into (1).

### Integer frequencies

Take $r>s$ in $W$, $j=r-s$ and $k=2s-r$. Then $j,k\ge1$ and

$$
 \nu\ge j/r\ge j/(2x),\qquad
 \log2-\nu=\log(1+k/r)\ge k/(2s)\ge k/(4x).\tag{2}
$$

For $n\ge3$ the distance to either signed logarithm is at least $\log(n/2)$. The same bounds for reversed sites follow by reflection. In $U_g$, $j$ is a multiple of $g$. For any fixed $k$, the constraints $x<s\le x+k/2$ allow at most $1+k/2$ ordered pairs with $r>s$. This last count makes the near-resonance at $2$ harmless even at the shorter scales.

## 03. Mass, derivatives and prime powers

In the Gaussian estimates take $D\gg x$, $H\ge D$, with $D,H$ at most polynomial in $x$. Write $L=H/D$ and $M=S_h(0)$. The real-axis Stirling estimate [2] gives

$$
 \Omega(t)=\log(|t|/(2\pi))+O(1/|t|)\quad(|t|\ge2),\qquad
 |\Omega(t)|\ll\log(3+|t|).
$$

For $m\ge1$, $|\Omega^{(m)}(t)|\ll_m(1+|t|)^{-m}$. Indeed on $|z-t|\le |t|/4$ for $|t|\ge2$ the two digamma arguments stay in closed sectors away from the negative real axis. Subtracting $\log(|t|/(2\pi))$ leaves a bounded analytic function there. Use Cauchy's estimate, then compactness near the origin in $|\Im z|<1/2$.

For comparison, a smooth cutoff to $|t-H|\le H/2$, equal to one for $|t-H|\le H/4$, has derivatives $O_m(H^{-m})$ by rescaling. The $j$th derivative of a Gaussian bump has $L^1$ norm $O_j(D^{1-j})$ by substitution. Leibniz and $m$ integrations by parts thus bound the localized integral by $O_m(D\log H\,(D\nu)^{-m})$. Its complement costs $O(D\log H\,\mathrm{e}^{-L^2/32})$ by extracting half the Gaussian exponent. The negative bump is identical by reflection. This proves the proposed power saving for fixed $\varepsilon$ once the other terms are controlled. Section 4 gives stronger decay.

### Gaussian transform and the diagonal

Direct integration yields

$$
 \widehat h(v)=2\sqrt\pi D\,\mathrm{e}^{-D^2v^2/4}\cos(Hv),\qquad
 2h(\mathrm{i}/2)\cosh(\nu/2)=4\mathrm{e}^{-L^2+1/(4D^2)}\cos(H/D^2)\cosh(\nu/2).
$$

For $n\ge3$ the absolute prime sum in (1) is $O(D\mathrm{e}^{-cD^2})$. Extract half the exponent at $\log(3/2)$ and sum the other half using
$\sum_{n\ge3}(\log n)n^{-1/2}\mathrm{e}^{-\log^2(n/2)/8}<\infty$.
For $n=2$ keep $O(D\mathrm{e}^{-D^2(\log2-\nu)^2/4})$. All prime terms are exponentially small at $\nu=0$.

For one bump,
$\int\mathrm{e}^{-(t-H)^2/D^2}\Omega(t)\,\mathrm{d} t=\sqrt\pi D\log(H/(2\pi))+O(D)$.
To see the uniform error, replace $\Omega(t)$ by $\log((2+|t|)/(2\pi))+O(1)$ and put $v=(t-H)/D$. The positive part of the log ratio to $H$ is bounded by $O(1+|v|)$. For $|t|\ge H/2$ the negative part is bounded. On $|t|<H/2$ its integral is $O(H\mathrm{e}^{-L^2/4})=O(D)$ by integrating $\log(H/|t|)$. Thus

$$
 M=\frac{D}{\sqrt\pi}\log(H/(2\pi))+O(D)\asymp D\log H.\tag{3}
$$

## 04. A contour shift with all residues

Let $0<\nu<\log2$. Choose $y=2\lfloor D^2\nu/4\rfloor$, the largest even integer at most $D^2\nu/2$. The poles of $\Omega$ in the upper half-plane occur at $\mathrm{i}\lambda_j$ for $\lambda_j=2j+1/2$ and $j\ge0$. Each residue is $\mathrm{i}$, since $\psi$ has residue $-1$ and the inner derivative is $\mathrm{i}/2$. On the line $\Im z=y$,

$$
 |\Omega(t+\mathrm{i} y)|\ll\log(3+y+|t|).
$$

For the first digamma argument use $\psi(z)=\psi(1-z)-\pi\cot(\pi z)$ if $y>0$. Its real part before reflection is $1/4-y/2$, so the cotangent is uniformly bounded. The remaining estimates follow from Stirling. For fixed parameters the vertical sides tend to zero by the Gaussian, using the same reflection bound at large real part.

### Exact shifted integral

The archimedean term in (1) equals

$$
\begin{aligned}
 &\frac{1}{2\pi}\int_{\mathbb{R}}h(t+\mathrm{i} y)\Omega(t+\mathrm{i} y)\mathrm{e}^{\mathrm{i}\nu(t+\mathrm{i} y)}\,\mathrm{d} t
 -\sum_{\lambda_j<y}h(\mathrm{i}\lambda_j)\mathrm{e}^{-\nu\lambda_j}.
\end{aligned}\tag{4}
$$

The minus sign comes from $\mathrm{i}\cdot\mathrm{i}=-1$. Each shifted bump contributes the modulus factor

$$
 \mathrm{e}^{y^2/D^2-y\nu}=\mathrm{e}^{-D^2\nu^2/4+(y-D^2\nu/2)^2/D^2}
 \le \mathrm{e}^{-D^2\nu^2/4+4/D^2}.
$$

Since $y\le D^2$ and $D\le H$, the integral is $O(D\log H\,\mathrm{e}^{-D^2\nu^2/4})$. For the residues use

$$
 h(\mathrm{i}\lambda)=2\mathrm{e}^{-L^2+\lambda^2/D^2}\cos(2H\lambda/D^2),\qquad
 \lambda^2/D^2-\nu\lambda\le-\nu\lambda/2\quad(0<\lambda<y).
$$

Their absolute sum is $O(\mathrm{e}^{-L^2}/\nu)$ by a geometric series. Combining (1), (3) and (4) gives the central estimate for the infinite Gaussian kernel.

$$
 |G^\infty_{rs}|\ll
 \mathrm{e}^{-D^2\nu^2/4}+\frac{\mathrm{e}^{-L^2}}{D\nu\log H

 +\frac{\mathrm{e}^{-D^2(\log2-\nu)^2/4}}{\log H}
 +\mathrm{e}^{-cD^2}.\tag{5}
$$
}
For $W$, (2) gives a uniform bound $O(\mathrm{e}^{-D^2/(64x^2)}+\mathrm{e}^{-L^2})$. In particular $D=x^{1+\varepsilon}$ and $L=\ell$ give $O_{A,\varepsilon}(x^{-A})$ for every fixed $A>0$. Neither a simple-zero assumption nor an estimate on the spacing of ordinates has entered.

## 05. Truncation at a finite height

By Riemann–von Mangoldt [3], an interval $[v,v+1]$ at $v\ge0$ contains $O(\log(v+3))$ positive occurrences. This also proves absolute convergence of the zero sums used here. For $T=H+BD$, $B\ge1$, with the parameters polynomial in $x$, let $\rho$ be the fraction of positive mass discarded. Partition into intervals of length $D$ starting at $T$. The $j$th has weight at most $2\mathrm{e}^{-(B+j)^2}$ per occurrence. Consequently

$$
 \rho\ll \frac{\sum_{j\ge0}\mathrm{e}^{-(B+j)^2}\log(3+T+(j+1)D)}{\log H}
 \ll \mathrm{e}^{-B^2}.
$$

The constants may depend on the polynomial growth bounds. In all schedules here $\rho=o(1)$. Exactly $G^\infty=(1-\rho)G^T+\rho G^{\rm tail}$, with the last term zero for an empty tail. Thus $|G^T_{rs}-G^\infty_{rs}|\le2\rho$. With $T=2H$ the original proposal keeps every power of saving, even after multiplying by $O(x^2)$.

### A quadratic estimate for the shorter cutoffs

For $P(t)=\sum_{r\in W}a_r\mathrm{e}^{\mathrm{i} t\log(r/x)}$ and any $v\ge0$,

$$
 \sum_{v\le\gamma\le v+x}|P(\gamma)|^2\ll
 x\log(3+v+x)\sum_r |a_r|^2 .\tag{6}
$$

On each unit interval $J$ one has $\sup_J|P|^2\le2\int_J(|P|^2+|P'|^2)$ by choosing a point below the mean square and using Cauchy--Schwarz. Apply the local zero count and cover by consecutive unit intervals. A constant times a Gaussian of width $2x$ centered at the interval midpoint majorizes their union. After integration against $|P|^2$, the absolute matrix entries are $O(x\mathrm{e}^{-(r-s)^2/4})$ by (2). The row sums are $O(x)$ and $2|a_ra_s|\le|a_r|^2+|a_s|^2$. For $P'$ the coefficient multiplier has modulus $\le\log2$.

Now let $D=4x\sqrt\ell/g$, $L=\sqrt\ell$, $T=2H$. On the $j$th interval of length $x$ beyond $T$, $h\le2\mathrm{e}^{-\ell-gj/2}$. Divide (6) by the full positive mass and sum. The removed quadratic form is $O_g(\|a\|_2^2/(x\sqrt\ell))$. Its contribution to a cross reading on $A,B$ is $O_g(\sqrt{|A||B|}/(x\sqrt\ell))$ by Cauchy--Schwarz. A singleton gives $\rho=O_g(1/(x\sqrt\ell))$. Writing $C$ for the cross reading and $R$ for the removed cross term divided by the full mass, the exact correction is

$$
 C^T-I=\frac{C^\infty-I-R+\rho I}{1-\rho},\qquad I=|A\cap B|.\tag{7}
$$

## 06. Summing over every support pair

For $D=4x\sqrt\ell/g$ and $L\ge\sqrt\ell$, sum (5) only over $r>s$ in $U_g$. By symmetry this suffices for arbitrary, even overlapping, supports. Write $r-s=gm$ and use
$(2x/r)^2\ge1+(2x-r)/x$ to get

$$
 \sum_{r>s}\mathrm{e}^{-D^2\nu^2/4}
 \le\sum_{m\ge1}x^{-m^2}\sum_{r\le2x,\ r\in W}\mathrm{e}^{-m^2\ell(2x-r)/x}
 \le\sum_{m\ge1}x^{-m^2}\left(1+\frac{x}{m^2\ell}\right)\ll\ell^{-1}.
$$

The endpoint factor matters. Replacing every adjacent contribution by $x^{-1}$ would give only a bounded error. Also $\sum_{r>s}1/\nu\ll x^2\ell$ by (2), so the residue contribution is

$$
 \ll \frac{\mathrm{e}^{-L^2}x^2\ell}{D\log H}\ll_g x\mathrm{e}^{-L^2}/\sqrt\ell .
$$

For $n=2$ use the count at fixed $k$ from §2. Its total is

$$
 \ll\frac{1}{\log H}\sum_{k\ge1}(1+k)x^{-k^2/(4g^2)}
 \ll_g x^{-1/(4g^2)}/\ell .
$$

The remaining primes cost $O(x^2\mathrm{e}^{-cD^2})$. This proves the two middle rows of §1 for the full ensemble. Apply (7) and §5 for $L=\sqrt\ell$. For $L=\ell$ the crude $O(x^2\rho)$ bound suffices.

### Which growth rates retain all powers?

With $T=2H$, (5) and §5 show that

$$
 \frac{D}{x\sqrt\ell}\to\infty,\qquad \frac{H}{D\sqrt\ell}\to\infty
 \quad\Longrightarrow\quad
 \mathcal{E}(W)=O_A(x^{-A})\quad\text{for every fixed }A.\tag{8}
$$

Hence $T=x\ell\,\omega(x)$ works for any arbitrarily slowly diverging positive $\omega$, by taking both ratios equal to $\sqrt{\omega/2}$. With the prescribed $H=D\ell$, it suffices to take $D=x\sqrt\ell\,\omega(x)$. The distinction between one prescribed power and all powers is essential. For instance $D=8x\sqrt{(A+3)\ell}$, $H=D\sqrt{(A+3)\ell}$, $T=2H$ gives $O_A(x^{-A})$ for all supports at that one requested precision.

**Aligned application.** On the complete pair endpoints, $D=(2/3)x\sqrt\ell$, $H=(2/3)x\ell$ and $T=(4/3)x\ell$ suffice even when every competitor is selected after seeing the common kernel.

## 07. A different weight for the sharp constant

The Gaussian proof is complete. We now allow any nonnegative common weights. The following construction brings the leading constant down to $2/g$. It uses the variation of the archimedean density explicitly.

### A positive analytic multiplier

Set $a_n=n+1/4$. The digamma expansion [2, 5.7.6] gives, off the poles,

$$
 \Omega(z)=-\gamma_{\rm E}-\log\pi+
 \sum_{n\ge0}\left(\frac{1}{n+1}-\frac{a_n}{a_n^2+z^2/4}\right).
$$

As a function of $z^2$ it is strictly increasing on each real interval between poles, with imaginary part of the sign of $\Im(z^2)$ when this is nonzero. These facts follow termwise by local uniform convergence. It is negative at zero and tends to $+\infty$ along the positive real $z$ axis. There is exactly one positive real root $\lambda$, simple, and no roots with $-1/4<z^2\le0$. The pole at $z=\mathrm{i}/2$ is isolated, so some $b>1/2$ leaves no further roots in $|\Im z|\le b$. Thus

$$
 Q(z)=\frac{z^2-\lambda^2}{\Omega(z)}
$$

extends analytically across $\pm\lambda$ and $\pm\mathrm{i}/2$, is positive on $\mathbb{R}$, and vanishes at the latter two points. In that strip, uniformly as $|t|\to\infty$,

$$
 Q^{(j)}(t+\mathrm{i} v)\ll |t|^{2-j}/\log|t|\ \ (0\le j\le2),\qquad
 |Q'''(t+\mathrm{i} v)|\ll (|t|\log^2|t|)^{-1}.
$$

Indeed on $|z-t|\le|t|/4$, $\Omega(z)=\log(|t|/(2\pi))+O(1)$ as in §3. Subtract $(z^2-\lambda^2)/\log(|t|/(2\pi))$ from $Q$ there. The difference is $O(t^2/\log^2|t|)$ and the polynomial has zero third derivative. Apply Cauchy's estimate on smaller disks.

### The window

Take $T=(2x/g)(\ell+2\log\ell)$, $2BT=gT/(2x)-8\pi-1$, $m=BT$ and $Y=T/\sqrt m\asymp_g x\sqrt\ell$. In this section $B>0$ is a bandwidth parameter. Use $\operatorname{sinc} z=\sin(z)/z$, $\operatorname{sinhc} z=\sinh(z)/z$ with continuous values at zero. Define

$$
 p(z)=\frac{\operatorname{sinc}(B\sqrt{z^2-T^2})}{\operatorname{sinhc} m}
             \operatorname{sinc}(\pi z/T)^4,\qquad w(z)=Q(z)p(z)^2.\tag{9}
$$

The power series makes the square root unambiguous. In any fixed strip $p=O_{x}((1+|\Re z|)^{-5})$ by the large-$z$ square root expansion. Thus (1) applies to $w$ and its cosine modulations. The pole term is exactly zero.

## 08. Fourier support and arithmetic terms

Let $(u,v,w_0)$ be uniform on the unit sphere in $\mathbb{R}^3$. By rotation and the uniform one-coordinate marginal, $\mathbb E\mathrm{e}^{su+tv}=\operatorname{sinhc}(\sqrt{s^2+t^2})$ for real $s,t$, hence for complex arguments by analyticity. Taking $s=\mathrm{i} Bz$, $t=m$ shows that the first quotient in (9) is the characteristic function of $Bu$ under the probability tilt $\mathrm{e}^{mv}/\operatorname{sinhc} m$. Each remaining sinc is the characteristic function of a uniform variable on $[-\pi/T,\pi/T]$. Therefore

$$
 p(t)^2=\int\mathrm{e}^{\mathrm{i} t\xi}\,\mathrm{d}\mu(\xi),\qquad
 \operatorname{supp}\mu\subset[-b_*,b_*],\qquad b_*=2B+8\pi/T=g/(2x)-1/T,
$$

where $\mu$ is a probability. Since $p^2$ and $t^2p^2$ are integrable, inversion and two differentiations show that the Fourier transform of
$\Omega(t)w(t)=(t^2-\lambda^2)p(t)^2$ vanishes outside this interval. Hence the archimedean term in (1) is zero off the diagonal by (2).

### The transform of the weight

For $|v|>b_*$ and $\eta=|v|-b_*$ one has

$$
 \widehat w(v)=\int\frac{\widehat{Q'''}(v-\xi)}{(\mathrm{i}(v-\xi))^3}\,\mathrm{d}\mu(\xi),
 \qquad |\widehat w(v)|\ll \mathrm{e}^{-b\eta}\eta^{-3}.\tag{10}
$$

Insert a smooth cutoff $\chi(t/R)$ equal to one for $|t|\le R$ and zero for $|t|\ge2R$. Use Fubini and integrate by parts three times on $Q\chi$. Its third derivative tends in $L^1$ to $Q'''$ by §7, as each shell term costs $O(1/\log R)$. Pass to the limit, then shift $Q'''$ to imaginary part $-b\,\mathrm{sgn}(v-\xi)$ using the uniform integrability and decay from §7. This proves (10) without a transform of the growing function $Q$ in isolation.

### Bounds at and beyond the edge

For $|t|\le T/2$, $|p(t)|\ll\mathrm{e}^{-t^2/(2Y^2)}$ by the hyperbolic sine quotient. On $T/2\le|t|\le T$ it is $O(m\mathrm{e}^{-(1-\sqrt3/2)m})$. For $u=|t|/T>1$,

$$
 |p(t)|\ll \frac{\mathrm{e}^{-m}}{\sqrt{u^2-1}}\min\{(u-1)/u,1/u\}^4
 \ll \mathrm{e}^{-m}u^{-4}.
$$

The zero at the cutoff controls the apparent singularity. Integrating against $Q(t)\ll(1+t^2)/\log(2+|t|)$ gives $\int_\mathbb{R} w\ll Y^3/\log Y$ by splitting the first range at $\sqrt Y$. Also $p(t)\gg1$ on $[Y/2,Y]$ since $m-m\sqrt{1-(t/T)^2}\le1$ there. By [3] this interval contains $\gg Y\log Y$ ordinates. The full mass is $\gg Y^3$.

## 09. Optimal upper bound and the exact test

For $n\ge3$ the sum in (1) is $O(1)$ per pair by (10), since $b>1/2$ and $\log n-\nu\ge\log(n/2)$. The $n=2$ translate at $\log2+\nu$ also costs $O(1)$. For the other translate, handle $k=2s-r\le4g$ by $|\widehat w|\le\int w$. There are $O_g(1)$ such pairs. For $k>4g$, (2) gives $\log2-\nu-b_*\ge k/(8x)$. Their total cost is
$O(\sum_{k>4g}(1+k)(x/k)^3)=O(x^3)$.
Dividing by the mass gives $\mathcal{E}(U_g)\ll_g1/\ell$ before truncation.

On each dyadic interval $[R,2R]$ with $R\ge T$, (6) summed over intervals of length $x$ bounds the unweighted quadratic sum by $O(R\log R\,\|a\|_2^2)$. The tail bound in §8 gives $w(t)\ll R^2\mathrm{e}^{-2m}(T/R)^8/\log R$ there. The omitted weighted quadratic form therefore costs $O(T^3\mathrm{e}^{-2m}\|a\|_2^2)$. As in (7), after division and renormalization the full change in any overlap estimate is

$$
 O_g(x m^{3/2}\mathrm{e}^{-2m})=O_g(\ell^{-1/2}),
 \qquad 2m=\ell+2\log\ell-8\pi-1 .
$$

This proves the final row of §1. The same proof works with $2\log\ell$ replaced by $\alpha\log\ell$ for any fixed $\alpha>3/2$, with tail error $O_g(\ell^{3/2-\alpha})$.

### One matrix, every budget

For $A,B\subseteq U$, let $a=|A|$, $k=|B|$, $I=|A\cap B|$, $g_s=\sum_{r\in A}G_{rs}$ and $P_A(t)=\sum_{r\in A}r^{\mathrm{i} t}$. With $\langle\cdot\rangle$ the chosen normalized occurrence average,

$$
 C(A,B)=\langle\Re(P_A\overline{P_B})\rangle
 =\sum_{s\in B}g_s=I+\sum_{s\in B}\sum_{r\in A\setminus\{s\}}G_{rs}.
$$

Thus $|C-I|\le(ak-I)\max_{r\ne s}|G_{rs}|$, with zero error if no pair exists. For an integer $b\ge0$ compare $C(A,B)$ with every $C(A,Y)$ for $Y\subseteq U$, $|Y|=k$, $|A\cap Y|\le b$. An empty family passes automatically. If $I\le b$, $B$ itself prevents a strict win at any height. If $I>b$ and $\mathcal{E}(U)<1/2$, each comparison has margin at least $1-2\mathcal{E}(U)>0$. Equivalently $C(A,B)>b+1/2$.

When feasible, the maximum differs from $\min(a,k,b)$ by at most $\mathcal{E}(U)$ since that overlap is attainable. In the notation of [4] this maximum is

$$
 \Psi_b=\min_{t\in\mathbb{R},\ z\ge0}\left\{kt+bz+
 \sum_{s\in U\setminus A}(g_s-t)_+
 +\sum_{s\in A}(g_s-t-z)_+\right\}.
$$

Indeed the expression dominates every feasible score by summing the pointwise inequalities. Retain up to $b$ highest scores inside $A$ and all outside, then take the top $k$ retained. Choose $t$ at the $k$th retained score and $t+z$ the larger of $t$ and the first omitted inside score (use $t$ if none). This attains equality, including ties. For $k=0$ use $z=0$ and $t$ above all scores.

## 10. Why a linear cutoff cannot suffice

Here no RH or zero distribution is used. Allow any probability on frequencies $|\gamma|\le T$ and put $\tau=T/x$, $f(z)=\mathbb E\cos(\gamma z/x)$. Suppose on $U_g$ either (i) $\mathcal{E}(U_g)=O(1)$, or (ii) every $A$ and every observed $B$ meeting $A$ strictly beat all equally sized disjoint competitors, even with no accuracy assumption. We prove

$$
 \liminf_{x\to\infty}T/(x\ell)\ \ge\ 2/g.\tag{11}
$$

It suffices to work along any subsequence with $\tau=O(\ell)$. We first extract small sums on matchings, where a matching is a list $(r_i,s_i)$ with all endpoints distinct.

### Absolute accuracy

Write $E=G-\mathrm{Id}$. For independent symmetric signs $\epsilon_i$, take row signs $\epsilon_i$ at $r_i$ and column signs $\epsilon_i\,\mathrm{sgn}(E_{r_is_i})$ at $s_i$, zero elsewhere. The expected bilinear form is $\sum_i |E_{r_is_i}|$. Each vector is a difference of two indicators, so this sum is at most $4\mathcal{E}(U_g)$. Use $F=f$ in §11.

### Strict separation alone

Choose $j\ne k$ minimizing $d=1-G_{jk}>0$ by the singleton tests. Delete these sites to form $V$ of size $N$. For mutually disjoint $A,B,C\subseteq V$ with $|B|=|C|$ write $v=\one_B-\one_C$. Predict from $A\cup\{j\}$ and compare $B\cup\{j\}$ to $C\cup\{k\}$, then interchange $B,C$. This gives

$$
 |(\one_A+e_j)^\top Gv|<d+\one_A^\top G(e_j-e_k).
$$

Average with the $j,k$ interchange, use the triangle inequality and repeat for $A=\varnothing$. Subtracting yields $|\one_A^\top Gv|\le2d$. For $A=\{i\}$ take the upper and lower halves of row $i$ on $V\setminus\{i\}$, omitting a middle term when necessary. For a row median $c_i$, $\sum_{s\in V\setminus\{i\}}|G_{is}-c_i|\le2d$. With $\alpha=N^{-1}\sum c_i$, symmetry gives $\sum|c_i-\alpha|\le4d$ by averaging $|c_i-c_s|$.

For a matching in $V$ of size $M\le N/4$ choose distinct partners $t_i$ uniformly without replacement outside its endpoints. For clarity the following bounds are conditional on any fixed partner assignment. Balanced column signs $\sum_i\epsilon_i(e_{s_i}-e_{t_i})$ and row signs $\epsilon_i\,\mathrm{sgn}(G_{r_is_i}-G_{r_it_i})$ give by row splitting and expectation
$\sum_i|G_{r_is_i}-G_{r_it_i}|\le4d$. Now average over the partners. The expected sum of partner deviations from row medians is at most $2dM/(N-2M)$. Hence $\sum_i|G_{r_is_i}-\alpha|\le9d$. Set $\delta=1-\alpha\ge d$ and $F=(f-\alpha)/\delta$. Every matching splits into boundedly many such lists, so $\sum_i|F(x\log(r_i/s_i))|\ll1$.

## 11. The sharp lower constant

Set $a=g/2$. For each fixed $h=g,2g,4g,\ldots$, edges $(n,n+h)$ in the retained universe split into two matchings by alternation along paths. The nodes $u_n=x\log(1+h/n)$ fill $[h/2,h]$ to within $O_h(1/x)$ including the endpoints. This follows from the derivative $-xh/(n(n+h))$, the fixed spacing $g$, the expansion $x\log(1+h/n)=xh/n+O_h(1/x)$ and the loss of at most four nodes at the two deleted sites. Section 10 gives $\sum_n|F(u_n)|\ll1$.

In the strict case put $V_2=\mathbb E(\gamma/x)^2$. Since $|f'(u)|\le uV_2$ for $u\ge0$, integration on cells of nearest nodes for $h=g$ gives

$$
 \frac{c_g V_2}{1+\tau^2}\le\int_a^{2a}(1-f(u))\,\mathrm{d} u
 \le a\delta+O_g((\delta+V_2)/x).
$$

For the left side integrate $1-\cos(vu)$, which gives $\gg_g\min(v^2,1)$ by Taylor at zero, positivity on compact sets away from zero, and the limiting integral $a$ at infinity. Thus $V_2/\delta\ll_g1+\tau^2$ by absorption. Taylor's integral remainder for $\cos$ gives the growth bound below. In case (i) use $|f'|\le\tau$ and the direct cosine bound. In either case $F$ is even, entire, $F(0)=1$, and for each fixed $R>a$,

$$
 |F(z)|\ll_g (1+\tau^2)(1+|z|^2)\mathrm{e}^{\tau|\Im z|},\qquad
 \int_a^R|F(u)|\,\mathrm{d} u\ll_{g,R}(1+\tau^2)/x .
$$

For the integral, use the matching sums on the finitely many dyadic intervals and the derivative bound on each nearest-node cell.

### A strip estimate

On $|\Re w|<\pi/2$ consider

$$
 J(w)=\frac{4F(a\sin w)}{(1+\cos w)^2}\exp(-a\tau\cos w).
$$

We have $|J|\ll_g1+\tau^2$ since $|\Im\sin w|\le\Re\cos w$ and $|\sin w|^2\le1+|\cos w|^2\le|1+\cos w|^2$. Also $J(0)=\mathrm{e}^{-a\tau}$. Map to the unit disk by $\tan(w/2)$. Jensen's inequality for $\log|J|$ at the center bounds $-a\tau$ above by the boundary mean, using Fatou on a constant minus the log. The boundary measure on each side $w=\pm\pi/2+\mathrm{i} y$ is $\mathrm{sech}(y)\,\mathrm{d} y/(2\pi)$ by differentiation.

On $\eta\le|y|\le R'$ of combined mass $\theta$, $|J|=4|F(a\cosh y)|/\cosh^2 y$. The integral bound and concavity of log bound the contribution by $-\theta\ell+O_{g,\eta,R'}(\log(2+\tau))$. The complement costs at most $O_g(\log(2+\tau))$. Divide by $\ell$ and let $\theta\uparrow1$ to obtain (11).

## 12. The cost of superpolynomial decay

The absolute-error estimate of §1 asks for $o(1)$ only. If the entries are to be $O_A(x^{-A})$ off the diagonal for *every* fixed $A$, the corresponding sharp growth condition on a finite observation cutoff is

$$
                         T/(x\log x)\longrightarrow\infty .
$$

Here the assertion concerns existence of suitable common nonnegative weights, with necessity unconditional and sufficiency under RH. For sufficiency use (8) with a slowly growing factor bounded above by $T/(x\ell)$ and assign zero to any unused ordinates.

For necessity suppose $\tau=O(\ell)$ along a subsequence. Use $F=f$ in §11. For fixed $h$ the nodes there have separation $\gg_h1/x$ as well as mesh $O_h(1/x)$. For any fixed integer $q\ge1$ interpolate $f(u)$ at $q$ nearby nodes, one-sided if necessary. Each Lagrange coefficient is $O_{q,h}(1)$ by the mesh and separation. The remainder is $O_{q,h}((\tau/x)^q)$ since $|f^{(q)}|\le\tau^q$ on the real axis. Thus $f=O_{A,R}(x^{-A})$ on $[a,R]$ for every $A$, by choosing $q>A+1$. The same strip argument now gives $a\tau\ge A\theta\ell-O_{A,g,\eta,R'}(1)$ for fixed $\theta>0$. This contradicts bounded $\tau/\ell$.

### Necessity for the prescribed center

For the original $H=D\ell$, $D\ge x$, $T=2H$, even the Gaussian width must satisfy $D/(x\sqrt\ell)\to\infty$ for this stronger target. Suppose $D\le Cx\sqrt\ell$ on a subsequence. Take three consecutive integer sites near $2x$. Two of the phases $H\log r$ are within $\pi/3$ modulo $\pi$, by the shortest circular gap. For that pair $|\cos(H\nu)|\ge1/2$ and $\nu\le2/x$. Now $y/H\le D\nu/(2\ell)=o(1)$ in (4). On each shifted central interval $|t\mp H|\le H/2$, Stirling gives $\Omega(t+\mathrm{i} y)=\log(H/(2\pi))+O(1)$. The relative Gaussian tails outside the intervals are $O(\mathrm{e}^{-\ell^2/8})$ after extracting the common shifted modulus. Replacing $\Omega$ by that constant and moving the remaining entire Gaussian integral back gives

$$
 G^T_{rs}=\mathrm{e}^{-D^2\nu^2/4}\{\cos(H\nu)+O(1/\log H)\}+O_A(x^{-A}).
$$

Indeed all residues, poles and discarded mass are smaller than every power, as are the prime terms since $\nu=O(1/x)$. The selected entry has magnitude $\gg x^{-C^2}$, a contradiction.

**Scope.** The lower bounds concern one positive common cosine average applied directly to arbitrary supports. They do not apply to matrix inversion, general estimators, or a test required to work only on the actual prime supports.

## 13. Twins and the remaining sign

For $U=U_6$ take $A=\{r\in U:r-2\text{ prime}\}$ and $B=\{s\in U:s\text{ prime}\}$. A lower prime $p$ is read at $\log(p+2)$. For large $x$, $I=|A\cap B|$ counts exactly the twin pairs entirely in $W$. If counting all starts, add $\sum_{p\in W,\ p+2>2x}\one_{\mathbb P}(p)\one_{\mathbb P}(p+2)$. Conversely every twin with $p\ge5$ is internal at $x=p-1$. Thus for each schedule in §1, under RH,

$$
 \boxed{\text{unbounded twins}\quad\Longleftrightarrow\quad
 C(A,B)>1/2\ \text{for arbitrarily large }x.}
$$

A disjoint observed $B$ is itself admissible under budget zero. In such a window the signed score can be positive below the error bound, but strict separation is impossible. Smaller errors change the numerical precision needed to distinguish zero from one. They do not lower-bound the arithmetic diagonal. Simplicity merely permits indexing the given weights by distinct positive ordinates.

### A concrete obstruction using one set of marks

Even retaining the shift relation and finitely many marginal congruence counts is insufficient. Let $Q_0$ be a common multiple of the moduli and $6$. Choose a large squarefree $R$ coprime to $Q_0$ with $\varphi(R)<R/10$ by divergence of prime reciprocals. Partition $W$ into consecutive blocks of lengths $Q_0R$ to less than $2Q_0R$, merging the last remainder. In each block, each class modulo $Q_0$ has at least $R$ sites and at most $2\varphi(R)$ actual primes for $x>R$, by complete cycles modulo $R$.

Leave the first and last two sites of each block empty. Process the classes in any order, placing exactly the original number of marks in each. Only classes at distance two modulo $Q_0$ can forbid placements, ruling out at most $4\varphi(R)$ sites. At least $R-4-4\varphi(R)\ge2\varphi(R)$ choices remain and within-class conflicts are impossible. No two marks differ by two, including across blocks. The single marked set preserves all specified marginal class totals and changes each class prefix by $O(R)$. For exact clipped endpoint counts one may instead freeze the first two and last two integers of $W$ at their true values and apply this construction to the interior. The frozen endpoints cannot contain a twin for large $x$ and are isolated by the blank sites. This preserves the counts of each support separately, since clipping removes only the first or last two sites from the corresponding residue class. These marks need not be prime. They show why a genuinely joint estimate is still required.

### Formal boundary

[CommonGaussianGram.lean](CommonGaussianGram.lean) treats actual positive zero copies, the finite mass, the signed identity, frequency gaps, entrywise error and budget tests. [CommonGaussianTwins.lean](CommonGaussianTwins.lean) proves the twin equivalence given `AlignedAccuracy`. Its analytic proof in §§2–6, the optimality arguments and this obstruction are paper mathematics. There is no independent positivity theorem here.

## 14. Sources and formalization plan

### Analytic inputs

**[1]** Emanuel Carneiro and Andrés Chirre, [*Bounding $S_n(t)$ on the Riemann hypothesis*](https://arxiv.org/pdf/1702.04099#page=9), Lemma 4, arXiv:1702.04099. This supplies the strip hypotheses and explicit formula. Equation (1) uses angular frequency.

**[2]** NIST Digital Library of Mathematical Functions, Chapter 5. The [digamma poles and residues](https://dlmf.nist.gov/5.2), [reflection formula 5.5.4](https://dlmf.nist.gov/5.5.E4), [partial fractions 5.7.6](https://dlmf.nist.gov/5.7.E6) and [Stirling expansion 5.11.2](https://dlmf.nist.gov/5.11.E2) are used in §§3, 4 and 7.

**[3]** Elchin Hasanalizade, Quanli Shen and Peng-Jie Wong, [*Counting zeros of the Riemann zeta function*](https://arxiv.org/abs/2107.06506), Corollary 1.2. Only $N(v)=\frac{v}{2\pi}\log\frac{v}{2\pi\mathrm{e}}+O(\log(v+3))$ for $v\ge2$ is needed, with multiplicities.

### Repository context

**[4]** [Common ordinate ensembles and the twin-prime margin](https://github.com/Cnoack3/RiemannResearch/blob/4da27018608f1f979e9136a952458f54a4703a72/RiemannResearch/Analysis/CommonEnsemble.md), commit `4da27018`. This supplies the aligned sites, the common competitor family and the price formulation. The sharp-cutoff signed operator estimate there is a separate paper argument.

**[5]** [Gaussian saturation and prime runs](https://github.com/Cnoack3/RiemannResearch/blob/fef7695bc1b71ebf621c236344f0f45861eef136/RiemannResearch/PRIME_RUNS_SATURATION_TWINS.md), commit `fef7695b`. Its Gaussian weights are in the prime variable. No deduction from that smoothing result is used here.

### Remaining Lean obligations

In the namespace `RiemannResearch.Analysis.OneOrdinate.Common.Gaussian`, the next target is

$$
 \mathtt{RiemannHypothesis}\longrightarrow\mathtt{AlignedAccuracy}.
$$

A formal proof can proceed by separate declarations for the occurrence form of (1), the lower mass estimate in (3), the contour identity (4), the four-term majorant (5), and the quadratic tail estimate (6). Their first common consumer is the absolute error estimate (7) on `sites x`. Formalizing the finite sums in §6 would then discharge the accuracy hypothesis for `prime_tests` and `unbounded_iff`. The shorter non-Gaussian cutoff requires its own provider and weight definition.

**Separate arithmetic target.** Even after the analytic provider is formalized, proving that `primeReading x` exceeds $1/2$ frequently remains the twin-prime problem under RH. No verification of a conditional implication resolves its hypothesis.
