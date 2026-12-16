# A fixed-width obstruction and an explicit spectral test

This note accompanies the localized stop-loss comparison. The Fourier
arguments below are paper proofs. The files
[MontgomeryLatticeSineComparison](MontgomeryLatticeSineComparison.lean)
and [MontgomeryLocalErrorRange](MontgomeryLocalErrorRange.lean) supply
the related lattice and width conventions. The arithmetic input in the
last section is open.

## Normalizations

Use the Fourier transform with phase $-2\pi i t\xi$.
Put $g(t)=1-\mathrm{sinc}^2(\pi t)$, $\mathrm{sinc}(x)=\sin(x)/x$ with
the continuous value at zero, $\nu(dt)=g(t)dt$, and $f_x(t)=(x-|t|)_+$.
For $T>1$ put $L=\log(T)/(2\pi)$, $D_T=TL$, and take
$\mu_T=D_T^{-1}\sum_{i\ne j}\delta_{L(\gamma_i-\gamma_j)}$ with occurrences
through $T$ counted with analytic multiplicity. Remove only the self
diagonal. Horizontal ties remain. The signed tent
$H_r=8 f_r-2 f_{2r}-f_{4r}$ has $H_r(0)=0$. Consequently

$$
16(M(r)-B_T(r))=\langle H_r,\mu_T-\nu\rangle.
$$

The self contribution cancels even when $N(T)/D_T\ne1$. The prescribed
prime prediction $A_T(r)$ tends to $M(r)$ for fixed $r$.

## Why any one prescribed bandwidth is insufficient

Let $H\ge5$ be an odd integer. Compare the positive pair measure
$\mu_H=H^{-1}\sum_{k\in\mathbb Z}g(k/H)\delta_{k/H}$ with $\nu$.
This is a model comparison, without an identification with the zeros.
Poisson summation gives the transform
$\sum_m[\delta_{mH}-(1-|\xi-mH|)_+]$ as a tempered distribution.
It agrees exactly with $\widehat\nu$ on $|\xi|<H-1$.

With a unit self diagonal the window error is
$V_H(x)=\langle f_x,\mu_H-\nu\rangle$. Put
$K_x(y)=(\sin(\pi xy)/(\pi y))^2$, with $K_x(0)=x^2$.
Applying Poisson summation to $f_xg$ gives

$$
V_H(x)=\sum_{m\ne0}\left[K_x(mH)-
\int_{-1}^1(1-|s|)K_x(mH+s)\,ds\right].
$$

Indeed the continuous periodization of $f_xg$ has absolutely summable
Fourier coefficients by the displayed $O_x((mH)^{-2})$ expression.
At $x=1,2$ all central samples vanish, and the integrals are positive.
At $x=1/2$ the central sum equals $1/(4H^2)$ by summing the odd reciprocal
squares. In the integral the numerator is even in $s$ since $mH$ is an
integer. The average of the two reciprocal squared denominators, after
removing $(mH)^{-2}$, is
$(1+u^2)/(1-u^2)^2\le325/288$ for $u=s/(mH)$.
The tent integral of the sine squared numerator equals
$(1-(-1)^m4/\pi^2)/2$. Using
$\sum_{m\ne0}m^{-2}=\pi^2/3$ and
$\sum_{m\ne0}(-1)^m m^{-2}=-\pi^2/6$ yields

$$
H^2V_H(1/2)\ \ge\ \tfrac14-\tfrac{325}{288}
  (\tfrac16+\tfrac{1}{3\pi^2})\
 >\ \tfrac{313}{15552}\ >\ \tfrac1{50}.
$$

Here the first strict inequality uses $\pi^2>9$. Thus $N_H(1/2)=0$
and $U_H(1/2)=0$. At the fixed rational width $r=1/2$ the model excess
is strictly greater than $4/(25H^2)$, by the exact identity
$8V_H(r)-2V_H(2r)-V_H(4r)$. This is inside the original local range.
Indeed $B_H\ge0$ by positivity of the middle count, $B_H<M$, and
$0<V_H(r)<2M$. The construction only rules out a deduction from exact
band agreement for general positive pair measures. It does not refute a
zeta-specific estimate or a limiting argument through unbounded bands.

## One signed spectral statistic

For $K>0$ use the two functions
$$
w(t)=\tfrac34\mathrm{sinc}^4(\pi t/2),\qquad
l(t)=\mathrm{sinc}^2(\pi t)+\tfrac12\sum_{\pm}\mathrm{sinc}^2(\pi(t\pm1/2)).
$$
Let $W_K(t)=Kw(Kt)$, $L_K(t)=Kl(Kt)$. Both have Fourier support
in $[-K,K]$. The first has mass 1, the second mass 2. By the triangle
transform of the squared sinc and Parseval, $\int w=1$ and
$\int t^2 w(t)dt=3/\pi^2$ (equivalently integrate the squared derivative
of the triangle transform of $\mathrm{sinc}^2(\pi t/2)$).
The even convolution defect
$D_K(z)=(|\cdot|*W_K)(z)-|z|=\int(|y|-|z|)_+W_K(y)dy$
satisfies $0\le D_K\le 2L_K/K^2$.
It suffices by scaling to check $K=1$. For $|z|\le1/2$, Cauchy–Schwarz
gives $D_1(z)\le\sqrt3/\pi$ while $l(z)\ge4/\pi^2$.
For $|z|\ge1/2$, integrate $w(y)\le12/(\pi^4y^4)$ to get
$D_1(z)\le4/(\pi^4 z^2)$. Using $|z\pm1/2|\le2|z|$ and the
complementary sine and cosine squares gives $l(z)\ge1/(4\pi^2 z^2)$,
including the shifted origins by continuity.

Writing $\Sigma_a F(t)=F(t+a)+F(t-a)$, the exact corner identity is
$$
H_r-H_r*W_K=5D_K-4\Sigma_r D_K+\Sigma_{2r}D_K+\tfrac12\Sigma_{4r}D_K .
$$
Hence
$$
H^+_{r,K}=H_r*W_K+\tfrac2{K^2}
 (5L_K+\Sigma_{2r}L_K+\tfrac12\Sigma_{4r}L_K)
$$
majorizes $H_r$ and has total excess $32/K^2$. Since $0\le g\le1$,

$$
16(M-B_T)\le\langle H^+_{r,K},\mu_T-\nu\rangle+32/K^2.
$$

For the finite readout let $P=2D_T$ and $D_T>4r$. Periodize the majorant
at period $P$. On actual differences in $[-D_T,D_T]$, all noncentral
translates of $H_r$ vanish. Those of the majorant are nonnegative.
Its continuous periodization is the finite Fourier series with coefficients
$P^{-1}\widehat H^+_{r,K}(j/P)$, since the majorant decays quadratically.
Writing $m=\widehat H^+_{r,K}$, this gives a sufficient upper comparison
with the finite statistic
$$
\mathcal S_{T,r,K}=\frac1{P D_T}\sum_{|j|\le KP}
 m(j/P)\left(\left|\sum_\gamma e^{\pi i j\gamma/T}\right|^2-N(T)\right)
 +\int_{-1}^1m(\xi)(1-|\xi|)\,d\xi-m(0).
$$
Specifically $16(M-B_T)\le\mathcal S_{T,r,K}+32/K^2$.
For fixed rational $r>0$ and tolerance $\epsilon>0$, fix
$K$ with $32/K^2\le\epsilon/3$ before taking the height limit. It remains
to bound $\mathcal S_{T,r,K}$ by $3U/2+272N(r)+\epsilon/3$
eventually inside the remaining range. The last third absorbs
$16(A_T-M)$. The number of sampled modes grows with $T$.
No upper estimate for this signed zeta statistic is presumed.

At $r=1/2$, for $K\ge2$ choose the smallest odd integer $H>K+1$.
Then $H\le K+3$. For any continuous integrable bandwidth-$K$ majorant
with sufficient decay for the same sampling identity, the model excess
against $\nu$ is at least $4/[25(K+3)^2]$ by testing against $\mu_H$.
Thus the order $K^{-2}$ is sharp in this majorant class.
