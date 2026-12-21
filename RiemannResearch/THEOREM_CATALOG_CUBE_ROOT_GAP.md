# Strict positive gaps at the cube root of the local density

Theorem catalog supplement, 21 December 2026.

The requested coefficient 1 remains open. For the coefficient $c$ in
$2J_T(r)>r^2-cr$, the RH-only Lean theorem gives $c=1.3206893842$. A
separate argument using Xu's RH preprint gives $c=1.29160349$ on paper.
[The local formula and weighted transfer](THEOREM_CATALOG_XU_WINDOW.md)
give a second route, with a paper bound $c=1.28932512$ using an
external distinct-zero theorem. Both improved numerical conclusions
retain explicit analytic hypotheses in Lean.

Let $\ell=\log T/(2\pi)$, $D=T\ell$, $N=N(T)$ and $d=N/D$.
Keep all positive ordinates through $T$ with their multiplicities. Put
$u_{ij}=\ell(\gamma_i-\gamma_j)$ and define

$$
J_T(r)=\frac1N\sum_{u_{ij}>0}(r-u_{ij})_+,\qquad
C=\sum_{\tau}H_\tau^2,\qquad H_\tau=\#\{i:\gamma_i=\tau\}.
$$

Here $\tau$ ranges over distinct heights. Under RH, $H_\tau$ is the
multiplicity at $1/2+i\tau$. No simplicity or spacing law is imposed.

## Checked statements for actual zeta zeros

[MontgomeryCubeRootGap](Analysis/MontgomeryCubeRootGap.lean) proves
`collision_per_copy_of_RH` and `cubeRoot_primitive_of_RH`.
For all sufficiently large $T$, RH gives, with $r=\ell^{1/3}$,

$$
C/N<1.3206893842,\qquad 2J_T(r)> r^2-1.3206893842\,r.
$$

[MontgomerySublogPrimitive](Analysis/MontgomerySublogPrimitive.lean)
uses the integral of the strict gap count divided by $d$, which is exactly
$J_T$. Each ordered pair with $0<u_{ij}\le r$ contributes the interval
length $r-u_{ij}$. The original count in the integrand uses $D$ as the denominator.
For $h=r/\ell$ below the first ordinate, write $V$ for the variance with
respect to uniform starting height on $[0,T]$ of the count of the retained
zeros in $(t,t+h]$. Its exact mean is $rd$. The normalized uncentered
arc energy in equation (15) of *The modular map and zeta-zero discrepancy*
(15 December 2026) equals $C/N+2J_T(r)/r$. In physical units, every
interval of admissible origins $[\gamma_i-h,\gamma_i)$ lies in $[0,T]$.
Thus multiplying that energy by $Nh/T=rd$ gives the time-averaged
second moment $(rd)^2+V$. Solving gives `strictGapPrimitive_identity`.

$$
2J_T(r)=r^2+r\{r(d-1)-C/N\}+V/d.
$$

The second term of the Riemann–von Mangoldt formula gives
$\log T\,(d-1)\to-1-\log(2\pi)$. Thus $r(d-1)=o(1)$
for **every** eventually positive $r=o(\ell)$. By $V\ge0$, a strict
eventual upper bound $C/D<b$ gives $2J_T(r)>r^2-cr$ for every $c>b$.
The transfer is `sublog_primitive_lower`. It uses no asymptotic for the
variance. The numerical estimate can also be used at these other radii.

## Signed Fourier calculation

The approach is related to [Chirre, Gonçalves and de Laat, Theorem 1](https://arxiv.org/abs/1810.08843),
which gives the RH bound $1.3208+o(1)$ for $C/N$.
[The general certificate](Analysis/FZGridCollision.lean) uses an integer
list $a=(a_j)_{0\le j<m}$ with $S=\sum a_j\ne0$ and step $1/n$.
Its pair kernel at $v=(\gamma_i-\gamma_j)\log T$ is

$$
K(v)=n^{-2}\operatorname{sinc}^2(v/(2n))
        \left|\sum_j a_j e^{ijv/n}\right|^2,
\qquad \operatorname{sinc}(x)=\sin(x)/x.
$$

It is nonnegative, with $K(0)=S^2/n^2$. The finite decomposition
`gridEnergy_collision_split` keeps the full distinct-height part.
Let $L_k=\sum_{j+k<m}a_ja_{j+k}$. The limiting cosine moments in
[the dyadic certificate](Analysis/FZDyadicCertificate.lean) at lags
$0\le k<n$ are $w_k/(3n^3)$ with $w_0=3n^2+1$ and $w_k=3k$
for $k>0$. They use the repository's RH proof up to frequency one.
At higher lags the moment is between zero and the zeroth moment.
Thus the entire numerator below is the negative of the existing signed
score with comparison parameter zero.

$$
\limsup_{T\to\infty}\frac{C}{D}\le
\frac{w_0 L_0 + 6\sum_{1\le k<n}kL_k
  +2w_0\sum_{n\le k<m}(L_k)_+}{3n S^2}.
$$

`grid_collision_bound` and `collision_of_grid_score` implement this
with a strict rational margin. The optimizer used a sampled nonnegative
cosine polynomial and spectral factorization to propose the integers.
No sampled inequalities are trusted. The positive parts in the last sum
charge all sign errors from rounding. [The integer test](Analysis/FZGridCollisionBound.lean)
checks the full vector with `decide +kernel`. It has $n=120$, $m=795$,
$S=1000000000125000077$ and gives the fraction

$$
\frac{475448178380438233463558246507833748707}{360000000090000055445625006930002134440}<1.3206893842.
$$

## A stronger estimate from mixed moments

**Paper argument under RH using an external preprint.** The analytic inputs
here are from [Yuanda Xu, arXiv:2611.34546v1](https://arxiv.org/abs/2611.34546v1),
Lemmas 2.3, 3.1 and 4.3, Proposition 4.2, Corollary 4.4, §4.5 and the
data for Theorem 4.5. We use the polynomial $g_8$ in (3.2). We change the
coefficient of the prime sum to control the entire second multiplicity
moment. A bound for the proportion of simple zeros alone would leave
uncontrolled the contribution of rare large multiplicities.

Let $L=\log(T/(2\pi))$ in this section only. On $T<\gamma\le 2T$
use the expectation over zero **copies** with weights $W(\gamma/T)$,
normalized by the sum of the weights. Take $W=w^2$ for a nonzero real
smooth $w$ compactly supported in $(1,2)$. Fix $0<\theta<1/2<\psi<1$.
Take $T\to\infty$ first, followed by $(\theta,\psi)\to(1/2,1)$.

Write $P_j$ for Legendre polynomials. Let
$g(z)=1-(12/125)P_2(2z)+(17/1000)P_4(2z)$ on $[-1/2,1/2]$,
zero elsewhere, $k=g*g$ and $k_\psi(u)=k(u/\psi)/\psi$.
For $\rho=1/2+i\gamma$ put

$$
Q(\rho)=1-\tfrac12 k_\psi(0)
 +L^{-1}\sum_n\Lambda(n) k_\psi(\log n/L)n^{-\rho}.
$$

Since $|\widehat g|^2\ge0$ and $\int g=1$, the local explicit formula
of Lemma 3.1 gives $\Re Q\le 1-m/2+O(1/L)$ uniformly at a zero of
multiplicity $m$. Use the twelve detectors $F_j$, $0\le j\le11$,
with $b_j(u)=\int_{1/2}^u P_j(4z-1)\,dz$ on $[0,1/2]$ and zero for
$u>1/2$. Their fixed polynomials are $B_j(x)=b_j((1-x)/2)$ on $[0,1]$.

$$
F_j(\rho)=\frac{\zeta'(\rho)}{L}\sum_{h\le e^{\theta L}}\mu(h)
  B_j(1-\log h/(\theta L))h^{-\rho}.
$$

All $F_j$ vanish at every multiple zero. Use the real inner product
$\Re\mathbb E_W(U\overline V)$ in the iterated limit. Let $X$ be the
residual for projecting $1$ on the real span of the $F_j$ and $Q$, and
$Y$ that for projecting $1$ on the $F_j$ alone. Evaluate the resulting
linear combinations at the interior exponents with coefficients held at
their endpoint values.

Here is a way to reproduce the rational numbers, using Xu's moment formulas.
Let $A$ and $V$ be the detector mean and covariance, $B$ the covariance
column against $Q$, and $\mu_J=-\int_0^1 u k(u)\,du$. At the endpoint,

$$
\begin{aligned}
 A_j&=b_j(0)/2+\int_0^{1/2} b_j(u)\,du,\\
 V_{ij}&=\frac{\mathbf1_{i=j}}{24(2j+1)}+\frac{\mathbf1_{i=j=0}}{48},\\
 B_j^{\rm cov}&=\int_0^1 k(u)\left(
 \frac{b_j(0)-b_j(u)}2+\int_0^u b_j(v)\,dv
 -b_j(0)\frac{u+u^2}2\right)\,du,\\
 D_J&=\int_0^1 u k(u)^2\,du-\mu_J^2-B^\top V^{-1}B,\\
 G&=1-k(0)/2+\mu_J-A^\top V^{-1}B=\frac{352643608931}{21086208000000}.
\end{aligned}
$$

Here $B=(B_j^{\rm cov})_j$. Integrating polynomials on the two half
intervals gives
$D_J=682239982046043039111710259517/102989671415414784000000000000000>0$, $K_0=A^\top V^{-1}A=19/8$. Put $K=K_0+G^2/D_J$.
Solving the normal equations gives the projection energy $p$ and
coefficient $\tau$ of $Q$ in $1-X$,

$$
p=\frac{K}{1+K}=
 \frac{42877250366431111605585433888831}{60615489899628230622489900636273},
\quad
\tau=\frac{G}{D_J(1+K)}=
 \frac{4975789992282542264832000000000}{6735054433292025624721100070697}.
$$

Thus $\|X\|^2=1-p$, $\|Y\|^2=8/27$, and $\langle X,Y\rangle=1-p$
because $Y-X$ lies in the larger span. Set $\lambda=5607/5000$ and
$Z=\lambda X+(1-\lambda)Y$. The exact limiting energy is

$$
b=\|Z\|^2=1-p+(\lambda-1)^2(p-19/27)<0.2926894.
$$

At a multiple zero put $s=m-2$. We have $Y=1$ and
$\Re X\ge 1+\tau s/2-e$ for a common $e=O(1/L)$, $e\ge0$.
Now $\lambda\tau/2>0.41422>\sqrt{2}-1$. Since $s^2\ge s$ for
every nonnegative integer $s$,

$$
|Z|^2\ \ge\ (1-\lambda e)^2(1+0.41422s)^2\
 \ge\ (1-\lambda e)^2(m-1)
$$

once $\lambda e\le1$. This last bound holds at simple zeros as well.
The common factor is important for unbounded $m$. Taking weighted means
first and then limits in the prescribed order yields
$\limsup\mathbb E_W(m-1)\le b$. The left side is independent of
$\theta,\psi$.

To remove the weight, fix $0<\eta<1/2$. Cover $[1,2]$ by finitely
many intervals $(a,2a)\subset (1-\eta,2+\eta)$. Choose smooth bumps
supported inside the intervals whose squares have positive sum on a
neighborhood of $[1,2]$. Divide each bump by the square root of that
sum on the neighborhood, and multiply by a common smooth cutoff taking
values in $[0,1]$, equal to one on $[1,2]$ and supported in the neighborhood.
Their squares sum to one on $[1,2]$ and to at most one elsewhere.
Apply the estimate with block base $aT$ to each rescaled square.
By nonnegativity, the total excess over $(T,2T]$ is at most

$$
 (b+o(1))\{N((2+\eta)T)-N((1-\eta)T)\}.
$$

Divide by $N(2T)-N(T)$, use the count asymptotic, and send $\eta$ to
zero. Summing the resulting eventual bound with any fixed positive
slack over dyadic blocks down to a fixed cutoff gives

$$
\limsup_{T\to\infty}C/N\le 1+b <1.2926894.
$$

The exact variance identity therefore gives
$2J_T(r)>r^2-1.2926894\,r$ eventually for $r=\ell^{1/3}$, and for
every eventually positive $r=o(\ell)$.

### Further gain using Xu's Theorem 1

Use the same $X,Y$, now with $\lambda=429/250$, and let
$\sigma=(1+\lambda\tau/2)^2-1=1.66956\ldots>1$. For $m\ge2$,
the stronger bound $(1+\lambda\tau s/2)^2\ge 1+\sigma s$ follows
from $s^2\ge s$. Thus, for all $m\ge1$,

$$
 |Z|^2\ge (1-\lambda e)^2
 \left(\sigma(m-1)-(\sigma-1)\mathbf1_{m\ge2}\right).
$$

The expression in parentheses is nonnegative. The same smoothing and
summation apply to it. With $N_s(T)$ the number of simple zeros,
summing the indicator over copies gives exactly $N-N_s(T)$ under RH.
Theorem 1 of Xu gives $\limsup(1-N_s(T)/N)\le0.28725934$ under RH.
We use that theorem only **after** returning to the sharp cutoff.
Consequently

$$
\limsup_{T\to\infty} (C/N-1)
 \le \frac{1-p+(\lambda-1)^2(p-19/27)+(\sigma-1)\,0.28725934}
          {\sigma}<0.29160349.
$$

This gives the stronger eventual bound $2J_T(r)>r^2-1.29160349\,r$.
The extra input is a lower bound on the simple proportion under RH.
No simplicity hypothesis is used.

**Lean scope.** [MultiplicityResidual](Analysis/MultiplicityResidual.lean)
checks `mix_energy`, `endpoint_bound`, `charge_at`, `tilted_endpoint_bound`,
`charge`, `weighted_charge` and
`sharp_charge`. The application `primitive_residual_bound` keeps the
variance and the full count correction. These are finite identities and
conditional inequalities. The stronger asymptotic is a **conditional
research reduction** in the Lean catalog. Open formal obligations are
Xu's detector and mixed moments, their endpoint limits, assembling
the weighted covers with the required moment bounds, and Xu's simple-zero
proportion theorem. The local explicit formula, uniform error estimate
and transfer from the three weighted bounds to the eventual primitive
are now checked in [the companion](THEOREM_CATALOG_XU_WINDOW.md).

## Why the unit coefficient remains open

For the requested radius, [Goldston, Lee, Schettler and Suriajaya,
(6.2)](https://arxiv.org/abs/2503.15449) applies since $r\le\sqrt\ell$.
Converting their normalization $D$ to $N$ gives

$$
2J_T(r)=r^2-r\,C/N+O(\log(2+r)+r^2/\ell).
$$

The error is $o(r)$ here. Since $C\ge N$, the requested lower bound is
equivalent to

$$
 C-N=\sum_\tau H_\tau(H_\tau-1)=o(N).
$$

This is the horizontal multiplicity hypothesis. It implies density-one
simplicity under RH and allows exceptional multiple zeros. This remains
**Open**. The improved pointwise error for $N(T)$ controls the intensity
correction and leaves this sum of jump products to be estimated.

For clarity, take $F(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}+\frac78$.
Under RH one has $N(t)=F(t)+O(\log t/\log\log t)$ by the
[Riemann–von Mangoldt formula and Littlewood's bound](https://arxiv.org/abs/1309.1526).
A full jump convention at a zero has the same order of error by taking a
one-sided limit. The following counterexample to a deduction from this
estimate and (15) alone places all hypothetical zeros on the critical line.
Use the counting function $N_*(t)=2\lfloor F(t)/2\rfloor$ above a fixed
large cutoff, choosing the finitely many earlier points in pairs. It has
error $O(1)$ and all jumps have size two. Thus $C_*/N_*=2$.

In fact $V_*=O(1)$ at the requested radius. Put $h=r/\ell$. Away from
the fixed initial segment and the last interval of length $h$, the count
in $(t,t+h]$ differs from $r$ by $O(1+h(1+\log(T/t)))$, by integrating
$F'(v)=\log(v/(2\pi))/(2\pi)$. The mean square of this bound is $O(1)$
since $\int_0^1\log^2(1/x)\,dx=2$. The two end intervals cost
$O((1+h)(1+r)^2/T)$ in the mean square. Variance is at most the
mean squared deviation from $r$. The exact identity
gives $2J_{*,T}(r)=r^2-2r+O(1)$, as $r^2/\ell=o(1)$. This only tests
the proposed inputs. It does not construct zeros of the zeta function.

### A limitation of the Fourier inequalities used above

The following comparison measure satisfies the limiting positivity and
subunit Fourier constraints used by the grid argument. It is only a
measure, with no assertion of realization by a zero sequence. Use
$\widehat f(\xi)=\int f(u)e^{-2\pi i u\xi}\,du$, let
$S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$, and take $\eta=1/48$.

$$
q(u)=2S(2u)(1-\cos(4\pi u)),\qquad
\nu=(1+\eta)\delta_0+(1-S^2-\eta q)\,du.
$$

Indeed $q(u)\le16\sin^2(\pi u)$, while
$1-S(u)^2\ge \sin^2(\pi u)/3$. For the latter inequality put $x=\pi |u|$.
On $[0,\pi]$, $x(2+\cos x)-3\sin x$ and its first two derivatives
vanish at zero, and its third derivative is $x\sin x\ge0$. Thus
$0\le S(u)\le(2+\cos x)/3$. Subtracting $\sin^2 x/3$ from
$1-(2+\cos x)^2/9$ leaves $2(1-\cos x)^2/9$. For $x>\pi$ use
$|S(u)|\le1/\pi$. Hence $\nu$ is nonnegative. As tempered measures,

$$
\widehat\nu=\delta_0+
 \big(\min(|\xi|,1)+\eta(1-\widehat q(\xi))\big)\,d\xi,
\quad
\widehat q=\mathbf1_{[-1,1]}
 -\tfrac12(\mathbf1_{[-3,-1]}+\mathbf1_{[1,3]})
\quad\text{a.e.}
$$

Thus the Fourier measure is nonnegative and unchanged on $(-1,1)$.
Each cosine moment of the squared sinc is nonnegative by the shifted
Fourier triangles, and bounded above by the zero-lag moment by positivity
of $\nu$. The moments for $k<n$ are exactly the prescribed ones. Every
grid bound based solely on these constraints therefore has coefficient
at least the atom $49/48$.

In fact the triangle $H_r(u)=(r-|u|)_+$ has transform
$(\sin(\pi r\xi)/(\pi \xi))^2$. Its integral against $\nu$ is
$r^2+O(\log(2+r))$, by integrating the continuous part of
$\widehat\nu$ separately on $|\xi|\le1/r$, $1/r<|\xi|\le1$ and the
complement for $r\ge1$. Removing the atom gives

$$
 2\int_{u>0}(r-u)_+\,d\nu(u)
 =r^2-\tfrac{49}{48}r+O(\log(2+r)).
$$

The comparison highlights the missing constraint on exact ties even
when the full triangular average has a small error. This last calculation
and the use of (6.2) are paper arguments.
