# A full phase revolution in a shrinking height window

Let $L=\log T$, $u=u(T)\to\infty$ with $u=o(L)$, $h=2\pi/u$ and $m=L/u$.
Choose the starting height $t$ uniformly in $[T,2T]$. The interval
$I_t=(t,t+h]$ makes one revolution under $\gamma\mapsto u(\gamma-t)$ modulo $2\pi$.
Every sum counts actual zeta zeros $\rho=\beta+i\gamma$ with analytic multiplicity.
Set $x_\rho=(\gamma-t)/h$ and $d_\rho=\beta-\tfrac12$. All limits below are as $T\to\infty$.

## Sharp windows and reflection at a fixed height

For $0\le x\le1$ and fixed real $k$, define
\[
 F(x)=\frac1m\sum_{0<x_\rho\le x}1,\qquad
 F_k(x)=\frac1m\sum_{0<x_\rho\le x}e^{ku d_\rho}.
\]
Then $\|\sup_x|F(x)-x|\|_{L^2(dt/T)}\to0$. Reflection gives $F_k=F_{-k}$ exactly and
\[
 \mathbb E_t\sup_x|F_k(x)-F(x)|\ll_k m^{-2}.
\]
Thus the weighted CDF converges uniformly in probability to $x$. Dividing by
its observed mass $F_k(1)$ gives the same probability limit. Empty windows
have probability tending to zero. The circle image has limiting Haar law.

For fixed $0<x\le1$, the Maples–Rodgers theorem applied to the indicator of $(0,x]$
gives $\mathbb E_t[mF(x)]=mx+o(1)$ and $\operatorname{Var}_t(mF(x))\sim\pi^{-2}\log m$.
Indeed, the truncated Fourier energy is
$2\pi^{-2}\int_0^m \sin^2(\pi x\xi)\,d\xi/\xi$.
Consequently $F(x)\to x$ in $L^2$. Monotonicity on any fixed mesh of width $1/q$
gives $\sup_x|F(x)-x|\le q^{-1}+\max_{0\le j\le q}|F(j/q)-j/q|$.
Take the $L^2$ limit along $T$ and then let $q\to\infty$.
The interval expectation and variance are consequences of
[Maples–Rodgers, Theorem 1.2 and the Fujii example](https://arxiv.org/pdf/1404.3080#page=2).

The map $\rho\mapsto1-\bar\rho$ pairs $d_\rho$ with $-d_\rho$ at the same $\gamma$.
The exact excess is
\[
 F_k(x)-F(x)=\frac1m\sum_{0<x_\rho\le x}\bigl(\cosh(ku d_\rho)-1\bigr).
\]
It is increasing in $x$. For $s=|k|u$, the one-sided count $N_+(v,3T)$ of
positive-height zeros through $3T$ with $d_\rho>v$ gives the layer-cake identity
\[
 \sum_{0<\gamma\le3T}(\cosh(s d_\rho)-1)
   =2s\int_0^{1/2}\sinh(sv)\,N_+(v,3T)\,dv .
\]
Selberg's published estimate gives $N_+(v,3T)\ll TL e^{-aLv}$ with $a=1/4$.
For $s=o(L)$, extending the integral to infinity yields a bound
$\ll TLs^2/((aL)^2-s^2)\ll_k Tu^2/L$.
Each zero occurs in windows for a set of starting heights of length at most $h$.
Averaging and dividing by $m$ therefore bounds the excess by
$O_k(hu^2/(mL))=O_k(m^{-2})$. The density input and same-height symmetry
appear in [Ford–Zaharescu, §3, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7).

## Fourier rates for sharp and tapered counts

For a fixed nonzero integer $k$ and a real weight $\psi$, put
\[
 A_k(\psi)=\frac1m\sum_\rho \psi(x_\rho)e^{ku(\rho-1/2-it)},\qquad
 B_k(\psi)=\frac1m\sum_\rho \psi(x_\rho)e^{2\pi ikx_\rho}.
\]
Reflection gives $A_{-k}(\psi)=\overline{A_k(\psi)}$ and the exact difference
\[
 A_k(\psi)-B_k(\psi)=\frac1m\sum_\rho
   \psi(x_\rho)e^{2\pi ikx_\rho}\bigl(\cosh(ku d_\rho)-1\bigr).
\]
For bounded compactly supported $\psi$, each zero contributes at most
$h\|\psi\|_1$ to the integral of $|\psi(x_\rho)|$ over starting heights.
For large $T$ all contributing zeros have $0<\gamma\le3T$. The preceding
density calculation gives $\mathbb E_t|A_k(\psi)-B_k(\psi)|\ll_k\|\psi\|_1/m^2$.

* **Sharp count.** For $\psi=\mathbf1_{(0,1]}$,
  $\mathbb E_t|A_k(\psi)|\ll_k\sqrt{\log m}/m$.
  Apply Maples–Rodgers Theorem 1.2 to
  $\psi(x)\cos(2\pi kx)$ and $\psi(x)\cos(2\pi kx+\pi/4)$.
  Each has zero integral. Its nonzero, equal endpoint values give truncated
  Fourier energy of order $\log m$ by integration by parts. More explicitly,
  its Fourier transform is its endpoint value times the transform of the
  interval indicator plus $O_k(|\xi|^{-2})$ at infinity.
  The two real sums span the complex harmonic, giving
  $\|B_k(\psi)\|_2\ll_k\sqrt{\log m}/m$. Add the reflected excess.

* **Smooth count.** For fixed real $\psi\in C_c^2(\mathbb R)$ with
  $\int\psi(x)e^{2\pi ikx}\,dx=0$,
  $\mathbb E_t|A_k(\psi)|\ll_{\psi,k}1/m$.
  For either real component $\eta$ of $\psi(x)e^{2\pi ikx}$, its Fourier
  energy $\int|\xi|\,|\widehat\eta(\xi)|^2\,d\xi$ is finite by two integrations by parts.
  Lemma 3.1 with moment order two bounds the centered smoothed statistic in $L^2$.
  Lemmas 3.3–3.5 bound each of the three approximation errors in the same norm.
  These lemmas apply to compactly supported tests of bounded variation.
  Choose the averaging weight to be a normalized squared sinc centered at $3/2$
  and dilated so its first zeros lie outside $[1,2]$. Its Fourier transform is compactly
  supported, it has quadratic decay, and its positive minimum on $[1,2]$
  transfers the bound to uniform $dt/T$. The triangle inequality yields
  $\|\sum_\rho\eta(x_\rho)-m\int\eta\|_2=O_\eta(1)$.
  Both component integrals vanish. Divide by $m$ and add the reflected excess.
  The inputs are [Maples–Rodgers, §3, equations (10)–(13)](https://arxiv.org/pdf/1404.3080#page=6).

For a smooth nonnegative unit-mass taper on the exact original window, take
$\psi_k(x)=\tfrac83\sin^4(2\pi kx)\mathbf1_{[0,1]}(x)$. The extension is $C_c^3$,
and its Fourier series on $[0,1]$ uses only $0,\pm2k,\pm4k$, so its $k$th harmonic vanishes.
For example $u=\sqrt L$ gives a window of length $2\pi/\sqrt L$, about $\sqrt L$
occurrences, and an $O_k(1/\sqrt L)$ mean absolute normalized tapered harmonic.

These analytic bounds average over starting heights and count with multiplicity.
Uniform control at every start, the distribution after identifying equal heights,
and the signed middle-coefficient covariance of the Ingham–Selberg detector require
additional estimates.
