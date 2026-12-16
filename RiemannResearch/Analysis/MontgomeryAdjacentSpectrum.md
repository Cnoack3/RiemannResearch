# The adjacent signed window residual

For the actual zeta ordinates the fixed positive width problem is **open**.
The first two sections describe the Lean declarations. The last section
gives a separate paper reduction to an exactly supported frequency test.

Write $L=\log T/(2\pi)$, $D=TL$, $x_j=L\gamma_j$ and
$Z_T(\xi)=\sum_j e^{2\pi i x_j\xi}$. Use the positive-height occurrences
through $T$ with analytic multiplicity. Put

$$
d\mu_T=D^{-1}\sum_{i,j}\delta_{x_i-x_j},\qquad
d\nu_T=D^{-1}|Z_T(\xi)|^2\,d\xi .
$$

Both measures are even. All pairs at the same ordinate are retained.
The model measures are
$\mu_*=\delta_0+(1-\operatorname{sinc}^2(\pi x))\,dx$ and
$\nu_*=\delta_0+\min(|\xi|,1)\,d\xi$, where $\operatorname{sinc}(v)=\sin(v)/v$
with value one at zero. For $h_r(x)=(r-|x|)_+$ put
$E_T(r)=\mu_T(h_r)$, $S(r)=\mu_*(h_r)$ and $V_T=E_T-S$.
The requested statistic is $A_T(r)=2V_T(2r)-3V_T(r)$.

## Shrinking widths and the obstruction at fixed width

[Small widths](MontgomeryAdjacentSmall.lean) proves the exact identity
with the two nonnegative convexity slacks. If $d$ is the slope used in
$E_T$ at $r$, those slacks are $rd-E_T(r)$ and
$E_T(2r)-E_T(r)-rd$. Thus

$$
A_T(r)=r(d-1)+(rd-E_T(r))+2(E_T(2r)-E_T(r)-rd)-c(r),
\qquad 0\le c(r)=2S(2r)-3S(r)-r\le\frac{29\pi^2}{18}r^4 .
$$

The slope includes the full normalized collision count and twice the
positive gap mass. In particular the first-order contribution of
collisions is relevant even at very small fixed $r$. Conversely, since
$E_T(u)\le u E_T(1)$ and $S(u)\le u+u^2$ for $0\le u\le1$,

$$
|A_T(r)|\le (7E_T(1)+14)r \qquad (T>1,\ 0\le2r\le1).
$$

The existing energy envelope at width one now gives convergence to zero
whenever $r=r(T)$ is eventually nonnegative and tends to zero. This
conclusion gives no limit for $A_T(r)/r$.

## Recovering fixed widths from one signed test

[Width primitives](MontgomeryAdjacentPrimitive.lean) uses
$Pf(r)=\int_0^r f(s)\,ds$, $F=P^3 V_T$ and $\mathcal D f(r)=f(2r)$. Then

$$
J=(\mathcal D-12)F=4P^3 A_T,\qquad
H_T=(\mathcal D-8)J=F(4r)-20F(2r)+96F(r).
$$

An eventual upper estimate $H_T(q)\le\varepsilon$ for every fixed
positive rational $q$ and every $\varepsilon>0$ recovers the full
two-sided adjacent limit. To see why, first iterate towards the origin
to remove the factors 8 and 12 in that order. At a fixed scale the
endpoint bound $|F(r)|\ll r^4+r^5$ eventually holds with an absolute
constant. The two contraction factors are $8/16$ and $12/16$.
For the opposite sign, iterate $F(2r)-12F(r)\le\varepsilon$ outwards.
The elementary window lower bound and the logarithmic sine variance give
$-F(r)\le W(r)$ eventually, with $W(2r)\le10W(r)$. The endpoint
contracts by $10/12$. Each iteration is finite before taking the height
limit. Consequently $F(q)\to0$. Apply upper and lower secants three
times to the increasing actual primitives, then use continuity of the
model and monotonicity of the energy. Conversely, the
[adjacent reduction](MontgomeryAdjacentReverse.lean) gives $V_T(r)\to0$,
and dominated convergence on compact width intervals gives $H_T(r)\to0$.

[Signed spectrum](MontgomeryAdjacentSpectrum.lean) writes $w=2\pi\xi$.
For $w\ne0$ the transform of $P^3h_r$ in the gap variable is

$$
U(r,\xi)=\frac{r^3}{3w^2}-\frac{2r}{w^4}
 +\frac{2\sin(wr)}{w^5}.
$$

The combination $m_r=U(4r)-20U(2r)+96U(r)$ cancels the leading term.

$$
m_r(\xi)=\frac{2}{w^4}\left(-60r+
 \frac{\sin(4rw)-20\sin(2rw)+96\sin(rw)}{w}\right),
\qquad m_r(0)=8r^5 .
$$

For $|w|r\ge2$ the sine numerator is bounded by $117$, so
$-240r/w^4\le m_r\le0$. Define

$$
B_T(r,b)=\int_{|\xi|<b}m_r(\xi)\,d\nu_T(\xi)
 -\big[P^3 S(4r)-20P^3 S(2r)+96P^3 S(r)\big].
$$

The **whole** model is subtracted. For $b\ge1$, $\pi b r\ge1$,

$$
H_T(r)=B_T(r,b)+\int_{|\xi|\ge b}m_r\,d\nu_T,\qquad
0\le B_T(r,b)-H_T(r)\le\frac{5rE_T(1)}{b^3}.
$$

Indeed on the tail $U(1/b,\xi)\ge 1/(4b^3w^2)$, so
$-m_r\le30rb\,U(1/b,\xi)$. The integral of $U(1/b,\cdot)$ against
$\nu_T$ equals $P^3E_T(1/b)\le E_T(1)/(6b^4)$.
It follows that the remaining condition is **equivalent** to the target.
For each rational $r>0$ and $\varepsilon>0$, some fixed admissible $b$
must give $B_T(r,b)\le\varepsilon$ for all sufficiently large $T$.
The open part is the arithmetic estimate inside the band. The choice
of band may depend on the width and accuracy.

## Two triangular frequency windows (paper argument)

There is a second route with **exact** support $[-2b,2b]$ for each
test. It uses all positive rational bandwidths. Define

$$
Y_T(b)=\nu_T(h_b),\qquad
M(b)=\nu_*(h_b)=
\begin{cases}
 b+b^3/3,&0\le b\le1,\\
 b^2+1/3,&b\ge1 .
\end{cases}
$$

The formula follows by integrating
$b+2\int_0^b(b-u)\min(u,1)\,du$. Put $X_T=Y_T-M$. The following one-sided
assertion is equivalent to the fixed-width goal.

$$
\forall b\in\mathbb Q_{>0},\quad
\limsup_{T\to\infty} \big(6Y_T(b)-Y_T(2b)\big)
\le 6M(b)-M(2b).
\tag{1}
$$

Here the frequency weight is $4b-5|\xi|$ up to $b$, then $|\xi|-2b$
up to $2b$, then zero. Fourier inversion, including the value at zero,
gives a nonnegative physical expression for precisely the same statistic.

$$
6Y_T(b)-Y_T(2b)=
\frac1D\sum_{i,j} b^2\operatorname{sinc}^2(\pi b t_{ij})
   \big[2+4\sin^2(\pi b t_{ij})\big],\qquad t_{ij}=x_i-x_j .
\tag{2}
$$

In particular every ordered pair at the same ordinate contributes
$2b^2/D$. The right side of (1) is $4b-2b^3/3$ for $b\le1/2$,
$6b+2b^3-4b^2-1/3$ for $1/2\le b\le1$, and **$2b^2+5/3$ for $b\ge1$**.
Using only the last range would leave the small-band endpoint unresolved.

### Proof of the equivalence

1. **Uniform local mass.** Write $k_r(x)=r^2\operatorname{sinc}^2(\pi r x)$.
   The Fourier pair $h_r,k_r$ gives $E_T(r)=\nu_T(k_r)$ and
   $Y_T(b)=\mu_T(k_b)$ by finite summation. For every $a$,
   $\nu_T(k_1(\cdot-a))\le E_T(1)$, since the inverse transform
   multiplies the physical tent by a phase of modulus one. On
   $[-1/2,1/2]$, $k_1\ge4/\pi^2$. Thus $\nu_T$ has uniformly bounded
   mass on every unit interval for large $T$, independent of its location.
   The same is true of $\mu_T$. In fact $\mu_T(h_1(\cdot-a))\le E_T(1)$
   by the corresponding phase bound against $\nu_T$, and $h_1\ge1/2$
   on this interval. Both models also have the unit interval bound.
   In particular $Y_T(b)\ll b(1+b)$ uniformly.

2. **The atom at zero.** For each $\delta>0$,
   $\liminf_T\nu_T([-\delta,\delta])\ge1$. Indeed for fixed $R>0$,
   integrating the moving count of length $R$ and using Cauchy–Schwarz
   on an interval of length $D+R$ gives
   $E_T(R)/R^2\ge (N(T)/D)^2D/(D+R)$. The right side tends to one.
   On the other hand
   $E_T(R)/R^2=\nu_T(\operatorname{sinc}^2(\pi R\cdot))$.
   The contribution outside $[-\delta,\delta]$ is $O_\delta(R^{-2})$
   by step 1 and the inverse-square bound. First let $T$ tend to infinity,
   then $R$. It follows that $\liminf_T Y_T(b)\ge b$ by restricting the
   tent to this interval and letting $\delta$ tend to zero.

3. **The two endpoints.** Write $U(b)=\limsup_T X_T(b)$ and
   $L(b)=\liminf_T X_T(b)$. They are finite by step 1. From (1),
   $U(b)\le U(2b)/6$ and $L(2b)\ge6L(b)$ at rational bandwidths.
   Hence $U(b)\le6^{-n}U(2^n b)\le O_b((4/6)^n)$.
   At the other end, step 2 gives $L(s)\ge-s^3/3$ for $0<s\le1$.
   Therefore $L(b)\ge6^nL(2^{-n}b)\ge-(b^3/3)(6/8)^n$
   for all large $n$. This proves $Y_T(b)\to M(b)$. Any fixed
   coefficient strictly between 4 and 8 would work with its corresponding
   model. The exponent 3 in the atom correction is essential to this
   squeeze.

4. **Returning to physical widths.** Even continuous compactly supported
   functions can be uniformly approximated on a common compact set by
   finite real combinations of $h_b$ with rational $b>0$. Interpolate on
   a rational grid, end at zero and use the successive slope jumps as
   coefficients. Step 1 therefore gives convergence against these
   continuous tests. The tails of $k_r$ cost $O(1/K)$ beyond $K\ge1$
   by the same unit bounds and $k_r(x)\le1/(\pi x)^2$. A continuous cutoff
   now yields $E_T(r)\to\nu_*(k_r)=S(r)$ for every fixed $r>0$.
   The model identity follows from the Fourier pair $h_1,k_1$ and
   $\min(|x|,1)=1-h_1(x)$. This implies the required adjacent limit.

5. **Converse.** The adjacent limit yields $E_T(r)\to S(r)$ at each
   positive rational width by the prior adjacent reduction. Repeat step 4
   with $\mu_T,\mu_*$ to obtain $Y_T(b)\to\mu_*(k_b)=M(b)$.
   Indeed $\mu_*(k_b)=b^2+b-\int h_b h_1=\nu_*(h_b)$ by the same Fourier
   identity. This implies (1).

The unresolved arithmetic task in this version is the sharp upper
bound (1) for (2) with the actual ordinates. The elementary estimates
above supply both endpoints, but do not give that comparison.
