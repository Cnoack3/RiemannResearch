# Dyadic sine pairs on expanding windows

## Unconditional analytic result

Use all occurrences of nontrivial zeta zeros in $(T,2T]$, with ordinates
$\gamma_1,\dots,\gamma_D$ repeated by analytic order. Put $L=D/T$.
Fix an even, compactly supported $C^2$ function $f$ supported in $[-B,B]$
with $B>0$. For $1\le R$ and $BR\le L$, the following estimate holds
uniformly as $T$ grows.

$$
 \frac1D\sum_{i\ne j} f\left(\frac{L(\gamma_i-\gamma_j)}R\right)
 =\int_{\mathbb R} f(u/R)\,[1-\operatorname{sinc}^2(\pi u)]\,du
 +O_{f,B}\left(\frac{\sqrt{\log(2+R)}}R\right).
$$

Here $\operatorname{sinc}(x)=\sin x/x$ with value one at zero.
The error is absolute. In particular it tends to zero for any $R\to\infty$
in the stated range, even after subtracting the leading term of order $R$.
Only the self-label is removed. Coincidences of different labels contribute
to the sum. The argument also covers a finite linear combination of tents.

This is an analytic consequence of the published Fujii bound and
Riemann–von Mangoldt. The expanding-window proof has not been checked in Lean.
The separate fixed-width equivalence in [DyadicGUE2Dilation](Analysis/DyadicGUE2Dilation.lean)
does not assume Fujii.

## Proof

Write $C_h(t)=\sum_{i=1}^D {\bf1}_{(t,t+h]}(\gamma_i)$ and put $r=Lh$.
For $0\le h\le 1$ define
$$
 A_T(r)=\frac1D\sum_{i\ne j}(r-L|\gamma_i-\gamma_j|)_+,\qquad
 J_h=\int_{\mathbb R\setminus(T,2T]}C_h(t)\,dt .
$$
Every pair of intervals has overlap $(h-|\gamma_i-\gamma_j|)_+$.
As $\int C_h=Dh=Tr$ and $D=TL$, we get the **exact** identity
$$
 A_T(r)+r-r^2 =
 \frac1T\int_{\mathbb R}(C_h(t)-r{\bf1}_{(T,2T]}(t))^2\,dt
 -\frac{2rJ_h}{T}.
$$
The $r$ on the left accounts for the $D$ self-labels. In particular
this identity does not subtract the square of a height multiplicity.

By Riemann–von Mangoldt, $L=(\log T)/(2\pi)+O(1)$ and a unit interval
at either endpoint contains $O(\log T)$ occurrences. Thus $J_h\ll h\log T$.
Replacing the integral on the right by
$\int_T^{2T}(N(t+h)-N(t)-r)^2dt$ costs $O(h\log^2 T)$ before division by $T$.
This uses just the two strips $[T-h,T]$ and $[2T-h,2T]$.

For $T\le t\le 2T$, the centered increment is
$$
 N(t+h)-N(t)-r=S(t+h)-S(t)+O(h+1/T).
$$
Use Fujii's unconditional second moment in the form of
[Goldston, Lee, Schettler and Suriajaya, Proposition 2, (5.6)](https://arxiv.org/pdf/2503.15449#page=4).
Subtract the prefix integrals at $2T$ and $T$ with the *same* $h$.
Each reference width $h\log(cT)/(2\pi)$, $c=1,2$, differs from $r$ by $O(h)$.
Consequently
$$
 \frac1T\int_T^{2T}(S(t+h)-S(t))^2dt
 =\frac{\log(2+r)}{\pi^2}+O(\sqrt{\log(2+r)}).
$$
Cauchy–Schwarz bounds the cross term with the smooth drift by
$O((h+1/T)\sqrt{\log(2+r)})$. The squared drift, endpoint errors and
$2rJ_h/T$ fit inside the same final error for $0\le r\le L$. Hence
$$
 A_T(r)=r^2-r+\frac{\log(2+r)}{\pi^2}
            +O(\sqrt{\log(2+r)}).
$$

For $s(u)=\operatorname{sinc}(\pi u)$ and
$A_*(r)=2\int_0^r(r-u)(1-s(u)^2)\,du$, the exact sine identity is
$$
 A_*(r)+r-r^2=2r\int_r^\infty s(u)^2du + 2\int_0^r u s(u)^2du.
$$
Here $\int_0^\infty s^2=1/2$ by Plancherel. The first term is bounded.
For $r\ge1$, the part of the second integral from one to $r$, including
the factor two, is $\pi^{-2}\int_1^r(1-\cos(2\pi u))\,du/u$.
Integration by parts bounds the cosine contribution uniformly. For
$r\le1$ all terms are bounded directly. Thus
$$
 A_T(r)-A_*(r)=O(\sqrt{\log(2+r)})\qquad(0\le r\le L).
$$

Finally $f(B)=f'(B)=0$, so for $x\ge0$,
$f(x/R)=R^{-1}\int_0^B (Rv-x)_+ f''(v)\,dv$.
The difference in the claimed estimate is exactly
$$
 \frac1R\int_0^B f''(v)\big(A_T(Rv)-A_*(Rv)\big)\,dv.
$$
The bound follows on integrating the absolute value. For piecewise linear
profiles use the corresponding finite sum over slope changes.

## Matching the project's unfolding

With $L_0=\log T/(2\pi)$, substitute $R'=RL/L_0$ into the result.
In the sine integral the change costs $O_f(R/L_0)$ by the mean value
theorem and compact support, since $L/L_0=1+O(1/L_0)$ and $0\le 1-s^2\le1$.
The error therefore tends to zero for $R\to\infty$ and $R=o(\log T)$
in the original unfolding as well. In particular,
$$
 \frac1D\sum_{i\ne j} f\left(\frac{L_0(\gamma_i-\gamma_j)}R\right)
 = R\int_{\mathbb R}f(x)\,dx-f(0)+o(1)
$$
by dominated convergence applied to the integrable sine-square term.
The same conclusion for $L$ holds throughout $BR\le L$.

## An expanding box with a narrower transition

There is also a bound for tests whose shape varies. On the absolute gap
coordinate use $g_{a,w}(x)=((a+w-x)_+-(a-x)_+)/w$ for $x\ge0$, $a\ge0$,
$w>0$, $a+w\le L$. The profile is one through $a$ and falls linearly
to zero by $a+w$. Its actual-minus-sine error at the block intensity $L$
is exactly
$$
 \frac{(A_T-A_*)(a+w)-(A_T-A_*)(a)}{w}
 \ll \frac{\sqrt{\log(2+a+w)}}{w}.
$$
For example $a\to\infty$ and $w=\log(2+a)$ give a vanishing absolute error
with a transition occupying a vanishing fraction of the radius.
Differences of two such profiles handle smoothed annuli.

## A consequence for a sharp box

Let $B_T(a)=D^{-1}\#\{i\ne j:L|\gamma_i-\gamma_j|\le a\}$ and
$B_*(a)=2\int_0^a (1-s(u)^2)\,du$. For $0<w\le a$ with $a+w\le L$,
convexity brackets the right derivative $B_T(a)$ by the backward and
forward secants of $A_T$. The right derivative counts endpoint atoms.
Since $B_*$ is 2-Lipschitz, its secant averages differ from $B_*(a)$ by at
most $w$. The triangle bound gives
$$
 |B_T(a)-B_*(a)|\ll w+\frac{\sqrt{\log(2+a+w)}}{w}.
$$
For $a\to\infty$ with $2a\le L$, choose $w=(\log(2+a))^{1/4}$.
The resulting $O((\log(2+a))^{1/4})$ error is small relative to the box
mass, but does not resolve the constant term in a sharp box.

## The fixed-width Lean result

In the Lean triangle use $L_c=\log(T/(2\pi))/(2\pi)$ in place of $L$
in the pair differences and continue to divide by $D$ for large $T$ with $D>0$. Write $A^c_T$
for that triangle, $E_T=A^c_T-A_*$ and $V_*(r)=A_*(r)+r-r^2$.
The verified equivalence in [DyadicGUE2Dilation](Analysis/DyadicGUE2Dilation.lean)
is
$$
 \mathrm{DyadicGUE2}\quad\Longleftrightarrow\quad
 \forall r\in\mathbb Q_{>0},\quad
 \limsup_{T\to\infty}\big[E_T(2r)-\tfrac32 E_T(r)\big]\le 0.
$$
The right side is open. The test at absolute distance $d$ has weight
$(r-|d-r|)_++(r-d)_+/2$, so it counts every other copy at the anchor's
height with weight $r/2$. The self-pair is excluded throughout.

The two directions of control from this one-sided estimate work as follows.

* Since $A_T^c(2r)\ge2A_T^c(r)$ and $A_*(r)\ll r^4$, the comparison
  first bounds the limsup of $E_T(r)$ by $O(r^4)$. Iterating toward
  $r/2^n$ gives an upper bound decreasing as $(3/32)^n$ for fixed $r$.
* For any nonnegative integer $k$, a count $m$ satisfies
  $(m-k)(m-k-1)\ge0$. Integrate over the full strip of starting heights,
  of length $T+r/L_c$. This gives
  $A_T^c(r)\ge 2kr-k(k+1)(L_cT+r)/D$. With $k=\lfloor r\rfloor$,
  its limiting lower bound is $r^2-r+\{r\}(1-\{r\})$.
  Also $V_*(2r)\le V_*(r)+1$. Iteration toward $2^nr$ thus gives
  $\limsup_T(-E_T(r))\le(2/3)^n(V_*(r)+n)$, tending to zero.
  All limits in height are for a fixed finite number of dilations.
* The fixed-width triangle limits recover closed boxes by secants,
  including the origin. Step function approximation recovers every
  compact continuous test. Conversely, compact test convergence implies
  box convergence, and integration gives the triangle limits. The Lean
  transfer accounts for $L_c/L_0\to1$.

There is an equivalent test with no zero-pair list. In the project's
exact gamma-discrepancy convention put
$M_T(h)=T^{-1}\int_T^{2T}(S(t+h)-S(t))^2\,dt$.
The unresolved inequality is
$$
 M_T(2r/L_c)-\tfrac32 M_T(r/L_c)
 \le V_*(2r)-\tfrac32 V_*(r)+o_r(1).
$$
Here the upper error is meant separately for every fixed positive rational
$r$. This is the conclusion that the expanding-window estimates do not give.

## Why the conclusion does not give the fixed test law

For fixed $r$, the second-moment estimate permits a bounded error of
either sign. The signed difference between errors at $2r$ and $r$ must
be bounded above by a quantity tending to zero to apply the Lean criterion.
Taking $R$ to infinity in the smoothed estimate does not justify that step.

A stationary example shows why sharper large-width errors alone are
insufficient. Start with the unit sine-kernel point process (for its
definition see [Arias de Reyna and Rodgers, §5](https://arxiv.org/abs/2311.13441)).
Independently move each point by $+1/2$ or $-1/2$ with equal probability.
Stationarity and intensity one are preserved. Almost surely there are
no collisions, since the original pair measure assigns zero mass to
gaps $0,\pm1$. Averaging the four possible shifts of a distinct pair gives
$$
 \widetilde\rho(u)=\tfrac12\rho(u)+\tfrac14\rho(u-1)+\tfrac14\rho(u+1),
 \qquad \rho(u)=1-s(u)^2.
$$
Put $K_r(u)=(r-|u|)_+$. The triangle difference is exactly
$$
 \widetilde E(r)=\tfrac14\int_{\mathbb R}
 [2K_r(u)-K_r(u+1)-K_r(u-1)]s(u)^2\,du .
$$
Thus $|\widetilde E(r)|\le 1/2$ at **every** width by the Lipschitz bound.
The difference of the number variances equals this same signed error.
For smooth expanding tests the analogous second difference of $f(u/R)$
even gives an error at most $\|f''\|_\infty/(4R^2)$ in the expected pair
functional. Yet $\widetilde\rho(0)=1/2$, so $\widetilde E(r)=r^2/2+o(r^2)$
and $\widetilde E(2r)-3\widetilde E(r)/2=5r^2/4+o(r^2)>0$ for all sufficiently
small positive $r$. This example concerns a point process and makes no
assertion about the zeta ordinates. It rules out a deduction from just
the expanding test estimates, simplicity and stationarity.
