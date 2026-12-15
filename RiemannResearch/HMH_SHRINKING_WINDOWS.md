# Horizontal multiplicity in shrinking windows

Write $L_T=\log(T/(2\pi))/(2\pi)$ and let $t$ be uniform on $[T,2T]$.
For $0<r\le 1$ set $h=r/L_T$ and $Y=N(t+h)-N(t)$. Count every occurrence,
including all multiplicities and both members of a reflected off-line pair.
An ordinate $\tau$ carries $m_\tau$ occurrences. This is the horizontal
multiplicity convention of [Goldston, Lee, Schettler and Suriajaya, Part I,
§7](https://arxiv.org/abs/2503.15449).

The horizontal multiplicity hypothesis (HMH) asks for
$\sum_{0<\tau\le T}m_\tau^2\sim N(T)$. It is open. The estimates and
equivalences below require no RH, simplicity, pair correlation or GUE hypothesis.

## A uniform bound for the full count

Define

$$
P_T(r)=\frac{\Pr(Y\ge 2)}r,\qquad
S_T(r)=\frac{\mathbb E[Y(Y-1)]}r .
$$

For each fixed $B>0$ there is a constant $C_B$ such that for all sufficiently
large $T$, simultaneously for integers $32\le k\le B\log\log T$ and all
$0<r\le1$, the following estimates hold with $M=31000k$.

$$
\mathbb E[(Y^2-M^2)_+] \le C_B r e^{-k/4},\qquad
2 P_T(r)\le S_T(r)\le M^2 P_T(r)+C_B e^{-k/4}.
$$

The coefficient 31000 comes from the Jensen disk bound. There is no
minimum allowed width. See [the square tail](Analysis/ShrinkingWindowSquareTail.lean)
and [the binary test](Analysis/HMHShrinkingBinary.lean).

The finite identity behind the upper bound retains the slack. For $M\ge1$,

$$
Y(Y-1)+\mathbf 1_{\{Y\ge2\}}\big(Y+(M^2-Y^2)_+\big)
=M^2\mathbf 1_{\{Y\ge2\}}+(Y^2-M^2)_+.
$$

For a fixed tolerance $0<d\le1$, take $k=\lceil32-4\log d\rceil$.
Once $T$ is sufficiently large in terms of $d$, every radius with
$P_T(r)\le d$ satisfies

$$
S_T(r)\le [31000(33-4\log d)]^2 d + C_1d .
$$

For a tolerance varying with height use the original bound with its displayed
range for $k$.

## Why the width survives

The [microscopic crowding estimate](Analysis/MicroscopicCrowding.lean)
gives a nonnegative function $c_k$ of mean $O_B(e^{-k/2})$ which is at
least one on the high-count event. With $x$ the count in a window of
width $H=1/L_T$, one has

$$
(x^2-M^2)_+\le e^{-k/4}x^4 + e^{k/4}c_k .
$$

The [fourth moment](Analysis/MicroscopicDyadicMoments.lean) bounds the
first integral. Two overlapping intervals with upper heights $3T/2$ and
$5T/2$ cover the starts $[T-H,2T]$ strictly inside the ranges of the
crowding estimates. This also covers the endpoint strips.

For $F(x)=(x^2-M^2)_+$ the sum of $F$ over disjoint subwindow counts
is bounded by $F$ of the total count. Put $m=\lfloor1/r\rfloor$ and pack
$m$ disjoint intervals of length $h$ into a window of length $H$.
As the wide start ranges over $[T-H,2T]$, each shifted subwindow start
covers all of $[T,2T]$. Thus the wide integral pays for $m$ copies of
the short integral. Since $1/m\le 2r$, the exponential bound retains
a factor of $r$ even for arbitrarily small radii.

## Direct control of tied ordinates

On $(T,2T]$ put

$$
A_T=\sum_\tau(m_\tau-1),\qquad E_T=\sum_\tau m_\tau(m_\tau-1).
$$

Here $A_T$ counts adjacent ties and $E_T$ counts all ordered pairs of
different labels at a common height. The [horizontal estimate](Analysis/HMHHorizontalTail.lean)
gives, in the same range of $k$,

$$
E_T\le M A_T+\sum_\tau(m_\tau^2-M^2)_+
\le M A_T+C_B T\log T\,e^{-k/4}.
$$

For this bound take $h=1/\log T$. Each height is seen on $h$ units of starting height. Overlaps are
allowed by superadditivity. This proves the estimate directly for ties
without a spacing assumption. In particular if $A_T/(T\log T)\le d$,
the choice of $k$ above gives $E_T/(T\log T)\ll d(1+\log(1/d))$
as soon as $T$ is sufficiently large and $33-4\log d\le B\log\log T$.
This permits height-dependent tolerances. The earlier cubic-moment
argument gives a square-root loss.

## Which limit would prove HMH?

For any eventually positive choice $r(T)\le1$, the two normalized
statistics vanish together. At a prescribed radius, their vanishing is
equivalent to HMH **and** the decay of the triangular average of
strictly positive distances at that same radius. For example,
$r(T)=1/\log T$ tests positive near-neighbors as well as exact ties.

For any positive envelope $b(T)$, HMH is equivalent to the existence of
$r(T)\to0$ with $0<r(T)<\min(1,b(T))$ and $P_T(r(T))\to0$. At a fixed
height the radius may be chosen below the first distinct positive
spacing. The proof of the converse uses the uniform estimates above.
A probability that merely tends to zero is insufficient. It must be
$o(r(T))$.

The remaining arithmetic task is to prove this probability bound for
one such family, or equivalently to prove $A_T=o(T\log T)$. In
particular the large-multiplicity estimate leaves ordinates occupied
exactly twice unresolved. HMH would give density one of simple
critical-line occurrences. It would allow exceptional zeros.
