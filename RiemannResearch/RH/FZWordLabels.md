# The signed contribution of distinct labels

Assume RH and retain all analytic multiplicities. The exact split and
the limit for the equal labels do not need RH. Write $L=\log T$,
$D=TL/(2\pi)$, $v_{ij}=L(\gamma_i-\gamma_j)$ and

$$
Q_T(r,c)=D^{-1}\sum_{i,j}\cos(cv_{ij})\operatorname{sinc}^2(rv_{ij}/2),
\qquad U(r)=1/r+r/3 .
$$

The main open question is whether the signed term below always has
nonpositive limsup for fixed $0<r<1$ and $c\ge1$.

## Exact decomposition before passing to the limit

Use the [mixed words and triangular grid](FZMixedWords.md). In particular,
$TL\le M=2^m<2TL$ at large height. Write $u_{ab}=cL+(a-b)rL/M$ for
$0\le a,b<M$, and put

$$
\lambda(u)=\log\frac{2\lfloor M^4 e^u\rfloor+1}{2M^4},\qquad
p_{ij}(u)=\sum_{k=1}^m (-1)^{k+1}\binom mk
\cos\!\left(\gamma_i\lambda(u+k/(2T))-\gamma_j\lambda(u)\right).
$$

The representation uses positive lags of the signed FMZ remainder.
The [label identity](../Analysis/FZWordLabels.lean) is

$$
W_T(r,c)=
\underbrace{\frac1{DM^2}\sum_{a,b}\sum_i p_{ii}(u_{ab})}_{E_T(r,c)}
+
\underbrace{\frac1{DM^2}\sum_{a,b}\sum_i\sum_{j\ne i}p_{ij}(u_{ab})}_{A_T(r,c)} .
$$

Each inner sum in $A_T$ erases a single label. In particular, if an
ordinate occurs $h$ times, $h(h-1)$ ordered pairs at that ordinate
remain. Replacing the condition by $\gamma_i\ne\gamma_j$ would remove
these terms. Lean uses the recursive finite difference for the binomial sum.

For $u\ge0$, the unrounded equal-label phase at lag $k$ is
$k\gamma_i/(2T)$. The difference identity bounds its defect by
$2^{-m}$. Rounding costs at most $2T/M^4$ per lag before applying
the signed coefficients. The resulting [uniform estimate](../Analysis/FZWordDiagonal.lean) is

$$
\left|E_T(r,c)-\frac{N(T)}D\right|
\le\frac{N(T)}D\left(\frac1M+(M-1)\frac{2T}{M^4}\right).
$$

The parentheses are eventually at most $3/M$. Thus $E_T\to1$.
For fixed $0<r\le1,\ c\ge r$, the signed transfer gives
$A_T=Q_T-1+o(1)$. In particular, $A_T\to c-1$ for $r\le c\le1-r$.
The [criterion](../Analysis/FZWordSign.lean) proves both eventual
bounds needed for a real limsup. Writing $A^*(r,c)=\limsup_T A_T(r,c)$,

$$
\text{MixedWordUpper}\quad\Longleftrightarrow\quad
A^*(r,c)\le0\quad\text{for all fixed }0<r<1,\ c\ge1 .
$$

By [the earlier equivalences](../Analysis/FZMixedCriterion.lean) this
would also give both high-frequency upper estimates.

## A larger range of strict savings

For $1\le c$ and $0<r\le 2-c$, put $d=2-c-r$. We obtain

$$
\boxed{\displaystyle A^*(r,c)\le U(r)-1-\frac{5d^3}{30-6d^2}.}
$$

The saving is positive throughout $c+r<2$. At $c=1$ it tends to
$5/24$ as the fixed radius decreases, after the large-height bound.
The previous explicit saving tended to $1/5$. At $r=1/5,c=1$ the
new saving is $32/327$ and the [signed bound](../Analysis/FZWordBound.lean)
is $2163/545$. The corresponding upper bound for $W_T$ and $Q_T$
is $2708/545+o(1)$, improving $821/165+o(1)$.

### Why unequal widths help

Define $B_x(v)=(1-\cos(xv))/v$ with value zero at $v=0$, and
$C_T(f,g)=2D^{-1}\sum_{i,j} f(v_{ij})g(v_{ij})$. The
[polarization identity](../Analysis/FZWordStrips.lean) is

$$
C_T(B_x,B_y)=H_T(x)+H_T(y)-\frac{H_T(x+y)+H_T(x-y)}2,\quad
H_T(z)=z^2 Q_T(z,0),\qquad 0\le y\le x.
$$

For $x+y\le1$ this tends to $y+y^3/3-xy^2$.
Take $a=(c-r)/2$, $b=(c+r)/2$, $F=B_b-B_a$ and $u=1-b=d/2$.
Then $u\le a$. We have the exact identity

$$
C_T(F,F)=r^2\big(Q_T(r,0)-Q_T(r,c)\big).
$$

The [cross terms](../Analysis/FZWordCovariance.lean) against every
interval $[x,x+s]\subset[0,u]$ tend to $-r(2x+s)s$. Partition $[0,u]$
into $n$ equal pieces of width $s=u/n$. Form

$$
G=\sum_{j=0}^{n-1}(2j+1)s(B_{(j+1)s}-B_{js}).
$$

Adding one interval at a time gives the [exact limiting moments](../Analysis/FZWordTrial.lean)

$$
\begin{aligned}
C_T(F,G)&\longrightarrow -rM_s,& M_s&=4u^3/3-us^2/3,\\
C_T(G,G)&\longrightarrow V_s,& V_s&=M_s-16u^5/15+4u^3s^2/9-2us^4/45 .
\end{aligned}
$$

For any real $t$, the full loss in the upper bound is the square

$$
Q_T(r,c)=Q_T(r,0)+\frac{2t}{r}C_T(F,G)+t^2 C_T(G,G)
-\frac1{r^2}C_T(F+rtG,F+rtG).
$$

It follows that $\limsup_T Q_T(r,c)\le U(r)-2tM_s+t^2 V_s$.
When $n$ increases, $M_s\to d^3/6$ and
$V_s\to(d^3/6)(1-d^2/5)$. Choosing $t=5/(5-d^2)$ gives the
[stated saving](../Analysis/FZWordSaving.lean). Each comparison uses
a fixed finite partition before the height limit.

## Why the known low band alone cannot give the sign

The following is a comparison of Fourier profiles. No realization as
zeta zeros or a point process is asserted. Use $z=v/(2\pi)$, and let
$h_r(x)=(r-|x|)_+$. For any $c\ge2$ and positive integer $N$ set

$$
P_N(z)=\frac1N\left|\sum_{j=0}^{N-1}e^{2\pi i jcz}\right|^2,\qquad
g_N(z)=P_N(z)(1-\operatorname{sinc}^2(\pi z)).
$$

The [model gap density](../Analysis/FZWordProfile.lean) is nonnegative.
Writing $\nu_N=N^{-1}\sum_{i,j<N}\delta_{(i-j)c}$, the cosine polynomial
of $\nu_N$ is exactly $P_N$. The integrable difference $P_N-g_N$
has cosine transform $h_1*\nu_N$. With the unit label included the
corresponding spectral profile is

$$
\nu_N + (1-h_1*\nu_N)\,dx .
$$

Its density is nonnegative since at most one tent per row contributes.
The [central band](../Analysis/FZWordBands.lean) agrees with the sine
profile on $[-1,1]$. In the first translated band each central term is
multiplied by $(N-1)/N$, except for the unit background.

For a normalized hat $h_r(x-b)/r^2$, remove the unit background to
compute the [signed value](../Analysis/FZWordBarrier.lean). It is
unchanged from the base model for every $|b|+r\le1$. At $b=c$ it equals

$$
\frac{N-1}{N}\left(\frac1r+\frac r3-1\right)
\ \longrightarrow\ U(r)-1
\qquad (0<r\le1).
$$

Thus for $c\ge2$ the general bound $U(r)-1$ is sharp within this
comparison class. A proof for actual zeros must exploit information
beyond these positivity and low-band constraints.

## Open estimate

The bound for $c+r\le2$ also stays positive. Indeed $U(r)-1\ge1/3$
while the saving is at most $5/24$. The unresolved task is a signed
estimate using the actual ordinates or arithmetic of the moving words.
No simplicity, PCC or GUE assumption was used.
