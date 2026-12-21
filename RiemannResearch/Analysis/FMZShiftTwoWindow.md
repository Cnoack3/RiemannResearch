# A triple-logarithmic gap window

This section uses the normalization and RH of [the shift-two note](FMZShiftTwoLabels.md).
It is a paper argument. The window below acts on a **different** signed sum. There is no
assertion that a sharp truncation of the original statistic at this gap has small error.

## The short statistic

Choose a smooth even real $m$ supported in $(-\pi,\pi)$, equal to 1 near 0, such that
$q=m^2$ satisfies $q(s)+q(\pi-s)=1$ on $[0,\pi]$. For example, take
$m(s)=\cos(\pi\alpha(s)/2)$ on that interval, with $\alpha$ the cumulative distribution
of a smooth nonnegative bump of mass one supported inside $(0,\pi)$ and symmetric about
$\pi/2$. Extend evenly and by zero. Write $F,G$ for the inverse angular transforms of
$m,q$, respectively, so $G(v)=(2\pi)^{-1}\int q(s)e^{isv}\,ds$. Reflection gives

$$
 G(2j)=\tfrac12\mathbf1_{j=0}\quad(j\in\mathbb Z),\qquad
 J_q=-\frac1\pi\int_0^\pi q(s)\log s\cos(2s)\,ds .
$$

Thus the same-prime term at shift two vanishes. We will use this zero for a whole
interval of dilations, before taking any limit.

Use the Fourier convention $\widehat f(\xi)=\int f(u)e^{-iu\xi}\,du$.
Fix even nonnegative Schwartz $\phi$ of integral one with transform supported in
$[-1,1]$, obtained by squaring and normalizing a real Schwartz function with half
that bandwidth. For $L=\log((2X+3)^2)$ and large $X$ put

$$
 N=\lceil 4\log L\rceil,\qquad R=\sqrt{\log N},\qquad
 K_X(u)=R\phi(Ru)\prod_{j=1}^N\operatorname{sinc}(u/j),\qquad
 W_X=R+\sum_{j=1}^N\frac1j .
$$

The transform $\widehat K_X$ vanishes beyond $W_X\sim\log\log\log X$. In fact
each sinc factor is the characteristic function of a uniform variable on
$[-1/j,1/j]$, so the transform is an average of translates of $\widehat\phi(\cdot/R)$.
Define the real statistic on the original labels by

$$
 Q_X=\frac2X\int_X^{2X}\sum_{i\ne j}
 \frac{m(\gamma_i/v)m(\gamma_j/(v+2))}{\sqrt{v(v+2)}}\,
 \widehat K_X(\gamma_i-\gamma_j)
 \cos(\gamma_i\log v-\gamma_j\log(v+2))\,dv .
$$

Only ordinates below $\pi(2X+2)$ can occur. Different labels at equal heights
are retained. The sharp block admits the comparison

$$
 \boxed{O_X=1+C_*-2J_q+2Q_X+O(1/R).}
$$

Consequently the strict target is equivalent to $\limsup Q_X>J_q-1$.
The scale is an absolute height difference, still many mean spacings. The argument
needs upper bounds on prime pairs but no positive lower estimate.

## 1. Uniform control under dilation

For real $v$ and $a=e^u$ write

$$
 B(v,u)=\frac2{\sqrt v}\sum_i m(\gamma_i/v)\cos(\gamma_i(\log v+u)),
 \qquad H_X(u)=\frac1X\int_X^{2X} B(v,u) B(v+2,u)\,dv .
$$

First $H_X(u)\ll L^2$ in absolute value for **every** real $u$. Indeed, majorize
the interval in each squared norm by a smooth weight on $[X/2,3X]$. In the
complex exponential sum the dilation contributes only unit scalars. Integrating
in $\log(v/X)$ gives pair bounds $O_A(X^{-1}(1+|\gamma_i-\gamma_j|)^{-A})$
for the normalized squared norm, since all derivatives of the scaled amplitudes
are uniformly bounded after extracting $X^{-1/2}$. There are $O(XL^2)$ pairs
in each unit difference bin. Apply Cauchy–Schwarz.

Next, uniformly on $|u|\le N$ (thus $a,a^{-1}\ll L^4$), we have

$$
 B(v,u)=\sqrt a-\frac1{\sqrt a}\sum_{k\ge2}\Lambda(k)F(k/a-v)+O(X^{-1/2})
 \quad (X\le v\le 2X+2).
$$

To check the scaling use the compact explicit formula in the first note
at $av$ with weight $vF(vz)\chi(vz/X^{1/10})$ in the log displacement $z$.
Removing the cutoff on the spectral side costs less than any power of $X^{-1}$
by Schwartz decay and two integrations by parts. The pole after normalization
is $\sqrt a+O(L^2/X)$ and the archimedean correction is smaller. For
$|k/a-v|\ll X^{1/10}$, replacing $v\log(k/(av))$ by $k/a-v$ costs
$O(X^{-4/5})$ per sample before the logarithmic and dilation factors. Replacing
$\sqrt{v/k}$ by $a^{-1/2}$ costs $O(L^2X^{-9/10})$. There are $O(1+aX^{1/10})$
samples. The transition and outer tails are negligible.

Put $I_a=(aX,2aX]$. Multiplying out and integrating gives

$$
 H_X(u)=-a+\frac1{aX}\sum_{k\in I_a}\sum_{h\in\mathbb Z}
 \Lambda(k)\Lambda(k+h)G(h/a-2)+O(X^{-1/4}),
$$

where $\Lambda$ vanishes below 2. Indeed each linear term contributes
$-a+O(X^{-1/4})$ by the RH prime number theorem and $\int F=1$.
In the quadratic term set $z=k/a-v$. The full integral is
$\int F(z)F(z+h/a-2)\,dz=G(h/a-2)$ by evenness and Fourier inversion.
To justify the endpoints, first truncate both $F$ arguments at $X^{1/10}$
with negligible cost. The rows affected lie within $O(X^{1/10})$ of either
endpoint in the $v$ coordinate. The absolute sums over either translated
lattice are $O((1+a)L)$ there by Schwartz decay, so the normalized cost is
$O(X^{-9/10}L^{O(1)})$. The omitted tail in the completed convolution is
estimated in the same way.

## 2. The signed coefficient and the sieve

The $h=0$ term is exactly zero because $G(-2)=0$ for every dilation.
For $0<|h|\le X^{1/5}$ the upper sieve gives

$$
 \sum_{k\in I_a}\Lambda(k)\Lambda(k+h)\ll aX\,\mathfrak g(|h|),
 \qquad \mathfrak g(h)=\prod_{p\mid h,\ p>2}\frac{p-1}{p-2}.
$$

We use the same upper sieve as in [the phase calculation](FMZShiftTwoPhases.md),
including $\sum_{h\le t}\mathfrak g(h)\ll t$. Larger shifts contribute negligibly
by rapid decay. Summing on dyadic shells against $(1+|h|/a)^{-3}$ gives
$|H_X(u)|\ll 1+a$ on $|u|\le N$.

For $|u|\le1$, the mean value theorem gives
$|G(h/a-2)-G(h-2)|\ll |u|(1+|h|)^{-3}$, summably against the sieve.
At integer arguments the odd shifts require a power of two in one position,
with negligible total cost. Every even shift except $h=2$ vanishes, and
the surviving coefficient is $1/2$. For
$T_X=X^{-1}\sum_{X<k\le2X}\Lambda(k)\Lambda(k+2)$ we obtain

$$
 H_X(u)=-1+\tfrac12 T_X+O(|u|+X^{-1/4}) .
$$

Here moving the endpoints of $I_a$ costs $O(|u|+X^{-1/4})$ after normalization.
Indeed the symmetric difference is covered by two intervals of length
$Y\asymp X|u|+X^{3/4}$ inside a fixed enlargement of the dyadic range.
For clarity, Selberg's upper sieve on each translated interval for $k(k+2)$
gives $O(Y/\log^2 Y)$ prime pairs. In residue classes modulo squarefree $d$
the counting error per class is at most one regardless of the starting point.
Taking sifting primes up to $Y^{1/10}$, the quadratic sieve weights have
remainder $\ll\sum_{d\le Y^{1/5}}6^{\omega(d)}\ll Y^{1/5}(1+\log Y)^5$,
and the main term is $\ll Y\prod_{p\le Y^{1/10}}(1-\nu(p)/p)$ with
$\nu(2)=1$, $\nu(p)=2$ for odd primes. Here $\omega$ counts distinct prime
divisors. This also follows directly from the dimension-two upper sieve.
The $\log^2 X$ weights are absorbed since $\log Y\asymp\log X$.
Proper prime powers cost $O(\sqrt X L^3)$ before normalization.

## 3. Compact frequency support at almost no loss

Write $D(u)=\prod_{j\le N}\operatorname{sinc}(u/j)$. For $|u|\le1$,
$D(u)=1+O(u^2)$ uniformly since $\sum j^{-2}<\infty$. On $1\le |u|\le N$
use the first $b=\lfloor|u|\rfloor$ factors and Stirling's bound to get

$$
 |D(u)|\le b! / |u|^b\ll (1+|u|)^{1/2}e^{-|u|}.
$$

For $|u|\ge N$ the first $N$ factors similarly give
$|D(u)|\ll\sqrt N e^{-N}$. The first estimate on the tails offsets the entire
possible $e^u$ growth in the sieve bound. The last estimate offsets the global
$L^2$ bound. Thus $\int K_X(u)\,du=1+O(R^{-2})$ and

$$
 \int_{\mathbb R}K_X(u)H_X(u)\,du=-1+\tfrac12 T_X+O(R^{-1}).
$$

Indeed on the central interval the first absolute moment of $R\phi(Ru)$
is $O(R^{-1})$, and outside it the remaining polynomial factors are absorbed
by the Schwartz tail. This argument estimates signed quantities before the
final use of absolute values. One may take $R=\epsilon\log N$ instead for any
fixed $\epsilon>0$, giving width $\sim(1+\epsilon)\log\log\log X$ and an
$O_\epsilon(1/\log\log\log X)$ error.

## 4. Return to distinct labels

On the zero side the average multiplies each cosine branch by
$\widehat K_X(\gamma_i\pm\gamma_j)$. Only $O(W_X^2 L^2)$ pairs can occur in
the sum branch, so its total cost is $O(W_X^2L^2/X)$. In the difference branch
the equal-index part before the factor $\widehat K_X(0)$ is, row by row,

$$
 \frac1\pi\int_0^\pi q(s)\cos(2s)\log(vs/(2\pi))\,ds+O(L/X)
 =-J_q+O(L/X).
$$

Use Riemann–von Mangoldt by parts as in the first note, replacing $m(\gamma/(v+2))$
by $m(\gamma/v)$ and $v\log(1+2/v)$ by 2 at cost $O(L/X)$ after normalization.
The entire multiple of $\log(v/(2\pi))$ vanishes by $G(2)=0$.
As $\widehat K_X(0)=1+O(R^{-2})$, the average is $Q_X-J_q+O(R^{-2})$.
Now use $O_X=T_X-1+C_*+O(L^c/\sqrt X)$ from the original detector and diagonal
calculation, for a fixed constant $c$. This proves the comparison.

The conditional transfer in Lean applies with the near sequence $2Q_X$ and
constant $2J_q$ once this analytic comparison is supplied. Neither the
comparison nor strict positivity is formalized by that transfer. The proof
does not delete repeated heights, and it leaves the signed statistic $Q_X$
to be estimated independently of the twin count.
