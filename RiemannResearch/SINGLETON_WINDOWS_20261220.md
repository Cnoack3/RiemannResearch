# One mean spacing and one Fourier test

## What the bound measures

Take a uniform start $t$ on $[0,T]$ and put $L=\log T/(2\pi)$. Count every positive zero occurrence through $T$ lying in $(t,t+1/L]$, including multiplicities. Switching the half-open endpoints changes only a finite set of starts. Write $K$ for this count. The conclusion from the classical restricted-support formula under RH is

$$
\liminf_{T\to\infty}\Pr(K=1)\ge
\frac{2931844637388587077}{4926796875000000000}
=0.59508128948\ldots .
$$

The estimate concerns uniformly chosen windows. It does not assert a spacing distribution or simplicity of every zero. A singleton really does select a simple zero. Occurrences at the same height enter the window together.

## The exact overlap

For $h=1/L$ below all positive heights put $x_{ij}=L(\gamma_i-\gamma_j)$ and $D=TL$. Here and below the sums include the diagonal. Integrating the pulses gives

$$
\Pr(K=1)=\frac{2N}{D}-\frac1D\sum_{i,j}(1-|x_{ij}|)_+
 +\mathbb E[K(K-2)\mathbf1_{K\ge3}].
$$

The last term is the nonnegative surplus in the Lean identity. For $F\ge(1-|x|)_+$, let $R_T(F)$ be the weighted reading with kernel $4F(x_{ij})/(4+(\gamma_i-\gamma_j)^2)$ and denominator $D$. The second sum divided by $D$ is at most $(1+h^2/4)R_T(F)$ because nonzero triangular terms have physical distance below $h$. This keeps the weight correction at finite height.

## Choosing the test

For $0\le t\le1$ use
$$
g(t)=\frac{1527130277}{1050000000}-\frac74 t^2+
\frac{7275463}{10000000}t^4-\frac{1161}{10000}t^6,\qquad G(t)=\int_0^t g(v)\,dv.
$$

The even frequency profile $g(2|u|)\mathbf1_{|u|\le1/2}$ has total mass one. Its squared transform is
$$
F(x)=\left(\int_0^1 g(t)\cos(\pi x t)\,dt\right)^2 .
$$
The transform convention is $\exp(-2\pi iux)$. By convolution, $\widehat F$ has support in $[-1,1]$. Plancherel gives integrability of $F$. For $|x|\le1$, integrate the degree-14 lower Taylor polynomial for cosine against $g$. Bound its powers of $\pi$ outward. With $v=x^2$ the resulting rational polynomial exceeds $1-223v/200$ and also the tangent to $\sqrt{1-\sqrt v}$ at $v=d^2$, where $d=1-(12119/25000)^2$. The first bound covers $|x|\le1/2$ and the second covers the remainder. The proof in [SingletonProfile.lean](Analysis/SingletonProfile.lean) certifies the inequalities on the full intervals.

## The external analytic step

[Montgomery's formula, in Carneiro, Chandee, Littmann and Milinovich, (1.5)](https://arxiv.org/pdf/1406.5462#page=2) gives $R_T(F)\to C$ under RH. Its normalization uses $N$ in place of $D$, with $N/D\to1$. Using the triangular transform of the squared sinc,
$$
C=\widehat F(0)+\int_{-1}^1 |u|\widehat F(u)\,du
=\int_0^1 g(t)^2\,dt+\int_0^1 t g(t)G(t)\,dt
=\frac{6921749112611412923}{4926796875000000000}.
$$
For the second equality, average the four signs in $|(\pm t\pm v)/2|$. The result is $\max(t,v)/2$. The exact overlap now gives $2-C$. At the same width the upper limiting probability of at least two occurrences is at most $(C-1)/2<0.20246$ by the second factorial moment. The same bound holds for an empty window since $\mathbf1_{K=0}\le 1-K+K(K-1)/2$.

### A smaller sufficient input

Define $F_{\rm near}(x)=F(x)\mathbf1_{|x|<1}$. Cutting away the far pairs retains the majorization and decreases the reading. Lean only needs the following one-sided estimate for the optimized conclusion.

$$
\forall B>C,\qquad R_T(F_{\rm near})\le B\quad\text{for all sufficiently large } T.
$$

Replacing $C$ by $3187/2000$ already gives $0.4065$. This weaker target allows a margin of more than $0.18858$ over the cost above. Both readings include all self-pairs and all same-height pairs of different labels. Clipping loses the Fourier support restriction. The external formula applies to the full test first, then positivity gives the clipped bound.

Lean checks the real-variable majorant, the exact cost, and the implication from the specified weighted limit. The application of the external Fourier formula to actual zeros under RH remains a separate proof obligation in Lean. The small-width theorem in [FineSingleton.lean](Analysis/FineSingleton.lean) has an adaptive radius and does not replace it.

## How much room is left in this test family?

Here is a paper-level comparison for real even frequency profiles of mass one on the same band. It bounds the best certificate of this form, without giving an upper bound on the true singleton probability. For any competing profile $g+k$ with $\int k=0$ write $H(t)=\int_0^t k$. Integration by parts gives
$$
C[g+k]-C[g]=2\int_0^1 r k+\int_0^1 k^2-\tfrac12\int_0^1 H^2,\qquad
r(t)=g(t)+\tfrac12\int_0^t G(v)\,dv.
$$
The last two terms are at least $3\|k\|_2^2/4$ by Cauchy–Schwarz. The competing amplitude is continuous, starts at one, and cannot change sign on $[0,1)$ if its square dominates the triangle. At $d$ it is at least $q=12119/25000$. Put $c(t)=\cos(\pi dt)$, $a=0.973568$, $b=0.480911$. Completing the square gives
$$
2-C[g+k]\le 2-C[g]+2b\left(\int_0^1 gc-q\right)+\tfrac43\|r-a-bc\|_2^2 <0.595081304 .
$$
To reproduce the last inequality, use the cosine polynomial through degree 18 with $3.1415926535897932$ in place of $\pi$. The uniform error is below $2.1\cdot10^{-11}$ by the degree-19 Taylor remainder and the error in $\pi$. Integrating its product with $g$ and the square of the residual by rational coefficients gives $\int gc-q<9.51\cdot10^{-9}$ and $\|r-a-bc\|_2<0.0000601$. Further progress could retain the nonnegative surplus or use information beyond a single squared transform.


The following rational computation checks the numerical part of this comparison independently of Lean.

```python
from fractions import Fraction as Q
from math import factorial

q = Q(12119,25000)
d = 1-q*q
a, b = Q('0.973568'), Q('0.480911')
lo, hi = Q('3.1415926535897932'), Q('3.1415926535897933')
err = (hi-lo) + (hi*d)**20/factorial(20)
# Entries are coefficients of t^(2j).
g = [Q(1527130277,1050000000), Q(-7,4), Q(7275463,10000000), Q(-1161,10000)]
p = [(-1)**j * (lo*d)**(2*j)/factorial(2*j) for j in range(10)]
def ip(u,v):
    return sum(x*y/(2*i+2*j+1) for i,x in enumerate(u) for j,y in enumerate(v))
e = [-b*y for y in p]
e[0] -= a
for i,x in enumerate(g):
    e[i] += x
    e[i+1] += x/(2*(2*i+1)*(2*i+2))
D = ip(g,p) - q + err
R = Q('0.0000601')
assert err < Q('0.000000000021')
assert D < Q('0.00000000951')
assert R > b*err and ip(e,e) < (R-b*err)**2
C = Q(6921749112611412923,4926796875000000000)
assert 2-C + 2*b*D + Q(4,3)*R**2 < Q('0.595081304')
```


## An independent route to the original target using the project’s zero matrix

The next argument gives $319339/750000=0.42578533\ldots$ at the same fixed mean spacing without appealing to Montgomery's pair formula. It is a paper proof. [SingletonTraceCharge.lean](Analysis/SingletonTraceCharge.lean) verifies the actual arithmetic score lower bound, the finite cycle inequality and the scalar transfer separately. Connecting the occurrence rows to the window lengths and proving the window approximation below are still needed in Lean.

### Arithmetic input and a finite inequality

Fix $\lambda=7/8$. On $(T,2T]$ write $N=N(T,2T)$ and $N_*$ for the count on $(T-\sqrt T,2T+\sqrt T]$. In the notation of [HardyZPackedScore.lean](Analysis/HardyZPackedScore.lean), let $A$ be the normalized truncated zero matrix on this enlarged interval. Its score satisfies
$$
Z=4\operatorname{tr}A-\|A\|_F^2-2N_*-(N_*-N)
   \ \ge\ 0.569339\,N
$$
eventually. Indeed the limiting lower coefficient is
$H_D(\lambda)=2-\lambda/2-2^{-1/2}\cot(\lambda/\sqrt2)>0.569339$.

Under RH all the rows come from the critical line. Expand each multiplicity into copies. The zero-side decomposition and the full Poisson identities of [HardyZPoissonRotation.lean](Analysis/HardyZPoissonRotation.lean) realize $A$ as a sum of outer products of truncations $v_i$ of unit vectors $f_i$. This applies to equal rows as well. Put $D_i=1-\|v_i\|^2$. In order of height take the edges between consecutive labels in the original block. Use zero weights for missing edges and for the return edge in cyclic order on the enlarged list. For a retained edge $(i,j)$ put
$$
z=|\langle f_i,f_j\rangle|,\qquad u=|\langle v_i,v_j\rangle|.
$$
Cauchy–Schwarz on the discarded coordinates gives $z\le u+(D_i+D_j)/2$. The increasing function
$$
k(z)=\begin{cases}z^2&0\le z\le1/2,\\z-1/4&1/2<z\le1\end{cases}
$$
has Lipschitz constant one and $k(z)\le u^2+(D_i+D_j)/2$. In the Frobenius square retain all diagonal terms and these consecutive pairs in both orders. The diagonal contribution to the score per label is $1-2D_i-D_i^2$. Each label belongs to at most two edges. It follows that
$$
Z+2\sum_{\rm edges} k(z)\le N.
$$
The subtraction of $N_*-N$ in $Z$ is important in this formula.

### Uniform charge on a unit gap

Let $X$ be the final cutoff, $h=2\pi/\log X$, and $T=X/2^j$ for a fixed $j\ge1$. For $x=|\gamma_i-\gamma_j|/h\in[0,1]$ the normalized full inner product has absolute value
$$
z=|B(x)|+o(1),\qquad
B(x)=\frac{\int_0^1\cos(\lambda t/\sqrt2)\cos(\pi\lambda xt)\,dt}
{\int_0^1\cos(\lambda t/\sqrt2)\,dt}.
$$
Indeed the Fourier integral of the squared window has phase $L(\gamma_i-\gamma_j)t/2$, with $L=\lambda\log(T/(2\pi))$. Its two ramps change the unnormalized integral by at most $2w$ for the fixed ramp width $w$. After division by the mass, of order $L$, this costs $O(w/L)$. Replacing $\log(T/(2\pi))/\log X$ by one costs $O_j(1/\log X)$ uniformly here, by the Lipschitz estimate for cosine.

For $0\le x\le2/3$ we have $B(x)\ge1-3x/4$. Since $k(z)\ge z-1/4$, this gives $k(B(x))\ge3(1-x)/4$. For $2/3\le x\le1$ we have $B(x)\ge0$ and $B(x)^2\ge3(1-x)/4$. Above $1/2$ the charge is already at least $1/4$ on this latter range. Thus
$$
2\sum k(z)\ \ge\ \tfrac32\sum_{\rm edges}(1-x)_+-o(N).
$$

Here is a rational check of the three polynomial inequalities. For the cosine in the second factor use its degree-14 lower polynomial, keeping its constant term exactly one after normalization. The moment bounds use the alternating series for the first cosine. The function below checks nonnegative Bernstein coefficients after changing variables to each indicated interval. The two rational bounds on $\pi$ are the standard 16-place enclosure.

```python
from fractions import Fraction as Q
from math import factorial as fac, comb
# lambda = 7/8. The kth moment integrates t^(2k)*cos(theta*t).
def m(k,j):
    return sum(Q(-49,128)**i / (fac(2*i)*(2*i+2*k+1)) for i in range(j+1))
lo,hi=Q('3.1415926535897932')*Q(7,8),Q('3.1415926535897933')*Q(7,8)
a=[Q(0)]*15
a[0]=1
for k in range(1,8):
    r = m(k,7)/m(0,8) if k%2==0 else m(k,8)/m(0,7)
    a[2*k] = (-1)**k * (hi if k%2 else lo)**(2*k)*r/fac(2*k)
def pos(v,l,r):
    n=len(v)-1
    c=[sum(v[i]*comb(i,j)*l**(i-j) for i in range(j,n+1))*(r-l)**j for j in range(n+1)]
    b=[sum(c[j]*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)]
    assert min(b)>=0
p=a[:];p[0]-=1;p[1]+=Q(3,4)
sq=[Q(0)]*29
for i,x in enumerate(a):
    for j,y in enumerate(a):
        sq[i+j]+=x*y
sq[0]-=Q(3,4);sq[1]+=Q(3,4)
pos(p,Q(0),Q(2,3))
pos(a,Q(2,3),Q(1))
for i in range(8):
    pos(sq,Q(16+i,24),Q(17+i,24))
```

### Passing to all starts

For the $N$ occurrences of the original block in increasing order, consider their start intervals of length $h$. A label loses its singleton status only where it overlaps the interval of its left or right neighbor. Thus the length of starts containing exactly one of these labels, divided by $h$, is at least $S=N-2\sum(1-x)_+$. Repeated labels cause no exception. Hence $Z+3(N-S)/4\le N+o(N)$, giving $S\ge (319339/750000-o(1))N$.

Apply this to the first $J$ dyadic blocks below $X$ at the **same** width $h$. Starts crossing any block boundary cost at most $2h$ each boundary because at most two adjacent blocks contribute there for large $X$ and fixed $J$. Discard the lowest remainder. Riemann–von Mangoldt gives a limiting lower probability at least $(319339/750000)(1-2^{-J})$. Now let $J$ tend to infinity. The reduction uses only the nearest neighbors even when a window contains many labels.
