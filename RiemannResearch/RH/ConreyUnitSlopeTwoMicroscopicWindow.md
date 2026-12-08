# A coefficient-one slope-two bound on a fixed near-line transition window

Let \(L=\log T\), \(y=L(\sigma-1/2)\), and let \(N_+(\sigma,T)\) count the actual nontrivial zeros with \(0<\gamma\le T\) and \(\beta\ge\sigma\), with analytic multiplicity. The following finite-height conclusion holds uniformly in the cutoff, with coefficient exactly one:
\[
 N_+(1/2+y/L,T)\le TL e^{-2y},
 \qquad 0\le y\le 1.55584168,\qquad T\ \text{sufficiently large}.       \tag{1}
\]
The input for this endpoint is Conrey's published shifted mollified mean square, via its explicit fixed-strike stop-loss consequence. No estimate for the critical-line proportion is needed. The interval has width \(1.55584168/\log T\) in the unscaled real part. A uniform one-logarithm slope two on a strip of fixed positive width remains open. [Conrey, §5](https://doi.org/10.1515/crll.1989.399.1) · [Derivation of the stop-loss profile](OptimizedHorizontalMoments20261119.md)

## Sharpened closed windows

The [optimized closed-window proof](SharpClosedSlopeTwoWindows.md) certifies the Conrey-only endpoint 1.55584168166444711 and a scalar obstruction at 1.55584168166444712. Using the repository’s cumulative Montgomery–Taylor proportion gives the unconditional closed radius 1.82364680975892. The external Knausgård and ten-point cumulative proportions give 1.82523329155292840 and 1.82538813913189579 under their respective source statements.

## Reflection and one fixed strike

Sample an occurrence uniformly among the \(N(T)\) zeros at these heights, put \(X=L|\beta-1/2|\), and \(S_T(v)=\mathbb E[(X-v)_+]\). For each fixed \(v>0\),
\[
 \limsup_{T\to\infty}S_T(v)\le F(v)
   =\log\!\frac{1-e^{-22v/7}}{1-e^{-8v/7}},\qquad
 \frac{N(T)}{TL}\longrightarrow\frac1{2\pi}.
\]
For \(y>0\), reflection gives \(2N_+(1/2+y/L,T)=N(T)\mathbb P(X\ge y)\), retaining atoms exactly at the threshold. For \(v<y\), the inequality \((X-v)_+\ge(y-v)\mathbf1_{\{X\ge y\}}\) bounds the probability by \(S_T(v)/(y-v)\).

At \(y=0\), use \(N_+\le N(T)\). On \(0<y\le7/6\), reflection gives a simultaneous bound on \(e^{2y}N_+/(TL)\) whose limiting upper value is at most \(e^{7/3}/(4\pi)<0.821\). To cover \(7/6\le y\le A\), choose a single rational strike \(v\le2/3\). The function \(e^{2y}/(y-v)\) increases there, since its logarithmic derivative is \(2-1/(y-v)\ge0\). Consequently
\[
 \limsup_{T\to\infty}\;\sup_{7/6\le y\le A}
   \frac{e^{2y}N_+(1/2+y/L,T)}{TL}
 \le \frac{e^{2A}F(v)}{4\pi(A-v)}.
\]
For the simple strike \(v=2/3\), the right side is strictly below \(0.999999\) at \(A=1.55584\). The choice \(v=0.6665889\) gives a strict bound below \(0.999999999\) at \(A=1.55584168\). The strict margins imply (1) for all sufficiently large heights, uniformly throughout the closed interval. Only one fixed-strike height limit was used for each certificate.

For comparison, an upper asymptotic off-line fraction \(d\) gives (1) on every closed window of radius \(A<\frac12\log(4\pi/d)\) by reflection alone. The peer-reviewed critical-line proportion \(0.417293962\) gives limiting radius \(1.53554834\ldots\). The independent Lamzouri preprint’s proportion gives limiting radius \(1.82364680\ldots\), hence the closed window \(A=1.82364\) by that route. Each limiting radius refers to this proportion-only argument. [Proportions, source statements and exact arithmetic](HorizontalTransferProfile.md)

## Exact rational certificate

All decimal literals passed to the rational constructor are exact. The positive exponential Taylor tail is bounded by a geometric series. For \(0<z<1\), the same procedure bounds \(\mathrm{Li}_1(z)=-\log(1-z)\). Machin's identity and alternating arctangent bounds give the strict lower bound for \(\pi\). The three assertions implement the strict margins used in the proof.

```python
from fractions import Fraction as Q
from math import factorial

def exp_bounds(x):
    s = sum(x**j / factorial(j) for j in range(41))
    return s, s + x**41 / (factorial(41)*(1-x/42))

def neg_exp_bounds(x):
    lo, hi = exp_bounds(x)
    return Q((10**15/hi).__floor__(),10**15), Q((10**15/lo).__ceil__(),10**15)

def li1_bounds(z):
    lo = sum(z**j / j for j in range(1,65))
    return lo, lo + z**65 / (65*(1-z))

def atan(x, n):
    return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(n+1))

pi_lower = 16*atan(Q(1,5),11) - 4*atan(Q(1,239),10)
def ratio(v, A):
    u = neg_exp_bounds(Q(8,7)*v)[1]
    l = neg_exp_bounds(Q(22,7)*v)[0]
    F_upper = li1_bounds(u)[1] - li1_bounds(l)[0]
    return exp_bounds(2*A)[1]*F_upper / (4*pi_lower*(A-v))

assert exp_bounds(Q(7,3))[1] / (4*pi_lower) < Q('0.821')
assert ratio(Q(2,3),Q('1.55584')) < Q('0.999999')
assert ratio(Q('0.6665889'),Q('1.55584168')) < Q('0.999999999')
```
