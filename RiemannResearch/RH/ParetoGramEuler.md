# A finite arithmetic test for the exceptional-set bound

This is a paper argument. The formal width limit and the finite prime-reading
certificate are in [ParetoGramWidth.lean](ParetoGramWidth.lean) and
[ParetoGramHeight.lean](ParetoGramHeight.lean). This argument gives a different
sufficient estimate without requiring a list of zeros.

## A single finite sum at each grid point

Fix an integer $L\ge1$. Take **one** integer $n\ge3$ and put

$$
 h=2^{-n}, \qquad N=2n+3(L+1)+2, \qquad
 s_r=\tfrac12+h+i(r+\tfrac12)h \quad (0\le r\le L2^n).
$$

Use the Euler transform of the alternating zeta series,

$$
 E_N(s)=\sum_{j=0}^{N-1}2^{-j-1}
        \sum_{k=0}^j(-1)^k {j\choose k} (k+1)^{-s}.
$$

The proposed estimate at this height is

$$
  |E_N(s_r)|>10\, |s_r|\,h^2
  \quad\text{for every integer }r\text{ in the grid}. \tag{1}
$$

Under RH, (1) implies simplicity of every nontrivial zero through absolute
height $L$. Conversely, if the zeros through that height are simple then
every sufficiently large $n$ works. Thus finding a single successful $n$
at each of arbitrarily large integer heights would prove the requested
exceptional-set bound. Frequencies at each point involve just the integers
$1,\ldots,N$. The number of samples still grows like $L/h$.

## Uniform remainder

Write $\eta(s)=(1-2^{1-s})\zeta(s)$ and $D f(x)=f(x)-f(x+1)$.
For $f_s(x)=x^{-s}$ and $\sigma=\Re s>0$, integration of the $j$th
derivative over the unit cube gives

$$
 |D^j f_s(x)|\le D^j f_\sigma(x)
 \prod_{v=0}^{j-1}\left(1+\frac{t^2}{(\sigma+v)^2}\right)^{1/2},
 \qquad t=\Im s.
$$

Here $D^j f_\sigma$ is nonnegative for every $j$. When $\sigma\ge1/2$,
the logarithm of the product is at most
$\frac12\int_0^\infty\log(1+t^2/u^2)\,du=\pi|t|/2$.
Indeed the integrand is decreasing and convex, so on each unit interval
the integral dominates the midpoint value. Integration by parts gives the
displayed integral for $t\ne0$, and at zero it vanishes.

Applying the identity for the alternating sum of $f$ as half $f(1)$ plus
half the alternating sum of $Df$ repeatedly and then pairing gives

$$
 \eta(s)-E_N(s)=2^{-N}\sum_{k\ge1} D^{N+1}f_s(2k-1).
$$

The sum of the corresponding positive real differences over **all**
positive integers telescopes to $D^N f_\sigma(1)\le1$.
Thus $|\eta(s_r)-E_N(s_r)|\le 2^{-N}e^{\pi(L+1)/2}\le h^2/4$.

## The loss forced by a multiple zero

Pairing the alternating series gives

$$
 F(s)=\frac{\eta(s)}s=\sum_{k\ge1}\int_{2k-1}^{2k}x^{-s-1}\,dx.
$$

The integral defines an analytic function on $\sigma>0$ by locally uniform
absolute convergence. On $\sigma>1/6$ its modulus is at most
$6\eta(1/6)<10/3$. To see the last inequality, in the real Euler transform
every difference of positive order is at most $1-2^{-1/6}$, since
$D^j f_\sigma(1)-D^{j+1} f_\sigma(1)=D^j f_\sigma(2)\ge0$.
Hence $\eta(1/6)\le1-2^{-1/6}/2<5/9$.

Suppose $\rho=1/2+i\gamma$ has order at least two, with $0<\gamma\le L$.
The factor $1-2^{1-\rho}$ is nonzero. Map the half-plane $\sigma>1/6$
to the disk taking $\rho$ to zero. The Schwarz lemma applied twice gives

$$
 |F(s)|\le\frac{10}{3}
   \left|\frac{s-\rho}{s-(1/3-\bar\rho)}\right|^2.
$$

At $r=\lfloor\gamma/h\rfloor$ the numerator squared is at most
$5h^2/4$, and the denominator squared is at least $4/9$. Therefore
$|F(s_r)|\le75h^2/8$. The remainder divided by $|s_r|\ge1/2$ costs at most
$h^2/2$, giving $|E_N(s_r)/s_r|\le79h^2/8<10h^2$. This contradicts (1).
Under RH every nontrivial zero has the required real part, and conjugation
covers negative heights.

Conversely, at a fixed height with simple zeros, local factorization and
compactness give a constant $c_L>0$ with $|F(s_r)|\ge c_L h$ for all
sufficiently small $h$. Near each zero the horizontal separation alone
gives this bound. Away from the finitely many zeros the modulus has a
positive minimum on the limiting segment, which also controls the extra
half-step at the upper endpoint by continuity. The remainder estimate then
gives (1).

**Open step.** Show that the finite sums in (1) stay above the threshold
at a suitable resolution for unbounded $L$. Bounding the truncation error
alone gives no such lower bound.
