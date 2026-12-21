# Signed prime blocks at the cube root and beyond

Let $0\le r\le P\le M$ be integers, $N=M-P$, $L=\log(2M)$,
$a_m=\Lambda(m)-1$, and set

$$
S_a=\sum_{d=1}^r\sum_{P<m\le M}a_m a_{m-d},\qquad
H_a=S_a+\tfrac12 N\log(r+1).
$$

[Condition (H)](FZPairArithmetic.md) asks for a uniform upper bound
$H_a\le o(M\log M)$. The unrestricted block problem at $r\le M^{1/3}$
remains **open**. The results here prove some ranges and remove
proper prime powers throughout $r\le M^{1-\eta}$ under RH.

## Finite results in Lean

[SignedPrimeBlock](../Analysis/FZSignedPrimeBlock.lean) indexes a shift
by $n=m-d$, so $P-d<n\le M-d$. Its `signed` is $S_a$ and
`cost` is the term added in $H_a$. Define

$$
B=\sum_{\substack{1\le d\le r\\2\mid d}}
\sum_{\substack{P-d<n\le M-d\\n,n+d\ {\rm prime}}}
 \log n\log(n+d),\qquad
V=\sum_{d=1}^r\sum_{P-d<n\le M-d}(1-\Lambda(n)-\Lambda(n+d)).
$$

The exact expansion `row_exact` and the unconditional theorem `reduction`
give, with an absolute $C>0$,

$$
0\le S_a-(B+V)\le r(2C\sqrt M\log M+\log^2 M).
$$

Each odd shift has at most one ordinary prime pair, starting at two.
The other error uses the checked $\psi-\theta$ estimate.
The theorem `one_shift` gives $H_a\le2M+2C\sqrt M\log M+\log^2 M$
for $r=1$. The theorem `short_block` gives $H_a\le2M$ whenever
$rN(1+\log M)^2\le M$, for every shift range. Both imply (H) on
their stated domains since $M=o(M\log M)$. The case $r=0$ is empty.

## What is needed at the cube root

On RH the classical estimate $\psi(x)-x=O(\sqrt{x}\log^2(2x))$
at the four endpoints gives $V=-rN+O(r\sqrt M L^2)$.
Thus uniformly for $r\le M^{1/3}$,

$$
H_a=B-rN+\tfrac12 N\log(r+1)+O(M^{5/6} L^2).
$$

This equivalence also works for $r=o(\sqrt M/L)$.
A bound $B\ll rN$ alone loses both the leading constant and the
negative logarithmic correction on long blocks.

### Ranges where the estimate follows on paper

* For every $R=o(\log M)$, (H) holds unconditionally for $r\le R$
  and every block. Indeed the upper sieve in
  [Goldston, Pintz and Yıldırım, published (5.3)–(5.5)](https://www.impan.pl/shop/en/publication/transaction/download/product/82288)
  bounds the number of prime pairs of distance at most $r$ in
  $(Y,2Y]$ by $O(rY/\log^2 Y)$ for $1\le r=o(\log Y)$.
  One can also use a fixed small multiple of $\log Y$ then let
  that multiple tend to zero. Sum on dyadic pieces above $\sqrt M$,
  multiplying by $O(\log^2 Y)$. Crossings cost $O(r^2L^3)$,
  smaller indices cost $O(r\sqrt M L^2)$, and $V\le rN$.
  The finite reduction completes the bound.
* For fixed $\delta>0$, $M^\delta\le r\le M^{1-\eta}$ and
  $rN=o(M\log M)$, (H) holds unconditionally. In particular the
  whole cube-root range is covered if $N=o(M^{2/3}\log M)$.
  To justify this, [Brun–Titchmarsh with modulus one](https://personal.science.psu.edu/rcv4/571s25/Class571-04.pdf)
  bounds the sum of $|a_m|$ on any interval of length $Y\ge M^\epsilon$
  in $[1,M]$ by $O_\epsilon(Y)$. Indeed the primes cost
  $O(YL/\log Y)$ and powers of exponent at least two cost
  $O((\sqrt Y+1)L^2)$ by counting the possible bases separately.
  If $N\ge M^{\eta/2}$ apply this bound twice to get $|S_a|\ll_{\delta,\eta}Nr$.
  Otherwise use $NrL^2\ll M^{1-\eta/2}L^2$. The cost is $O(Nr)$.
  For the cube-root assertion use $\delta=1/4$ and bound smaller
  shifts trivially by $NrL^2$.
* Under RH, $N=o(\sqrt M/L)$ suffices for **all** $r\le P$.
  Each inner backward sum is $O(\sqrt M L^2)$ by the two endpoints.
  For $N\ge M^{1/4}$ the preceding interval bound gives
  $|S_a|\ll N\sqrt M L^2$. Below that threshold one extra logarithm
  is harmless.

## Removing proper powers up to $M^{1-\eta}$ under RH

The following proof is on paper apart from the finite sampling lemma.
Write $e_n=\Lambda(n)\mathbf1_{\{n\ {\rm a\ proper\ prime\ power}\}}$
and $b_n=a_n-e_n$. Thus $b_n=\mathbf1_{\{n\ {\rm prime}\}}\log n-1$.
For $1\le r\le P\le M$,

$$
\boxed{|S_a-S_b|\ll M^{2/3}r^{1/3}L^4.}
$$

In particular the error is $O(M^{1-\eta/3}L^4)$ throughout the requested
range. This comparison retains the centering of ordinary primes. At
large shifts the separate linear terms cannot simply be replaced by
their lengths at the precision needed here.

Extend $a$ by zero to nonpositive indices and define, for positive $n$,

$$
F(n)=\sum_{d=1}^r a_{n-d},\qquad
G(n)=\sum_{d=1}^r a_{n+d}\mathbf1_{\{P<n+d\le M\}}.
$$

Expansion and reindexing give the signed identity

$$
S_a-S_b=\sum_{P<m\le M}e_m F(m)+\sum_{1\le n\le M}e_nG(n)
-\sum_{P<m\le M}e_m\sum_{d=1}^r e_{m-d}.
$$

The last sum is $O(\sqrt{Mr}L^4)$ by the elementary proper-power
count above. For $f=F,G$ the two inputs are

$$
\sum_{1\le n\le 2M}|f(n)|^2\ll MrL^4,\qquad
|f(n+1)-f(n)|\ll L\quad(1\le n<2M).
$$

For the first, use [Selberg's integral as stated in Bhowmik and
Schlage-Puchta, Lemma 1](https://arxiv.org/pdf/0806.3295) on full
windows. With integer $r$ the integrand is constant on each unit cell.
There are $O(r)$ clipped windows at zero for $F$ or at $P,M$ for $G$.
The RH endpoint bound gives $O(\sqrt M L^2)$ on each, including
intervals clipped at both ends. Empty windows cost zero.
The second estimate follows by deleting one entry and adding one.

For sites $S$ with disjoint right windows of integer length $U$ in
$[1,2M]$, the Lean lemma `sample_bound` gives

$$
\sum_{n\in S}|f(n)|\le |S| E+
\sqrt{\frac{|S|}{U}\sum_{m\le2M}|f(m)|^2}
$$

if $|f(n)|\le |f(m)|+E$ throughout the window at $n$.
Square the positive part of $|f(n)|-E$, sum over its window and
use Cauchy–Schwarz. Here $E\ll U L$.

Fix an exponent $k\ge2$ and a dyadic interval $[Y,2Y)$ up to $M$.
The $k$th powers in it have cardinality at most $\sqrt{2Y}$ and
spacing at least $\sqrt Y$ by the binomial formula. Choose

$$
U=\left\lfloor\min\{\sqrt Y,(Mr/\sqrt Y)^{1/3}\}\right\rfloor .
$$

Both alternatives are at least one. The sampling bound is

$$
\ll \sqrt Y\,U L+(Mr\sqrt Y/U)^{1/2}L^2
\ll M^{2/3}r^{1/3}L^2 .
$$

Indeed the first term uses $U\le(Mr/\sqrt Y)^{1/3}$.
When the spacing caps $U$, the second is $O(\sqrt{Mr}L^2)$.
Applying the displayed bound just for squares and summing over
$O(L)$ intervals costs $O(M^{2/3}r^{1/3}L^4)$ including the weight $L$. For all $k\ge3$ together, use the simpler
pointwise RH bound times $O(M^{1/3}L)$ sites and weight $L$ if
$r\ge\sqrt M$. For $r<\sqrt M$ the trivial window bound $O(rL)$
times those sites and weight $L$ is $O(M^{1/3}r L^3)$.
Both fit the boxed bound. This proves the comparison uniformly in $P$.

## A uniform estimate on unrestricted blocks under RH

For every fixed $0<\eta<1$ and $1\le r\le M^{1-\eta}$ the following
paper bound gives cancellation, with logarithmic losses,

$
|S_a|\ll_\eta M L^3\log(2r).
$

Write $e(t)=\exp(2\pi i t)$, $D_h(t)=\sum_{j=1}^h e(jt)$,
$A(t)=\sum_{P<m\le M}a_m e(mt)$ and
$B_K(t)=\sum_{1\le n\le K}a_n e(nt)$ for $M\le K\le2M$.
Let $\mathbb E$ denote the uniform mean over these integers $K$.
For every such $K$ the desired sum equals
$\int_{-1/2}^{1/2} A\overline{B_K D_r}\,dt$ by orthogonality.
This freedom in the right endpoint saves one logarithm.

For $1\le h\le r$, Parseval and the same Selberg estimate used above give

$
\int |A D_h|^2\ll MhL^4,\qquad
\mathbb E\int |B_K D_h|^2\ll_\eta MhL^2 .
$

Indeed each coefficient sums a length $h$ window on the relevant
support. For $A$ at most $2h$ boundary coefficients cost $O(ML^4)$
each by RH. For $B_K$ the left boundary costs $O(h^2L^4)$ in total
by the RH estimate up to $h$, absorbed since $h\le M^{1-\eta}$.
At the right boundary the partial windows have lengths $1\le j<h$
and end at $K$. For each $j$ their mean square over $K$ is
$O(jL^2)$ by Selberg, giving $O(h^2L^2)$ after summation.
The full windows in both estimates cost $O(MhL^2)$.

On $|t|\le1/(2h)$ we have $|D_h(t)|\ge 2h/\pi$. Thus the integrals
of $|A|^2$ and $\mathbb E|B_K|^2$ there are respectively
$O(ML^4/h)$ and $O_\eta(ML^2/h)$. Use dyadic $h=1,2,4,\ldots\le r$,
assigning $1/(4h)<|t|\le1/(2h)$ to each scale and including the
remaining central interval at the largest scale. On each such piece
$|D_r|\le 2h$ by the geometric series or by $r<2h$ at the last scale.
Cauchy–Schwarz in $K,t$ gives $O_\eta(ML^3)$ per piece, as claimed.
Absolute values lose the sign needed to go from this estimate to (H).

## Remaining ordinary-prime estimate

In $S_b$ all odd-shift prime products except those starting at two
vanish. Discarding those exceptional products costs $O(r L^2)$.
With $\theta$ the prime-only Chebyshev function the remaining condition is

$$
B+rN-r(\theta(M)-\theta(P))
-\sum_{d=1}^r(\theta(M-d)-\theta(P-d))
+\tfrac12N\log(r+1)\le o(M\log M).
$$

The sample bound removes the sparse exceptional weights. It gives no
saving of the required size for the dense ordinary-prime correlation.
In particular the full cube-root case and the longer ranges of (H)
remain unresolved, as does the [PCC application](FZPairArithmetic.md).
