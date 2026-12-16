# Binomial propagation and Gaussian prime blocks

The loss for a trace of $n$ disk bases over a distance $u$ is

$$
P_n(u)=\sum_{j=0}^{n-1} 2^j {u\choose j},\qquad
L_n(M)=P_n\bigl(M(8n-1)\bigr) \quad(n>0).
$$

The conventions are $P_0=0$ and $\binom uj=0$ for $j>u$. Counts include
multiplicities. The conclusions below distinguish statements in Lean from
the asymptotic comparisons on paper.

## Finite statements in Lean

In [DiskPowerBlocks](Analysis/DiskPowerBlocks.lean), `trace_step` gives
the exact elimination
$g(l)=f(l+1)-z_a f(l)=\sum_{i\ne a} c_i(z_i-z_a)z_i^l$,
where $f(l)=\sum_i c_i z_i^l$. The first $n$ moduli of $f$ at most $B$
give the first $n-1$ moduli of $g$ at most $2B$. The identity
$P_{n+1}(u+1)=P_{n+1}(u)+2P_n(u)$ is `binomialLoss_step`.
It is the one-step form of the hockey-stick summation. Induction on the family
and then on the offset gives `power_propagation`,
$|f(u)|\le B P_n(u)$ for every natural $u$, including repeated or zero bases.

For unweighted disk points with one on the circle, `block_power_peak` gives

$$
\max_{0\le j<n}\left|\sum_i z_i^{M+j}\right| > \frac1{4L_n(M)} .
$$

The detected multiple $Mm$ is at offset $M(m-1)$, with $1\le m\le8n$.
This accounts for the subtraction of $M$ in the horizon. Doubling by
conjugation before taking the norm gives `real_block_peak` for a real
measurement. For $R=\max |z_i|>0$, at some $j<2n$,

$$
R^{M+j}/4 < L_{2n}(M)\left|2\sum_i\Re(z_i^{M+j})\right|.
$$

In [DiskPowerSampling](Analysis/DiskPowerSampling.lean), the signed
interpolation residual is $f(x)-\sum_{t\in S}c_t f(t)$. If every set
of $h$ observed orders recovers the $n$ block values with residual at
most $E$ and coefficient moduli at most $A$, fewer than $h$ observations
can have modulus at most $B\ge0$ whenever

$$
L_n(M)(E+hAB)\le\tfrac14 .
$$

The interpolation hypotheses remain necessary for this argument. A bound on a
complex modulus alone cannot force a positive real part.

## Annulus and Gaussian jumps

[DiskPowerReverse](Analysis/DiskPowerReverse.lean) retains the exact identity

$$
r^u F(T-u)=\sum_i c_i z_i^T(r/z_i)^u
$$

for $u\le T$ with nonzero bases. For $0<r\le1$, $|z_i|\ge r$ and
$n\le T+1$, `backward_power_bound` gives

$$
r^u|F(T-u)|\le P_n(u)\max_{0\le j<n}|F(T-j)|.
$$

For $n>0$, write the measured row as $\phi_i w_i Y_i=F(i)+E_i$,
where $|\phi_i|=1$, $w_i\ge0$ and $Y_i$ is real. At an observed center
let $Y_i^-,Y_i^+$ denote its two neighbors and
$J_i=\max(Y_i-Y_i^-,Y_i^+-Y_i)$. With $Y_i^-\le C$, $Y_i^+\ge-C$,
`terminal_jump_budget` gives, for some terminal index $i=T-j$ with $j<n$,

$$
r^u |F(T-u)|\le P_n(u)\bigl(w_i(C+J_i)+|E_i|\bigr).
$$

The signed residual is charged at the selected center. The earlier
trace needs no prime approximation. This is a finite implication with
the displayed input hypotheses.

### Application to the prescribed jump rows on paper

Use the notation of *The Critical Line*, “Recovery proof”. Suppose a
good row gives $|F(t_0)|\ge 1/3$, $u=T-t_0$, $r=\exp(-Dh_v/N)$,
$Th_v\le2N$, $w_i=e^{-dH_i}$ and $|E_i|\le E$. Put

$$
\Lambda=\frac{Dh_v u}{N}+\log(3P_n(u)).
$$

The retained signal is at least $e^{-\Lambda}$ at a terminal center.
The measured rise there satisfies
$J_i\ge e^{dH_i}(e^{-\Lambda}-E)-C$.
For $C\ge0$, $H_i\ge N$ and $d\ge0$, the sufficient error condition

$$
E+C e^{-dN}\le\tfrac12 e^{-\Lambda}
$$

gives $\log(1+[J_i]_+)/H_i \ge d-(\Lambda+\log2)/N$.
Thus the radial cost is unchanged. The old propagation contribution
$n\log(1+2T)$ falls to $\log P_n(T-t_0)$ in the numerator.
With $dN>8D$, $E=O(j\log(2j)e^{-8D})$, bounded neighbors and
$\log P_n(u)+\log(j+1)=o(D)$, this budget has ample slack because
$\Lambda\le2D+\log(3P_n(u))$.

In the prescribed construction $m=\lceil\sqrt{j}\log^2(2j)\rceil$,
$n=O(\sqrt{j}\log(2j))$, $\log N\ge m2^{j+2}\log 2$ and
$D\ge\log^2 N$. Even the old cost is $o(D)$. Thus this substitution
alone does not shorten the prescribed rows, remove the exceptional rows,
or relax their scale condition. The earlier Abel peak, empty band and
row selection are analytic inputs here. They are not conclusions of
`terminal_jump_budget`.

## Size of the improvement on paper

For fixed $n\ge1$, $P_n(u)\sim (2u)^{n-1}/(n-1)!$ as $u\to\infty$.
The old to new ratio at $T=u$ is asymptotic to $2u(n-1)!$.
For every $n\ge1$, `binomialLoss_degree` bounds $P_n(u)$ by
$(1+2u)^{n-1}$. For a varying count, put $v=n-1$. The checked tilt inequality is

$$
q^v P_n(u)\le(1+2q)^u\quad(0\le q\le1).
$$

At $v=0$ the loss is exactly one. At $0<v\le2u$, take $q=v/(2u)$
and use $1+x\le e^x$. This gives $P_n(u)\le(2eu/v)^v$. For every
$u$ the bound $P_n(u)\le3^u$ also holds. Hence $n=o(u)$ suffices for
$\log P_n(u)=o(u)$, whereas $n\log(1+2u)=o(u)$ required
$n=o(u/\log u)$. For instance $n=\lfloor u/\sqrt{\log u}\rfloor$
falls in the enlarged range. This comparison concerns the propagation
budget. It does not produce the underlying samples.

At the forward horizon, $L_n(M)\le(30eM)^{n-1}$ for $n\ge2$, $M\ge1$,
since $2(8n-1)/(n-1)\le30$. Thus the log cost is $O(n\log(2M))$
in place of $O(n\log(2Mn))$. This removes an $n\log n$ term when
$M$ is small. When $M$ grows as a fixed positive power of the main
scale and $n$ has polynomial growth, the log cost is still of order
$n$ times the log of that scale. In particular this alone does not
improve the exponent $\eta/(9-\eta)$ for the local factorial-moment
sampling argument with $M\asymp m^7$, $h=\lceil m^\eta\rceil$.
There the strict gap $9b/(1+b)<\eta$ and the interpolation residual
remain decisive.

For the same finite family the two ratios below measure the gain in
allowable error before charging any other costs. Values are rounded from
integer binomial sums.

| Comparison | Count | Old factor | New factor | Old / new |
| --- | ---: | ---: | ---: | ---: |
| Reverse, $T=u=10^6$ | 8 | $2.5600\cdot10^{50}$ | $2.5396\cdot10^{40}$ | $1.0080\cdot10^{10}$ |
| Reverse, $T=u=10^6$ | 32 | $4.2950\cdot10^{201}$ | $2.6104\cdot10^{161}$ | $1.6453\cdot10^{40}$ |
| Forward, $M=1000$ | 8 | $7.2062\cdot10^{40}$ | $1.0001\cdot10^{32}$ | $7.2055\cdot10^8$ |

One cannot uniformly replace $n$ consecutive samples by $n-1$ for
arbitrary disk points. The $n$th roots of unity have vanishing power
sums at $1,\ldots,n-1$. The conjugate pairs of roots of $z^{2n}=-1$
give the corresponding obstruction for real traces of $n$ chosen
representatives through order $2n-1$.

## A sparse test for actual Gaussian prime sums

The following result uses the heat schedule in
[GaussianPrimePowerTest](Analysis/GaussianPrimePowerTest.lean).
At scale $k$ and order $m>0$, put $x=mk^4$, $w=mk^2$. The real reading is

$$
Y_{k,m}=\frac{\displaystyle e^{x+w/4}-
\frac{1}{\sqrt{\pi w}}\sum_{p\le e^{2x}}(\log p)e^{-(\log p-x)^2/w}}
{e^{x/2+w/16}}.
$$

Here $p$ ranges over primes. Put $D_*=\sup_\rho|\Re\rho-1/2|$ for
nontrivial zeta zeros, with zero included. For $0\le b<1/2$, take

$$
q_b=\frac{3(1/2-b)}{3/2-b}, \qquad
p_0\ge q_b,\qquad
W_k=\left\lfloor\frac{(2k)^{p_0}}{2\log^A(2k)}\right\rfloor
$$

with $A$ any fixed real number. In [GaussianPrimeBlocks](Analysis/GaussianPrimeBlocks.lean),
`cofinal_gaussian_blocks_iff_strip` states that $D_*\le b$ if and only if
for arbitrarily large integers $k$ there are positive integers $M,d$ with

$$
|Y_{k,m}-1/2|\le\tfrac12 e^{bmk^4}
\qquad(m=d(M+j),\ 0\le j<W_k).
$$

The start and stride may vary without an upper bound. The starting
order is a multiple of the stride. For $b=0$, $p_0=1$, this requires
$0\le Y_{k,m}\le1$ on $\lfloor k/\log^A(2k)\rfloor$ consecutive
multiples. `cofinal_gaussian_blocks_iff_RH` gives the RH equivalence.
In [PrimeAiryGaussianBlocks](RH/PrimeAiryGaussianBlocks.lean),
`gaussian_blocks_iff_path` identifies this condition with cofinal
pinning of the prime Airy grid for any fixed continuous path. This uses
the two deterministic RH equivalences. It requires no distributional
identification of an Airy process.

One can also prescribe $M_k,d_k$ in advance with eventual positivity.
For `prescribed_gaussian_blocks_iff_RH` it suffices that the integer
width dominates $\lfloor(2k)^q/2\rfloor$ eventually for each fixed
$q<1$. This includes $\lfloor k\exp(-\sqrt{\log(2k)})\rfloor$ since
$(1-q)\log(2k)-\sqrt{\log(2k)}\to\infty$. This specific example is
a paper specialization. The proof gives no fixed exponent $q<1$
that works at zero slope.

### Why the logarithmic saving survives

Suppose that $\beta-1/2>b$ for one zero, using reflection if necessary.
Choose $b<a<\beta-1/2$ and retain exactly the positive-ordinate copies
with $\Re\rho\ge1/2+a$ and $\Im\rho\le2k$. The heat atom is

$$
z_\rho=\exp\bigl(k^4(\rho-1/2)+k^2(\rho^2-1/4)/4\bigr).
$$

Write $S$ and $O$ for sums of $\Re(z_\rho^m)$ over retained and omitted
copies, respectively, through height $2k$, and $E=Y-2(S+O)-1/2$.
The signed identity and budgets are

$$
Y-\tfrac12=2S+2O+E,\qquad |E|\le\tfrac14,\qquad
|O|\le\tfrac1{16} e^{amk^4}.
$$

The first bound holds for all positive orders eventually by
`centered_primeReading_uniform`. The second follows from the ordinate
damping and $256N(2k)\le k^2$ eventually. At a successful order the
combined bound on $|2S|$ is at most $(1/2+1/8+1/4)e^{amk^4}$.
The proof can allow $2e^{amk^4}$ here.

For $n$ retained copies, `gaussian_block_peak` detects some $j<2n$
with $|z_\rho|^m/4 < L_{2n}(M)|Y-1/2-E-2O|$. The fixed zero eventually
satisfies $|z_\rho|\ge8\cdot3^{16n}e^{ak^4}$, since the strict gap
times $k^4$ dominates every fixed multiple of $k^2$. The checked bound
$L_{2n}(M)\le 3^{16nM}$ and $m\ge M$ now rule out success.
This last step only uses a coarse consequence of the binomial bound.

The internally proved [Ingham estimate](Analysis/ActualInghamLittlewoodDensity.lean)
gives $n\ll(2k)^{q_a}\log^{2+q_a}(2k)$. Since $q_a<q_b$, the entire
doubled block fits in $W_k$ eventually. The width saving comes from
trimming and this strict density gap. It cannot be credited to the
factorial improvement alone. Conversely, `trace_scale_upper` and the
uniform half correction give the desired interval simultaneously at all
positive orders when $D_*\le b$.

**Open arithmetic estimate.** For a concrete choice, set $M=d=1$ and
$A=4$. Prove for arbitrarily large $k$, simultaneously for all
$1\le m\le\lfloor k/\log^4(2k)\rfloor$, that

$$
e^{x+w/4}-e^{x/2+w/16}
\ \le\ \frac{1}{\sqrt{\pi w}}\sum_{p\le e^{2x}}(\log p)
   e^{-(\log p-x)^2/w}
\ \le\ e^{x+w/4},\qquad x=mk^4,\quad w=mk^2 .
$$

This is exactly $Y_{k,m}\in[0,1]$ and would prove RH. At a fixed
positive $b<1/2$, the wider centered interval above would prove the
corresponding strip. The jump-row program has its separate one-sided target of a
fixed positive margin below $1/2$ for a positive fraction of complete
rows at unbounded slopes, or arbitrarily small positive thresholds
for RH. Neither calculation proves its own arithmetic premise.

## First multiples and one sign

[GaussianPrimeDeficit](Analysis/GaussianPrimeDeficit.lean) sharpens the
arithmetic target for a block starting at the first positive multiple.
For each fixed $A$ and $L_k=\lfloor k/\log^A(2k)\rfloor$, let $d_k$
be any eventually positive integer stride. Then

$$
\lim_{k\to\infty}
\max_{1\le j\le L_k}\frac{\log\max(1,Y_{k,d_k j})}{d_k j k^4}=D_*,
$$

with zero used for an empty maximum. For $M=1$ the lower bound on the
prime sum alone, equivalently $Y_{k,d_k j}\le1$ for every $j$ in
the block, suffices at arbitrarily large $k$. The start restriction is
essential to this proof. No comparable one-sign conclusion for arbitrary
late starting orders is asserted.

The signed identity above keeps the omitted terms. For a zero beyond
the test slope $b$ take $a$ strictly between $b$ and its displacement.
Raise the retained bases to the stride and use
`large_real_power_scaled` at scale $\exp(a d_k k^4)$. For some
$j\le 8n$, the retained real sum exceeds $2\exp(a d_k j k^4)$.
The signed errors are smaller. The strict gap in the density exponent
absorbs the factor eight via `retained_fit_eight`. This gives the same
strip widths as above for the one-sided bound $Y_{k,d_k j}\le\exp(b d_k j k^4)$.
The prime lower bound on a cofinal set of scales is still open.

## Logarithmic blocks across scales

For each k take the first W(k) multiples of any one positive stride.
With $x=mk^4$, $w=mk^2$, let G denote the Gaussian prime sum above.
The required lower bound at tolerance $b$ is

$$
G \ge \exp(x+w/4)-\exp(x/2+w/16)\exp(bx),
$$

equivalently $Y_{k,m}\le\exp(bx)$. Theorem `six_log_target_iff_RH`
uses $W(k)=\lfloor6\log(2k)\rfloor$, $X=2^n$, and $b=1/\log X$.
RH is equivalent to success on at least $X/\log^5 X$ distinct k in
$[X,2X)$ for arbitrarily large n. The same holds for the original
ceiling of eight times the logarithm. In `log_blocks_iff_RH`, for
each fixed $p<1$ one needs $X^p$ successes in arbitrarily late windows.
Those windows can depend on p and the nonnegative exponent can vanish
arbitrarily slowly. The stride can depend on k.

Here the short horizon follows from a positive Fejer peak and the
change of the almost maximizing zeros with k. Write

$$
f_\rho(k)=(\beta-1/2) k^2 + (\beta^2-\gamma^2-1/4)/4.
$$

A zero beyond a fixed rate $b\ge0$ forces a large maximum H of this
score at every large k. Among copies through height 2k retain those
with $k(H-f_\rho(k))\le10^{-6}$. Each discarded normalized modulus
is at most $\exp(-k/10^6)$. A successful scale then needs more than
$1.48\log(2k)$ such copies by `constant_cost` at threshold $1/256$.
Jensen's bound rules out that many right-hand copies within 0.01 of
one ordinate. Choose a rightmost near-maximum zero. It has a companion
with a different ordinate at distance greater than 0.01. If two scales
choose the same zero, comparing this companion's affine score at both
scales forces the squared ordinates to differ by less than 0.0001.
Hence `short_success_count` assigns distinct witnesses. Through height
4X the fixed-strip Ingham estimate gives a strict power saving.

**Unconditional estimate.** Every positive order eventually satisfies
the centered error bound $|Y_{k,m}-1/2|\le\exp(b_k x)/4$ with

$$
b_k=1/2-c/\log(k/\log k),\qquad c=\text{contourWidth}>0.
$$

The Gaussian ordinate penalty pays for the loss in moving the
classical zero-free rectangle above height $k/\log k$. The uniform
dyadic tolerance is $1/2-c/\log(2X/\log X)$. The separate conditional
result `manyAt_bellotti` uses the published asymptotic zero-free
region of [Bellotti, Theorem 1.3](https://arxiv.org/abs/2306.10680)
at height 4X. Both tolerance exponents tend to one half.
The requested exponent tends to zero. Proving enough successes in
that regime remains an independent arithmetic obligation.

## Cancellation from the external critical-line theorem

For slope $j\ge4$, center $h$ and $w=h/j\ge4$, write $T_j(h)$ for
the full normalized paired zero sum and $L_j(h)$ for the left integral
divided by the scale. Put $a=\exp(-h/4-3w/64)/2$. Then the exact
`twoScaleTrace_identity` reads

$$
Y-\tfrac12=T_j(h)-aT_{2j}(h/2)-L_j(h)+aL_{2j}(h/2)+P+V,
$$

where $P$ is the normalized odd higher-power sum and $V$ the
normalized prime tail beyond $\exp(2h)$. The last four terms together
have magnitude at most $\text{twoScaleCost}\exp(-h/10-9w/400)$.
This estimate is independent of the critical-line assertion.

On the critical line each zero pair contributes a cosine with envelope
$2m_\rho\exp(-w\gamma^2/4)$. For $r\ge0$ with $4r\le\gamma^2$
for every positive ordinate and $10r\le j$, `runReading_gap` gives

$$
|Y-\tfrac12|\le C_r\exp(-rw).
$$

The project's bound $\gamma>1$ permits $r=1/4$ at all these slopes.
Taking $j=k^2$, $h=mk^4$, $w=mk^2$, this proves
$|G-(A-B/2)|\le C_{1/4}\exp(h/2-3w/16)$, uniformly for every
$k\ge2$ and $m\ge1$. Consequently every large window works for
every width at tolerance $1/\log\log X$, with no discarded scales.

The mathematical deduction uses
[openai/math at 0a7d702ba75d](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
for the critical-line input. See the independent
[MIT](https://math.mit.edu/~drew/erh/index.html) and
[Waterloo](https://mrubinst.github.io/openai-erh-lean-check/) checks.
The Lean files here take Mathlib's RiemannHypothesis explicitly.
The external proof uses Lean 4.34.1 and this revision uses 4.33.0-rc2.
The two proofs are composed mathematically. A single local build
including that provider and a prime-only proof are separate tasks.
