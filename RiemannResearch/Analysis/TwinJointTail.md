# Exact joint Gram maximization on every ordinate tail

This note develops the inverse Mellin–Fourier argument for the logarithmic
envelope of [the corrected surplus](TwinDivisorSurplus.lean). All the
positive-ordinate statements below are independent of RH and GRH. They
remain valid under both hypotheses. The infinitude of twin primes remains
open in this argument.

## What rigidity gives

Let $I_X=(X,2X]\cap\mathbb N$. For $H\in\mathbb R$ allow any finite real
linear combination $z$ of the real and imaginary parts of

$$
n^{-i\gamma}=\exp(-i\gamma\log n),\qquad
\gamma>0,\quad \gamma>H,\quad \zeta(\beta+i\gamma)=0
$$

at nontrivial zeros. Write $V_H$ for this family of columns. We impose
no norm or cardinality constraint on an interpolant.

**Tail interpolation.** For every $H$ the restrictions of $V_H$ to $I_X$
fill the entire real vector space on $I_X$. The height floor can depend
arbitrarily on $X$. This statement has the quantifier order
$\forall X,H,f\ \exists z$. No single column is being fixed across all
the blocks.

Here is the proof in [OrdinateTailInterpolation.lean](OrdinateTailInterpolation.lean).
By the repository's distinct-ordinate count, the number of distinct
positive ordinates through $T$ eventually exceeds $BT$ for every fixed
$B$. Removing those through $H$ discards only a fixed finite number.
The Jensen bound in [OrdinateFourierRigidity](OrdinateFourierRigidity.lean)
therefore gives uniqueness for entire functions of exponential type
vanishing on the remaining ordinates.

For finitely many different real nodes $x_i$, suppose a linear functional
with real coefficients $a_i$ annihilates both columns at every allowed
height. Then $\sum_i a_i e^{-i\gamma x_i}=0$ there. Apply Fourier uniqueness
to the density $a_i$ on the finite measure $\sum_i\delta_{x_i}$. This forces
every $a_i=0$. Linear separation now gives the full span. Take $x_i=\log n_i$.

## The exact maximum

Put $a(n)=1_{\{n\ \mathrm{prime}\}}\log n$ and
$b(n)=1_{\{n+2\ \mathrm{prime}\}}\log(n+2)$. A start at the right edge
is allowed even if its companion falls outside $I_X$. Use the unnormalized
inner product on $I_X$. For every $z$ the [joint identity](TwinJointGram.lean)
is

$$
G_X(z)=2\langle z,a+b\rangle-\|z\|^2-\|a\|^2-\|b\|^2
      =2\langle a,b\rangle-\|z-a-b\|^2 .
$$

By tail interpolation $z=a+b$ can be attained on the entire block.
At every $X$ for which the divisor cutoff is at most $X+1$, we have

$$
\boxed{\max_{z\in V_H}G_X(z)=2S(X)}
$$

with both the signed short-divisor error and the higher-power leakage
subtracted in $S$. See `max_corrected` in [TwinJointTail.lean](TwinJointTail.lean).
In particular, the maximum is attained even when the block is empty of
twins. Then it equals zero.

The theorem `envelope_max_zero` shows that if an eventual bound
$S(X)\le C\log X$ holds, then on every sufficiently late block the
maximum equals zero simultaneously for all $H$. Indeed a single pair
would give $S(X)\ge\log^2 X$. There is no contradiction between perfect
interpolation and eventual zero maximum.

## Reading both rows directly from zeros

Write $W_X(n)=1-\mathrm{band}(X,n)$ with the localized zero sum in
[PrimorialProjection](PrimorialProjection.lean). It comes with
$|W_X(n)-\Lambda(n)|\le C/X$ on $X<n\le2X+2$, retaining multiplicities.
Put

$$
A_X(n)=\log n\,1_{\{W_X(n)>(3/4)\log n\}}.
$$

At a prime the Mangoldt value is $\log n$. At a nonprime it is at most
$\tfrac12\log n$, including at every proper prime power. The uniform error
eventually lies inside the decision margin. Thus the two channels
$A_X(n),A_X(n+2)$ equal $a(n),b(n)$ throughout the block.

Define $D_X(n)=A_X(n)+A_X(n+2)$. By `gain_exact` and `band_max` in
[TwinJointBand.lean](TwinJointBand.lean), for all sufficiently large $X$,

$$
\sum_{n\in I_X}\big(D_X(n)^2-A_X(n)^2-A_X(n+2)^2\big)
=2S(X)=\max_{z\in V_H}G_X(z).
$$

The left side uses no primality predicate. The strict positivity of this
specific zero-band expression on arbitrarily large blocks would suffice
by `gain_iff_twins`. The ability to reconstruct the two inputs does not
itself imply the strict positivity of their overlap.

## A quantitative restriction on successful columns

Write $z=\sum_j c_j f_j$ in the real and imaginary component convention
above and put $B(z;c)=\sum_j |c_j|\gamma_j$. This depends on the chosen
representation. For $m,n\in I_X$,

$$
|z(n)-z(m)|\le B(z;c)|\log n-\log m|
\le B(z;c)|n-m|/X.
$$

**Strict frequency bound.** If $X\ge6$ and $B(z;c)\le X\log X/7$, then
$G_X(z)<0$. Thus every fixed finite combination eventually fails the
joint test. The threshold is a necessary cost for this convention and
is not claimed optimal. The proof has three steps.

1. A twin start $n$ is $5\bmod 6$. Assign the two even sites $n+1$ and
   $n-1$, replacing $n-1$ by $n+3$ when $n=X+1$. These triples are
   disjoint and stay inside $I_X$. Both masks vanish on the two even sites.
   See [TwinJointNeighbours](TwinJointNeighbours.lean).
2. Put $u=\log n$, $v=\log(n+2)$ and $t=(u+v)/2$. Let $x,y,w$ be the
   column values at the start and the two assigned sites. Under the cost
   bound, $x-y\le t/7$ and $x-w\le3t/7$. The exact identity is

$$
\begin{aligned}
(x-2t)^2+y^2+w^2-2t^2
&=(x-6t/7)^2+(y-5t/7)^2+(w-3t/7)^2\\
&\quad +(10t/7)(t/7-x+y)+(6t/7)(3t/7-x+w).
\end{aligned}
$$

   Hence the triple contributes at least $2uv+(u-v)^2/2$ to the squared
   reconstruction error. Summing gives

$$
G_X(z)\le-\tfrac12\sum_{\substack{n\in I_X\\n,n+2\ \mathrm{prime}}}
(\log n-\log(n+2))^2 .
$$

   The inequality is strict against zero as soon as one pair is present.
   See [TwinJointVariation](TwinJointVariation.lean) and
   [TwinJointFrequency](TwinJointFrequency.lean).

3. On a block with no pairs, equality at zero would require exact
   reconstruction. By Bertrand's theorem a prime $p$ lies in $I_X$.
   Its even successor is also in the block. The required change is at
   least $\log X$, so exact fitting costs at least $X\log X$.
   This proves strict negativity also on empty blocks. See
   [TwinJointStrict](TwinJointStrict.lean).

## Remaining arithmetic problem

A growing family of coefficient budgets is necessary for a positive
witness. A large budget alone guarantees no sign. To exclude the
logarithmic envelope one still needs a proof that the zero-band gain is
positive at arbitrarily large $X$, or another independent lower bound
which implies this. The above theorems give no independence result about
the logical consequences of RH and GRH.
