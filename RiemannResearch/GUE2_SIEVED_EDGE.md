# Removing the prime edge in the GUE2 problem

**Status.** The prime error tends to zero in total variation, even for
arbitrary shifts. The fixed-width sine law for the remaining trace is open.
None of the estimates in this note requires RH, simplicity or PCC.

## What the bound controls

Use the repository's actual multiset of nontrivial zeros with
$0<\gamma\le T$, counted with multiplicity. At a prime $p$ write

$$
m_T(p)=\Re\left(\sum_{\rho}p^{\rho-1/2}+
                    \frac{T\log p}{2\pi\sqrt p}\right),
\qquad
a_T(p)=\frac{\log p}{T\sqrt p\,(\log T)^2}m_T(p).
$$

The exponential still contains the real part of each zero. Replacing
$p^{\rho-1/2}$ by $p^{i\gamma}$ at this step would lose the signed
horizontal correction.

[SievedSelbergEdge](Analysis/SievedSelbergEdge.lean) proves, for $T$ large,

$$
\sum_{p\le 2T}|a_T(p)|\le
\frac K{\sqrt T}+C\,\frac{1+\log(2\log T)}{2\log T}.
$$

[SievedGUE2](Analysis/SievedGUE2.lean) also proves that for every
$\epsilon>0$, eventually **every** physical shift $h\in\mathbb R$ satisfies

$$
\sum_{p\le 2T}\left|\frac{2(1-\cos(h\log p))}
{\pi T\sqrt p\log p}\,m_T(p)\right|<\epsilon.
$$

Indeed the weight relative to $|a_T(p)|$ is at most
$4(\log T/\log p)^2$. Use the prefix bound $K/\sqrt T$ for
$p\le\sqrt T$ and a factor of at most 16 above that threshold.

## Where the saving enters

Set $u=\log p\ge 1$. The translated Selberg sieve applied at radius
$2^n$ gives an upper bound $170\,2^n u/(n+1)$ on the Mangoldt mass in
the ball, restricted to $1\le k\le 2p$. The factor $1/(n+1)$ comes
from choosing the sieve level at the fourth root of the radius.
On each successive annulus divide the mass by its inner radius.
The innermost nonzero distance is at least one. Thus
[SievedLandauAnnuli](Analysis/SievedLandauAnnuli.lean) obtains

$$
\sum_{\substack{1\le k\le 2p\\ k\ne p}}
\frac{\Lambda(k)}{|p-k|}
\le 1360\,u(1+\log u).
$$

This estimate includes every prime power. On the line $c=1+1/u$,
remove the resonant term $k=p$ exactly. For $p/2\le k\le2p$,
$k\ne p$, the oscillatory kernel has norm at most $2/|u-\log k|$.
Multiplying by $\Lambda(k) k^{-c}$ gives at most
$8\Lambda(k)/|p-k|$. Outside that interval, the kernel is bounded by
4. For $|u-\log k|\le 2u$ use the logarithmic-window mass bound.
Farther out the kernel is bounded by $1/u$, which pays for the
quadratic bound on the entire Dirichlet mass.

[SievedLandauRight](Analysis/SievedLandauRight.lean) and
[SievedPrimeLandau](Analysis/SievedPrimeLandau.lean) keep the horizontal
factor $1/u$ in the rectangle. With $L=\log(T+3)$ the bound before
division by $\sqrt p$ is

$$
O\!\left(p\left[u(1+\log u)+L+L^2/u\right]\right).
$$

For $\sqrt T<p\le 2T$ we have $L\le4u$ and $u\le2\log T$.
Chebyshev's bound on $\sum\Lambda(k)$ now gives the claimed estimate
after summing. For smaller primes the old prefix estimate suffices.

## What remains for the pair law

Let $S$ be the repository's right-continuous zero-count discrepancy,
$P_T(t)=-\sum_{p\le2T}\sin(t\log p)/(\pi\sqrt p)$, and
$h=2\pi r/\log T$. Write $H_T(h)$ for the signed horizontal trace
in [MicroscopicSelbergPrimeTrace](Analysis/MicroscopicSelbergPrimeTrace.lean).
The defect is

$$
F_T(r)=\frac1T\int_0^T|\Delta_h(S-P_T)(t)|^2\,dt+2H_T(h)
-\frac1{\pi^2}\int_1^\infty\frac{1-\cos(2\pi r x)}{x^2}\,dx .
$$

For each fixed $r>0$, the cumulative triangle error equals $F_T(r)+o(1)$.
Uniformity in the arithmetic bound alone gives no uniformity for this
entire comparison. In particular, dropping $H_T$ is unjustified.

The remaining assertion is

$$
\limsup_{T\to\infty}\big(F_T(2r)-\tfrac32F_T(r)\big)\le0
\qquad(r\in\mathbb Q_{>0}).
$$

The equivalence uses the true cumulative triangle and iterates in both
directions. At small widths, the triangle at $2r$ is at least twice
that at $r$, while the factorial sine triangle is $O(r^4)$. At large
widths the increment square is nonnegative and the sine variance
increases by at most one on doubling. These bounds force both signs
of the error to vanish if the displayed assertion holds. Passing
to dyadic blocks keeps distinct labels at the same height. A limit
for strictly positive gaps alone would leave those ties uncontrolled.
