# The wider signed filter on dyadic blocks

Use the definitions in [FMZArcMargin.md](FMZArcMargin.md), at width $19/100$.
Write $S=\mathfrak S(2)$, $a=\operatorname{sinc}^4(19\pi/100)$,
$D=\sum_{j\ge5,\ j\ {\rm odd}}\ell_jg(j)$, and $M_X=J(\mathfrak A^c)/S$.
The signed identity is
$$
 M_X = a b_1-\sum_j\ell_j b_j -(a-D)+o(1).
$$
Here $b_j$ counts gap $2j$ in $(X,2X+2]$, divided by $SX/\log^2 X$.
All sums over competing gaps below use $j=2n+5$.

**Paper estimate.** The upper sieve gives
$$
\liminf M_X \ge -a-\tfrac{17}{7}D > -0.89865.
$$
This improves the earlier $-0.926$ bound. The desired limsup of at least
$-0.7365$ remains open. The proof does not require RH. RH allows transfer
to the masked ordinate readings by the signed-lag estimate in the preceding note.

## Fix the shift before taking the limit

For each fixed $h=2j$, apply the well-factorable linear upper sieve
([Iwaniec as stated in Lichtman, Theorem 2.10](https://arxiv.org/pdf/2109.02851#page=8))
to $p+h$ with $X<p\le2X$ prime. Dropping the upper restriction on $p+h$
only enlarges the count. Every pair being counted starts in this interval.
Omit the primes dividing $h$ from the sieve. At a remaining prime $q$ the
density is $1/(q-1)$, since we test the reduced class $-h$.
The local product is
$$
 V_h(z)\sim e^{-\gamma} Sg(j)/\log z
$$
by Mertens' product formula and the factors at primes dividing $h$.

Choose level $Q=X^{7/12-\epsilon}$ and $z=Q$, so $s=1$ and all prime
partners exceed $z$. The upper sieve main factor is $2e^\gamma$ up to
arbitrarily small sieve error. Use exactly the same upper weights at both
endpoints. [Maynard, Theorem 1.2](https://arxiv.org/pdf/2006.07088#page=3)
allows any level at most the stated power of the endpoint. Its fixed
residue is $-h$. The restriction to moduli coprime to $h$ is built into
the theorem. Subtract the two weighted *remainders*, each
$O_{h,A,\epsilon}(X/\log^A X)$, before applying the upper sieve to the
interval. Subtracting two upper bounds for counts would be invalid.
The weighted main term uses $\pi(2X)-\pi(X)\sim X/\log X$.
Letting the sieve error and then $\epsilon$ tend to zero gives
$\limsup b_j\le(24/7)g(j)$ for each fixed $j$.

## Pass to the signed filter

Set $s_{kn}=\ell_j b_j(2^k)$ and $d_n=\ell_j g(j)$.
For $j\le\log^3 X$, the uniform factor-four estimate from the preceding
note dominates $s_{kn}$ by $5d_n$ eventually. Beyond that cutoff the
trivial prime count gives $b_j\ll\log X\le j^{1/3}$, so
$s_{kn}\ll j^{-5/3}$. Thus a single summable envelope works and
$\sum_n(s_{kn}-24d_n/7)_+\to0$. This step requires no uniform version of
Maynard's fixed-residue theorem. Now discard only the nonnegative twin term
in the signed identity to obtain the stated bound.

## Lean scope

[FMZDyadicArcCost.lean](FMZDyadicArcCost.lean) verifies the dominated
passage, the signed numerical bound given the analytic inputs, and the
following fallback when only cumulative estimates are available.
For cumulative normalized cost $u_k$ counting starts up to $2^k$, the
block cost is at most $2u_{k+1}-u_k$ because the exact multiplier is
$2(k/(k+1))^2$. If $r$ consecutive costs exceed $T$, then
$2^r(T-u_{k+r})\le T-u_k$. The theorem uses $r=9$ and the cumulative
upper estimate to give at least one block with $M_X>-0.899$ in every
sufficiently late group of nine. For this cumulative variant the same
domination follows by summing the uniform dyadic sieve over starts above
$\sqrt X$ (use cutoff $8\log^3 y$ at scale $y$), and bounding the
remaining starts trivially.

The sieve estimates, prime asymptotics and major integral limit are
external paper inputs. The wider arithmetic series bounds are verified
in FMZArcMargin. The exact gap identity isolates the remaining obstacle.
Even perfect cancellation of the error in the major term leaves the
positive quantity $a-D-0.7365$ to be paid in addition to the competing
pair costs. An upper sieve for those costs alone cannot force that surplus.
