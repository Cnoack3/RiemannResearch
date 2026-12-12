# One effective sample size for the reflected prime passage

**12 December 2026.** A single ratio at a prescribed pair of temperatures is enough. This removes the need to search the integer grid in [the variance argument](REFLECTED_PASSAGE_TILT.md). The price is a tilt growing faster than the logarithm of the zero count. No distributional limit is used.

For each of the $N=N(T)$ positive-height zero occurrences through $T$, write $d_i$ for its reflected reading with either row order and any row schedule tending to infinity. Alternatively use $d_i=|\beta_i-1/2|$. Write $D=\sup_i |\beta_i-1/2|$ over all heights. The only properties used are $0\le d_i\le|\beta_i-1/2|$ and pointwise convergence to that upper bound for every fixed occurrence. Let $t/\log N\to\infty$, for example $t=(\log N)^2$. Set

$$
 Z(t)=\sum_i e^{td_i},\qquad p_i=e^{td_i}/Z(t),\qquad
 Q_T=N\sum_i p_i^2=\frac{N Z(2t)}{Z(t)^2}.
$$

Then $1\le Q_T\le N$. The effective sample size is $N/Q_T$. Multiplying all weights by the same positive number leaves $Q_T$ unchanged. Equivalently, $Q_T/N$ is the probability that two independent tilted samples have the same occurrence label. Two labels at a common ordinate still count separately.

## A constant threshold

Cauchy–Schwarz gives
$$
 \left(\sum_i p_i d_i\right)^2
 \le Q_T\frac{\sum_i d_i^2}{N}.
$$
The left side tends to $D^2$ by the entropy bound, while the unweighted second moment tends to zero by Ingham. On RH all weights are equal. Hence RH holds exactly when $Q_T\le2$ for arbitrarily large $T$. Any constant at least one works. The arithmetic task is to prove the inequality for the reflected readings.

## How much loss can be tolerated?

The following rate argument is analytic. Put $q(x)=4x/(3-2x)$. Then
$$
 \boxed{\quad q(D)\le\liminf_{T\to\infty}\frac{\log Q_T}{\log T}\le1.\quad}
$$
The upper bound follows from $N\asymp T\log T$. Suppose $0<x<y<D$. A fixed occurrence eventually has $d_i\ge y$, so the total tilted mass of $d_i\le x$ is at most $N e^{-t(y-x)}=o(1)$. On $A=\{i:d_i>x\}$ the Ingham count from [the profile](TiltDensityProfile.md) gives $|A|/N\ll (\log T)^2 T^{-q(x)}$. Thus
$$
 (1-o(1))^2\le \left(\sum_{i\in A}p_i\right)^2\le \frac{|A|}{N}Q_T .
$$
Take the lower limit first, then let $x$ increase to $D$. For $D=0$ use $Q_T\ge1$ directly. The argument does not require a zero attaining $D$.

Consequently a bound $Q_T\le T^{r+o(1)}$ on an unbounded sequence yields
$$
 D\le\frac{3r}{4+2r}.
$$
In particular it is enough to retain $N T^{-o(1)}$ effective samples on that sequence. The estimate is one-way for positive $r$. No assertion of equality for a general strip is needed. Any stronger fixed-abscissa density bound in the linked profile can replace $q(x)$ at that $x$.

## What to attempt

Estimate $Z(2t)$ relative to $Z(t)^2/N$, preserving their common weights. An upper bound for the numerator by itself discards this normalization. A usual Tracy–Widom limit controls unweighted distribution functions, which can change by at most $2/N$ after changing two labels. It does not give the relative estimate. A fixed exceptional label can still dominate both partition sums.
