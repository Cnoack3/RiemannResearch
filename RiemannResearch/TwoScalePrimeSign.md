# A prime inequality at two scales, with just one limiting parameter

**12 December 2026.** The following is a reduction of RH. The sign of the determinant is open. The finite algebra and transfer are separated from the analytic comparison so one can see exactly where information about primes is needed.

## The arithmetic problem

For $k,m\ge1$ put $n=mk^4$, $a=mk^2$ and
$$
 P_m=\frac1{\sqrt{\pi a}}\sum_{p\le e^{2n}}\log p\ e^{-(\log p-n)^2/a},
 \qquad E_m=e^{n+a/4},\qquad R_m=e^{n/2+a/16}.
$$

Each sum is over primes and the index $k$ is suppressed. The test is

$$
 \boxed{\quad P_m^2+P_{2m}\ \le\ 2E_m P_m\qquad(1\le m\le k^4).\quad}
$$

**Theorem.** RH holds if and only if arbitrarily large integer $k$ pass the whole test. On RH all sufficiently large $k$ pass strictly. Otherwise every sufficiently large $k$ fails.

The same sign can be tested at just **one pair** of scales using [two successive limits](FourPrimeReadings.md). The present proof has a single limit and permits any sparse sequence of block indices.

## Where the sign comes from

Define $B_m=(E_m-P_m)/R_m$. The identities $E_{2m}=E_m^2$ and $R_{2m}=R_m^2$ give

$$
 B_{2m}-B_m^2=\frac{2E_mP_m-P_m^2-P_{2m}}{R_m^2}.
$$

The pole cancels exactly. The [Gaussian contour calculation](HeatPrimeTest.md) gives, uniformly for $1\le m\le2k^4$,

$$
 B_m=U_m+\frac12+o(1),\qquad
 U_m=2\Re\sum_{0<\gamma\le2k} z_\rho^m,\qquad
 z_\rho=\exp\!\left(k^4(\rho-\tfrac12)+\tfrac{k^2}4(\rho^2-\tfrac14)\right).
$$

The longer range of $m$ needs no new contour estimate. In section 3 of that calculation the remainder bounds are uniform for **all** $n\ge j$ with $j=k^2$. The square term $1/2$ is essential. On RH $|z_\rho|\le e^{-k^2/4}$ since $\gamma>1$, so $B_m=1/2+o(1)$ uniformly. The determinant divided by $R_m^2$ tends to $1/4$.

## A conjugate pair without selecting an orbit

Suppose RH fails. Reflection gives a fixed right-hand zero. Its atom grows faster than any power of $k$. Let $N=N(2k)$ count copies at positive ordinates and $R=\max |z_\rho|$. Thus $R>100(N+1)$ eventually. Label the atoms and their conjugates by $w_1,\ldots,w_{2N}$. No condition on coincidences of their phases is needed. Then

$$
 U_m^2-U_{2m}=\sum_{a\ne b}(w_a w_b)^m .
$$

The subtraction removes the diagonal, including one diagonal entry for each copy. Conjugate partners are different labels. At least one surviving product is exactly $R^2$, even if both factors happen to be real.

One can halve the number of products. Take $z_i z_j$ for every ordered pair, replacing $i=j$ by a zero, and $z_i\overline{z_j}$ for every ordered pair, including $i=j$. Call these $2N^2$ numbers $v_\ell$. The difference is $2\Re\sum_\ell v_\ell^m$. The disk lemma applied to $v_\ell/R^2$ gives some $1\le m\le16N^2$ with
$$
 U_m^2-U_{2m}>\tfrac12 R^{2m}.
$$
If $|B_r-U_r|\le1$ at the two indices, then
$$
 B_m^2-B_{2m}\ge U_m^2-U_{2m}-4NR^m-1>0 .
$$

Eventually $8N\le k^2$, so $16N^2\le k^4$ and this violates the required sign. There is no selected zero with maximal real part, no uniform isolation assumption and no passage from a statement about typical zeros to one about all zeros.

## A shorter paper test by retaining only the exceptional copies

The upper endpoint $k^4$ can in fact be lowered to
$$
 \left\lfloor 2k\exp(-\sqrt{\log(2k)})\right\rfloor^2.
$$
If $D=\sup|\beta-1/2|>0$, restrict the positive-ordinate list to $\beta>1/2+D/2$. The maximum scaled exponent $k^{-4}\log R$ tends to $D$ and the omitted exponents are at most $D/2+3/(16k^2)$. Every omitted normalized atom therefore costs at most $\exp(-Dk^4/4)$ for all large $k$. Its products also satisfy this estimate, and $2N^2$ times this bound tends to zero. Apply the same disk test on the retained products to get the preceding lower bound with $1/2$ replaced by $1/4$. Reflection and the [short Ingham horizon](Analysis/NegativeRectangleHorizon.lean) put eight times the retained count below the displayed unsquared length. The proof on RH is unchanged.

## What would finish the argument

The exact target is a lower bound on $2E_mP_m-P_m^2-P_{2m}$. The Gaussian weights at the two scales compose under convolution on the logarithmic axis. This alone supplies no determinant sign for the centered observations. The positive-measure example in the [two-limit argument](FourPrimeReadings.md) exhibits the obstruction. A proof needs an estimate specific to the weighted primes. Neither the contour identity nor the disk lemma provides that estimate.

## The comparison in Lean

[ConjugatePowerDefect](Analysis/ConjugatePowerDefect.lean) proves the product identity and the quadratic horizon. [TwoScalePrimeSign](Analysis/TwoScalePrimeSign.lean) proves the zero-side equivalence for $2\operatorname{trace}+1/2$ unconditionally. Its transfer to primes uses the estimate
$$
 |B_m-U_m-1/2|\le 1/16
$$
eventually throughout $1\le m\le 2k^4$. The provider `prime_squareComparison` in [HeatMovingCenter](Analysis/HeatMovingCenter.lean) supplies this estimate by a uniform limit over all positive powers. The sharper `logPrimeSign_four_iff_RH` there gives the arithmetic criterion for the prescribed logarithmic horizon. On the line this puts all the readings in $[2/5,3/5]$ eventually, since the undoubled trace has modulus at most $1/64$. Off the line the weaker unit error suffices.

For a sharper finite statement, the [linear horizon proof](ShortDeterminantHorizon.md) reduces the test to $1\le 2m\le k^2$ and gives the exact logarithmic growth of the positive part of the defect. This step no longer needs the Ingham compression. The new [short transfer](Analysis/ShortHeatDeterminant.lean) uses the original comparison for sufficiency. See also the [sparse test](SparseHeat.md) for the analytic combination of the linear bound and Ingham.
