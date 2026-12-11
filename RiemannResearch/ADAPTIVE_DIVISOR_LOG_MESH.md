# An adaptive divisor-log mesh on the running LCM

**Status.** This is a mathematical argument for the mesh in §1 of the running-LCM Palm-limit note. The Lean source accompanying it treats the smaller-period reserve and the logarithmic finite differences. A full Lean formalization would still need the uniform sieve, the coarse prefix, and the adaptive induction. The analytic lower bound and the two arithmetic Palm obligations are separate questions.

## Statement

Let $D=\operatorname{lcm}(1,\ldots,M)$ and $L=\log D$. For every fixed $B>0$ and $0<\eta<1/2$, for all sufficiently large $M$, every $a\in[\eta L,(1-\eta)L]$ admits a divisor $d\mid D$ with
$$
             0\le a-\log d\le M^{-B}.
$$

## A single reserve for all the small corrections

Set $m=\lfloor M^{1/8}\rfloor$ and $U=\operatorname{lcm}(1,\ldots,m)$. We have $U^2\mid D$. Indeed $ab\mid D$ for every $a,b\le m$, since $ab\le M$. Taking the LCM over $b$ gives $aU\mid D$. Taking the LCM over $a$ now gives the claim.

Write $W=D/U^2$. Any divisor $c\mid W$ gives a starting point $cU$. If $u,v\mid U$, then $d=c(U/v)u\mid D$ and
$$
                 \log d=\log(cU)+\log(u/v).
$$
Thus the small-factor ratios can be chosen after the residual has been seen. Their denominators do not change the initial logarithm.

For the following size estimates one can use $L\ge M\log 2-\log(M+1)$. Every $\binom{M}{k}$ divides $D$, since the contribution of each power of $p$ in Legendre's formula is at most one. The largest of these binomial coefficients is at least $2^M/(M+1)$. In particular $\log U\le m\log m=o(L)$.

## A sieve for finitely many earlier factors

Fix $C,b,\epsilon>0$. Suppose the primes of $Q\le M^C$ forbid at most $b$ residue classes each, and at least one class is allowed at each prime. All sufficiently large $M$ have an admissible integer in every interval of length at least $M^\epsilon$, uniformly in the intervals and the forbidden classes.

To see this, write $s=\omega(Q)$. For every $v>1$ and every $\theta>0$, separate primes below a constant $K=K(C,v,\theta)$. The remaining primes number at most $C\log M/\log K$, so $v^s=O(M^\theta)$. Full inclusion–exclusion and the Chinese remainder theorem give the admissible count in a length-$X$ interval as
$$
 X\prod_{p\mid Q}(1-b_p/p)+O\!\left(\prod_{p\mid Q}(1+b_p)\right).
$$
The error is at most $O((b+1)^s)$. The density is at least $c_b 2^{-s}$, since $1-b_p/p\ge1/2$ above $2b$ and there are only finitely many smaller primes. Take $\theta<\epsilon/3$ to get a strictly positive count.

## Coarse approximation

Factor $W$ into primes with multiplicity. Each prime is at most $M$. Include a prefix until the residual $R=a-\log(cU)$ first reaches $2\log M$ or falls below it. Since $\log U=o(L)$, the residual begins above this level and eventually falls below it. Each decrement is at most $\log M$, hence $R\in[\log M,2\log M]$.

Put $z=e^{R/32}\in[M^{1/32},M^{1/16}]$ and $\delta=1/512$. Choose 32 pairwise coprime positive integers in $[z(1-M^{-\delta}),z]$ by applying the sieve successively. Its interval has length at least $M^{1/32-\delta}$, while the product of the previous integers is at most $M^2$. All selected integers are at most $m$ for large $M$. Their product contributes to $u$. The remaining shortfall $e\ge0$ is at most $-32\log(1-M^{-\delta})\le64M^{-\delta}$.

## Adaptive logarithmic corrections

Stop when $e\le M^{-B}$. Otherwise put $\beta=-\log(e)/\log M$, so $\delta/2\le\beta<B$ for large $M$. Set $r=\lceil16\beta\rceil$. Thus $1\le r\le\lceil16B\rceil$ and
$$
         1/2048 \le \beta/r\le 1/16.
$$
For the lower bound use $\beta/r\ge\beta/(16\beta+1)$ and $\beta\ge1/1024$.

Let $H$ be the product of primes at most $2^r$. Split the $2^r$ integers $n+Hj$, $0\le j<2^r$, into the even and odd binary digit-sum groups. The absolute difference $g_r(n)$ of the logarithms of the two products equals the magnitude of the iterated finite difference of log with steps $H,2H,\ldots,2^{r-1}H$. Repeated application of the ordinary mean value theorem gives
$$
  g_r(n)=C_r/y^r,\qquad
  C_r=(r-1)!\,H^r2^{r(r-1)/2},\qquad n\le y\le n+H(2^r-1).
$$
Indeed one difference is its step times the derivative at an interior point. Differentiation commutes with the remaining finite differences. Iterate, tracking the sum of the steps. The absolute value of the $r$-th derivative of log is $(r-1)!/y^r$.

Set $t=(C_r/e)^{1/r}$ and $\kappa=1/8192$. Select $n=1+Hk$ in the interval $[t,t(1+M^{-\kappa})]$. Because $r,H$ range over a fixed finite set, $t\gg_B M^{1/2048}$, $t\ll_B M^{1/16}$, and the interval in $k$ has length exceeding a fixed positive power of $M$. For each prime of any earlier factor outside $H$, forbid the at most $2^r<p$ classes where some $n+Hj$ vanishes. Primes in $H$ are already avoided by the congruence. The sieve supplies $k$ provided the previous factors have product bounded by a fixed power of $M$.

All the new integers are at most $m$ for large $M$. They are mutually coprime because a common prime would divide $H(j-j')$, hence would divide $H$. They are also coprime to the earlier integers. Multiply the cumulative numerator by the larger group's product and the cumulative denominator by the smaller group's product. We have
$$
  0\le e-g_r(n)\le e\left[1-(1+2M^{-\kappa})^{-r}\right]
         \le 2r\,M^{-\kappa}e\le M^{-\kappa/2}e
$$
for large $M$, since $H(2^r-1)/t\le M^{-\kappa}$. The last inequality holds uniformly for $r\le\lceil16B\rceil$.

To justify uniform sieve application, fix $K=\lceil 2B/\kappa\rceil+1$ before doing any choices. At most $K$ successful corrections suffice because each decreases the positive shortfall by a factor of at most $M^{-\kappa/2}$. At every one of the first $K$ steps there are at most $32+K2^{\lceil16B\rceil}$ earlier integers, all at most $m$. Their product is at most $M^{C_B}$ for a fixed $C_B$. The sieve therefore applies with constants independent of the current residual and of the earlier choices.

At the stopping step the cumulative numerator and denominator each divide $U$, since the factors within each are pairwise coprime integers at most $m$. The starting-point identity gives the required divisor of $D$.
