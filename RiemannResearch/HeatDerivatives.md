# One Gaussian center and a prime-only derivative test

**Paper theorem, 12 December 2026.** A second-order differential operator removes both the pole contribution and any central-zero contribution. The resulting statistic uses a single list of primes at one logarithmic center. Its growth recovers the supremum of the horizontal displacements. Bounding it unconditionally remains open.

## The finite test

Take $F=\zeta$ or $F=L(\cdot,\chi)$ for a fixed primitive nonprincipal Dirichlet character $\chi$. Define $c_F(m)=1$ for zeta and $c_F(m)=\Re\chi(m)$ for the character, so $c_F(p^\ell)=\Re(\chi(p)^\ell)$ in the latter case. For an integer $j\ge4$ put

$$
 H=j^2,\qquad a=\tfrac12+\frac1{16j},\qquad
 c=\tfrac12+\frac3{16j},\qquad K=\left\lceil\sqrt j(\log j)^2\right\rceil .
$$
The logarithmic center $n$ varies analytically near $H$, with the prime cutoff **fixed throughout differentiation**. Define

$$
 \begin{aligned}
 G(n,y)&=\sqrt{\frac j{\pi n}}\exp\left(-\frac{jy^2}n+2jy-(j+a)n\right),\\
 A(n)&=\sum_{p\le e^{2H}}c_F(p)(\log p)\,G(n,\log p),\\
 T(n)&=A''(n)-cA'(n),\\
 \mathcal E_j&=\sum_{r=0}^{K-1}\left|\frac{T^{(r)}(H)}{r!}\right|^2 .
 \end{aligned}
$$
Here $G=e^{-an}\sqrt{j/(\pi n)}e^{-j(y-n)^2/n}$ with the positive branch at $H$. No evaluations at shifted centers are required. For example, the Taylor coefficients of each weight follow recursively from

$$
 n^2\partial_n G=(jy^2-n/2-(j+a)n^2)G .
$$
If $D=\sup_\rho|\Re\rho-1/2|$ over the nontrivial zeros of the individual function, then

$$
 \boxed{\displaystyle\lim_{j\to\infty}\frac{\log(1+\mathcal E_j)}{2H}=D.}
$$
Under criticality $\mathcal E_j=O_F(1/j)$. Consequently **$\mathcal E_j\le1$ for arbitrarily large integers $j$ is equivalent to criticality**, with the same threshold for zeta and each fixed character. No uniformity in the conductor is asserted.

## Analytic input on a complex disk

Use the signed multiset $\mathcal Z$ of all nontrivial zeros, repeated with multiplicity. In the character case take the disjoint union for $\chi,\bar\chi$ and put $b_F=1/2$, otherwise $b_F=1$. Write $\delta_F=1$ for zeta and zero otherwise. Reflection and conjugation give $D=\sup_{\mathcal Z}(\beta-1/2)$ for $\rho=\beta+i\gamma$. Set

$$
 \lambda_\rho=\rho-\tfrac12+\frac{\rho^2-1/4}{4j},\qquad
 \mathcal C=\{\rho\in\mathcal Z:|\gamma|\le2\sqrt j\}.
$$
We claim, uniformly on $|n-H|\le R=\sqrt j$,

$$
 B(n):=\delta_F e^{cn}-A(n)
 =b_F\sum_{\rho\in\mathcal C}e^{n\lambda_\rho}+E(n),
 \qquad |E(n)|\ll_F1
$$
with $E$ holomorphic near this disk. Here are the details.

* The transform $\int_{\mathbb R}G(n,y)e^{sy}\,dy$ is $e^{n(s+s^2/(4j)-a)}$ by completing the square and analytic continuation to $\Re n>0$. Integrate against $-F'/F$ with $ds/(2\pi i)$ on $\Re s=2$, averaging the negative logarithmic derivatives of the character pair when applicable. Absolute convergence and inversion give the full sum over prime powers with weights $\Lambda(r)c_F(r)$. Shift to $\Re s=-1/2$. The pole contributes $\delta_F e^{cn}$, the nontrivial zeros contribute $-b_F e^{n\lambda_\rho}$ per copy, and a trivial zero at 0 for an even primitive nonprincipal character contributes $-e^{-an}$. Thus in $B$ the zero terms enter positively, the new contour integral negatively and the omitted prime and higher-power terms additively.
* Write $n=u+iv$, so $u\sim H$ and $|v|\le R$. The real part of the exponent at $s=\sigma+it$ is
  $u(\sigma-a+(\sigma^2-t^2)/(4j))-vt(1+\sigma/(2j))$.
  The local count $O_F(\log(2+|t|))$ per unit interval and the completed logarithmic derivative give horizontal heights tending to infinity with $F'/F=O_F(\log^2(2+|t|))$ across this strip. Indeed, delete intervals of radius a small constant times $1/\log(2+|t|)$ around nearby ordinates, and subtract the product formula at $2+it$ to sum the distant terms by inverse squares. The Gaussian kills those edges. On the left edge the functional equation gives $O_F(\log(2+|t|))$ for the logarithmic derivative, and the exponent is at most $-u-ut^2/(8j)+O(jv^2/u)$ with $jv^2/u=O(1)$. For $|\gamma|>2\sqrt j$ one has $\Re\lambda_\rho\le-1/4-\gamma^2/(64j)$. The term $|v\Im\lambda_\rho|$ is at most $u\gamma^2/(128j)$ there for large $j$. Hence the omitted zeros together cost $O_F(e^{-u/4})$.
* To return from all powers to the finite prime sum put $U=|n|^2/u$. The exact identity
  $|G(n,y)|=(U/|n|)^{1/2} e^{(j+a)(U-u)}G(U,y)$
  costs a bounded factor since $U-u=v^2/u=O(1/j)$. For $y>2H\ge1.9U$, the decreasing function $2y-j(y-U)^2/U$ is at most $(3.8-0.81j)U$. Thus the omitted prime tail is negligible by $\sum_p(\log p)/p^2<\infty$. Powers $p^\ell$ with $\ell\ge3$ cost $O(e^{-U/10})$ by maximizing $e^{2y/5}G(U,y)$ and summing $(\log p)p^{-2\ell/5}$.
* For squares, Chebyshev's bound gives $\sum_{h\le2\log p<h+1}\log p\ll e^{h/2}$. Also
  $e^{y/2}G(U,y)=\sqrt{j/(\pi U)}\exp(-j(y-U-U/(4j))^2/U)$.
  The sum of the suprema of this last Gaussian over unit bins is $O(1)$ because $U/j\ge1$. This bounds the entire square contribution, also for character weights of modulus at most one.

This proves the claim. Holomorphy also follows directly by defining $E$ as the difference of the two finite expressions.

## Filtering and the upper estimate

With $\partial=d/dn$, we have $T=\partial(c-\partial)B$. Thus the trace weights become $w_\rho=\lambda_\rho(c-\lambda_\rho)$. A central zero has $w_\rho=0$. For any function holomorphic near this disk and bounded by $C$ on it, Cauchy's estimates bound the coefficient of $(n-H)^r$ after filtering by

$$
 C\left((r+1)(r+2)R^{-r-2}+c(r+1)R^{-r-1}\right).
$$
The sum of squares of these bounds over all $r\ge0$ is $O(C^2/j)$. This controls the error. Under criticality it controls the full reading too, since then
$\Re(n\lambda_\rho)\le-u\gamma^2/(8j)+O(jv^2/u)$
and the unit-interval count gives a uniformly bounded unfiltered trace, including central copies.

Let $d_j=\max_{\mathcal C}\Re\lambda_\rho$ for large $j$. Every fixed zero is eventually included and $d_j\le D+3/(16j)$, so $d_j\to D$. We have $N=|\mathcal C|=O_F(\sqrt j\log j)$ and $|\lambda_\rho|=O(\sqrt j)$ there. Each filtered trace coefficient has modulus at most $O_F(Nj)e^{Hd_j+O(\sqrt j)}$ by $|\lambda_\rho|^r/r!\le e^{|\lambda_\rho|}$. This proves the upper limit.

## The lower estimate without a spacing hypothesis

Suppose $D>0$. Order the losses $H(d_j-\Re\lambda_\rho)$ in $[0,P]$ for $P=j^{3/2}$, adjoining the endpoints. Among consecutive entries there is a gap $(v,v+\Delta)$ of length $\Delta\ge P/(N+1)$. Keep the $k$ copies with loss at most $v$, including a leader. Put $\sigma=d_j-v/H$, so $\sigma\to D$ and $k\le N\le K$ eventually. On retained copies $\Re\lambda_\rho\ge\sigma$, and on all others $\Re\lambda_\rho\le\sigma-\Delta/H$.

Write $\lambda_i$ for the retained exponents and $w_i=\lambda_i(c-\lambda_i)$. Their real parts as weights have a uniform positive lower bound for large $j$, since

$$
 \Re w_i=(\Re\lambda_i)(c-\Re\lambda_i)+(\Im\lambda_i)^2,
 \qquad c-\Re\lambda_i=1-\beta_i+\frac{1-\beta_i^2+\gamma_i^2}{4j}>0 .
$$
Indeed $\Re\lambda_i\ge D/2$ eventually, and $|\Im\lambda_i|\ge|\gamma_i|$. For the finitely many copies with $|\gamma_i|<1$ use $1-\beta_i>0$ individually. This also handles a real off-line character zero.

Let $V(n)=\sum_{i=1}^k w_i e^{n\lambda_i}$, $x_i=\lambda_i-\sigma$, and

$$
 Y(s)=e^{-\sigma(H-s)}V(H-s),\qquad
 Y_\ell=\prod_{i=1}^{\ell}(\partial_s+x_i)Y,\quad Y_0=Y .
$$
We have $Y_k=0$. Since $\Re x_i\ge0$, integrating each equation
$Y_\ell'+x_{\ell+1}Y_\ell=Y_{\ell+1}$ forward gives
$|Y_\ell(s)|\le |Y_\ell(0)|+\int_0^s|Y_{\ell+1}(t)|dt$ for $s\ge0$. Iteration yields

$$
 k\,c_F^*\le\left|\sum_i w_i\right|=|Y(H)|
 \le\sum_{\ell<k}\frac{H^\ell}{\ell!}|Y_\ell(0)|
$$
for some $c_F^*>0$. Put $M=\max_{r<k}|V^{(r)}(H)/r!|$. The identity
$Y_\ell(0)=e^{-H\sigma}[\prod_{i\le\ell}(\lambda_i-\partial_n)V](H)$
gives $|Y_\ell(0)|\le e^{-H\sigma}(1+\max_i|\lambda_i|)^\ell\ell! M$. It follows that

$$
 M\ge \exp(H\sigma-O_F(k\log j)).
$$
At the detecting index $r<k$, the other truncated copies together contribute at most $\exp(H\sigma-\Delta+O_F(N\log j))$. This is negligible since $\Delta/(N\log j)\to\infty$. The bounded analytic remainder after filtering is negligible too. Restoring $b_F>0$ proves $\log(1+\mathcal E_j)/(2H)\ge\sigma-o(1)$, as required.

## Comparison and scope

[The heat test](HeatPrimeTest.md) uses multiple centers and one-sided signs. [The short-list tests](FourPrimeReadings.md) give a two-scale determinant and a consecutive-center recurrence. Here the analogous recurrence is a differential equation. All coefficients use one fixed prime cutoff. The differential filter removes an explicit main-term subtraction, but severe cancellation can still occur within the signed prime weights. A finite numerical check supplies no cofinal estimate.

The contour inputs are the classical fixed-function local counts, completed-product estimates and functional equations described in Titchmarsh, *The Theory of the Riemann Zeta-Function*, chapter IX, and Davenport, *Multiplicative Number Theory*, third edition, chapters 12 and 15–16. This argument has no external zero-density or spacing assumption and is a paper proof.
