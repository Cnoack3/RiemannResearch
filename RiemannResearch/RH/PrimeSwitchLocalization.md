# Localization of both switching times

## 1. The common-clock theorem

The two switches in the three-block prime model concentrate on the physical scale $2n^{-1/3}$. The estimate below controls **every** maximizing path, including ties, simultaneously for all endpoint pairs in a compact set. It also controls paths with a small score deficit.

**Experiment.** Fix $d_1,d_2,d_3>0$, put $s_i=d_1+\cdots+d_i$, $D=s_3$, and take

$$
 n=\lfloor(\log\log T)^{1/5}\rfloor,\quad m=n^3,\quad
 N_i=\lfloor nd_i\rfloor,\quad k_i=\sum_{j\le i}N_j,\quad N=k_3.
$$

Sample a zero occurrence $\beta+i\gamma$ uniformly from $0<\gamma\le T$, with analytic multiplicity. On a fixed clock $[-1,W-1]$ with integer $W>D+1$, give each of the $N$ rows $Wm$ cells of width $1/m$. Assign the first $P=WmN$ primes bijectively to the cells in advance. A cell with prime $p$ has increment

$$
 \sqrt{2/m}\,\cos(\gamma\log p)\,a_i(p),\qquad
 (a_1,a_2,a_3)=(\cosh(z\log p),1,e^{z\log p}),\quad z=\beta-\tfrac12 .
$$

Interpolate linearly. The workspace assumes RH, so $z=0$. Section 4 also gives the estimate with the marks retained. For unit durations take $W=5$, recovering the $15nm$ cells in the [three-block model](ThreeBlockPrimePassage.md).

**Paths.** Write $\tau=2n^{-1/3}$. A path $t_0\le\cdots\le t_N$ runs from $t_0=\tau x$ to $t_N=D+\tau y$. Write $S(t)=\sum_{j=1}^N[w_j(t_j)-w_j(t_{j-1})]$ and $F(a,b)=\max S(t)$ over paths from $a$ to $b$. Compactness gives attainment. Define

$$
 U_i(t)=\frac{t_{k_i}-s_i}{\tau}\quad(i=1,2),\qquad
 \Delta(t)=n^{1/6}\{F(t_0,t_N)-S(t)\}.
$$

**Theorem.** For each fixed $M\ge0$ there are $c,C,\lambda>0$ and $T_0$ such that, for every $T\ge T_0$ and $r\ge1$,

$$
 \Pr\{\exists\, |x|,|y|\le M,\ t\text{ with }
 \Delta(t)\le\lambda r^2,\ \max_{i=1,2}|U_i(t)|\ge M+r\}
 \le C e^{-c r^3}.
$$

Only the durations, the clock and $M$ affect the constants. In particular the estimate is uniform in the ordering of the distinct prime cells. No simplicity assumption or measurable tie-breaking rule is needed.

## 2. Two path exchanges

Fix $i\in\{1,2\}$, $k=k_i$, $d=s_i$ and a sign $\sigma\in\{-1,1\}$. Let $P_k$ be the maximum through the first $k$ rows. For this sign set

$$
 a=\sigma\tau M,\qquad b=D+a,\qquad h=\sigma\tau r,\qquad
 p=a+h,\qquad q=d+p .
$$

Initially take $1\le r\le\eta n^{1/3}$, choosing $\eta>0$ small enough that $|h|\le d_1/2$ and all comparison endpoints lie on the clock for large $n$. The key quantity is the signed difference

$$
 G_{i,\sigma}=F(a,b)+P_k(p,q)-P_k(a,q)-F(p,b).
$$

**Claim.** If $\sigma U_i(t)\ge M+r$, then $\Delta(t)\ge n^{1/6}G_{i,\sigma}$. This is a deterministic inequality for continuous rows.

**Move to a corner.** For two schedules $t,u$ of the same length, coordinatewise minimum and maximum are feasible between their new endpoints. On each row the two starting times form the same unordered pair before and after sorting, as do the ending times. Consequently

$$
 S(t\wedge u)+S(t\vee u)=S(t)+S(u).
$$

Take $u$ optimal from $a$ to $b$. For $\sigma=1$ take $v=t\vee u$ and for $\sigma=-1$ take $v=t\wedge u$. Then $v$ goes from $a$ to $b$, still crosses the specified boundary, and the other path has the original endpoints of $t$. Its score is at most $F(t_0,t_N)$. Thus

$$
 F(a,b)-S(v)\le F(t_0,t_N)-S(t).
$$

**Exchange prefixes.** Sort the prefix of $v$ with a maximizing prefix from $p$ to $q$. For the positive sign, $a\le p$ and $v_k\ge q$. The minimum goes from $a$ to $q$ and the maximum from $p$ to $v_k$. For the negative sign both inequalities reverse and so do the roles of minimum and maximum. Append the original suffix of $v$ to the path ending at $v_k$. Conservation of the sum gives

$$
 S(v)+P_k(p,q)\le P_k(a,q)+F(p,b).
$$

Combining the two exchanges proves the claim. The two full passages are shared across the two cuts for each sign. Thus **twelve scalar observations** control the continuum of outer endpoints and the entire exterior of the switch box.

## 3. The exact quadratic loss

For a passage through $K$ rows over length $\ell$, center its value at $2\sqrt{K\ell}$. In the four terms of $G_{i,\sigma}$ the lengths are respectively $D,d,d+h,D-h$. Replacing $N,k$ for the moment by $nD,nd$, the centered comparison has deterministic part $n^{2/3}Q$ in edge units, where

$$
 \begin{aligned}
 Q&=2D+2d-2\sqrt{d(d+h)}-2\sqrt{D(D-h)}\\
  &=(\sqrt{d+h}-\sqrt d)^2+(\sqrt{D-h}-\sqrt D)^2 .
 \end{aligned}
$$

Both squares matter. Each equals $h^2$ divided by the square of the corresponding sum of square roots. Since $|h|\le d\le D$, each denominator is at most $8D$. Therefore

$$
 n^{2/3}Q\ge n^{2/3}\frac{h^2}{4D}=\frac{r^2}{D}.
$$

For $K=N$ or $k$, let $u=D$ or $d$ respectively. Rounding costs at most

$$
 n^{1/6}\left|2\sqrt{K\ell}-2\sqrt{nu\ell}\right|
 =\frac{2n^{1/6}\sqrt\ell\,(nu-K)}{\sqrt{nu}+\sqrt K}
 \le 6\sqrt{\ell/u}\,n^{-1/3}.
$$

The sum of the four costs is at most $r^2/(4D)$ for large $n$, uniformly in this range. If every observed passage $X$ satisfies

$$
 n^{1/6}|X-2\sqrt{K\ell}|\le r^2/(16D),
$$

then $n^{1/6}G_{i,\sigma}\ge r^2/(2D)$. Section 2 excludes every escaping path with deficit at most $r^2/(4D)$.

**Brownian estimate.** For independent Brownian rows, scaling and stationary increments give $X\stackrel{\rm law}=\sqrt\ell\,W_1^K(1)$, the scaled top Brownian melon. [Dauvergne, Ortmann and Virág, Theorem 2.5](https://arxiv.org/pdf/1812.00309#page=16) bound the tail at level $u$ of $K^{1/6}|W_1^K(1)-2\sqrt K|$ by $C\exp(-cu^{3/2})$. Here $K/n$ stays bounded away from zero and $\ell$ stays bounded. At any fixed positive multiple of $r^2$ in edge units this gives $C e^{-cr^3}$, uniformly over all twelve observations.

## 4. From one zero to independent phases

Write $L=\log T$ and let $\theta_p=\gamma\log p$ modulo $2\pi$. The usual polynomial Fourier cutoff proves weak convergence. To keep the cubic tail for growing $r$, use an auxiliary cutoff

$$
 J=\lfloor e^{\alpha n}\rfloor,\qquad
 A=J\sum_{j=1}^{P}\log p_j .
$$

The observable and its mesh are unchanged. Since $P\le C_0 n^4$ and $\log L\ge n^5$, choose $\alpha>0$ with $C_0\alpha<1/4$. Bertrand's bound $\log p_j\le j\log2$ gives, eventually,

$$
 A=O(JP^2)\le\sqrt L,\qquad
 P\log(2J+1)\le \tfrac12\log L .
$$

**Character estimate.** For $0<\|b\|_\infty\le J$ with integer entries, put $v=|\sum b_p\log p|$. Unique factorization gives $e^v=U/V>1$ for integers $U,V\le e^A$, so $e^{-A}\le v\le A$. By [Ford and Zaharescu, Lemma 1](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7), applied at $e^v$ and divided by $e^{v/2}N(T)$, the weighted character average is bounded by

$$
 \left|\mathbb E e^{v(z+i\gamma)}\right|
 \ll\frac{(1+v)e^{-v/2}}{L}+\frac{e^{A/2}L}{T}+\frac{e^A}{T}
 \ll L^{-1}.
$$

Here $N(T)\asymp TL$ counts occurrences. The nearest prime power is at most $2e^v$ and the oscillatory integral is at most $T$, including exact resonance. Under RH this is the desired character bound. Negative frequencies follow by conjugation.

**Keeping horizontal marks.** Without setting $z=0$, reflection replaces $e^{vz}$ in the average by $\cosh(vz)$. [Ford and Zaharescu, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7) gives $\Pr(|z|>u)\ll e^{-Lu/4}$. Thus the cost of removing the weight is bounded by

$$
 \mathbb E(\cosh(vz)-1)\ll\int_0^\infty v\sinh(vu)e^{-Lu/4}\,du
 =\frac{v^2}{(L/4)^2-v^2}\ll L^{-1}.
$$

Also $|z|\le n/L$ except on a set of mass $O(e^{-n/4})$. With $H=\log p_P=O(n^4)$, the change in any edge score on $|z|\le n/L$ is at most $W n^{1/6}\sqrt{2m}(e^{Hn/L}-1)=o(1)$. Indeed this bounds the maximum slope error times the total time used by the path, in edge units.

## 5. Preserving the cubic tail

Let $Y=n^{1/6}(X-2\sqrt{K\ell})$ for any one comparison and put $b=r^2/(16D)$. The mark error in Section 4 is at most $b/8$ on its good event for all sufficiently large $n$. Test the unmarked $|Y|$ by the ramp that is zero through $b/2$, increases linearly and is one from $3b/4$ on. This majorizes the indicator of the marked bad event on that good set.

**Product smoothing.** A fixed path uses a fraction in $[0,1]$ of the changed cell. The maximum over paths therefore has the same coordinate Lipschitz bound $\sqrt{2/m}\,n^{1/6}$ in angular distance. The ramp multiplies this by $4/b$. The normalized Fejér kernel is bounded by $C\min(J+1,1/((J+1)t^2))$ on $0<|t|\le\pi$, so its first absolute moment is $O(\log(2+J)/J)$. Convolution in all $P$ angles and Section 4 bound the difference from product Haar by

$$
 C P\frac{n^{1/6}}{b\sqrt m}\frac{\log(2+J)}J
 + C\frac{(2J+1)^P}{L}\le C e^{-cn}.
$$

Indeed the convolved test has every Fourier coefficient bounded by one and the constant cancels. This comparison uses the joint law of the cells from a single occurrence.

**Coupling the walks.** Under product Haar the standardized steps are independent, centered, bounded and have variance one. Couple each row independently to standard normal steps by [Komlós, Major and Tusnády, Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf#page=1). The probability that its maximum partial-sum difference exceeds $C\log(2+Wm)+u$ is at most $C e^{-cu}$. Fill in the Gaussian mesh by Brownian bridges. Their maximum adds at most $u$ in unscaled units, outside probability $2NWm e^{-2u^2}$ by reflection for a unit bridge and a union bound.

Take $u=\kappa n^{1/3}r^2$. The edge error for any passage is at most

$$
 2N n^{1/6}m^{-1/2}\{C\log(2+Wm)+2u\}\le b/4
$$

for sufficiently small fixed $\kappa>0$ and large $n$. The union bound costs $CN e^{-cu}+2NWm e^{-2u^2}\le C e^{-c' r^3}$, since $r\le\eta n^{1/3}$ and $u\ge\kappa n^{1/3}$. A nonzero ramp then forces a Brownian deviation above $b/4$. Section 3 gives the same cubic tail. Also $e^{-cn}\le e^{-c r^3/\eta^3}$. Summing the twelve estimates proves the result up to $\eta n^{1/3}$.

## 6. Removing the box

**All radii.** Every feasible switch lies between the outer endpoints. Choose $B>\max(\eta,D/2)$, so $\max_i|U_i|\le M+B n^{1/3}$. Set $\lambda=(4D)^{-1}(\eta/B)^2$. For $\eta n^{1/3}<r\le B n^{1/3}$, an escape with deficit at most $\lambda r^2$ also escapes at $r_0=\eta n^{1/3}$ with deficit at most $r_0^2/(4D)$. Its probability is at most $C e^{-c\eta^3 n}\le C e^{-c(\eta/B)^3r^3}$. Larger radii are impossible. This proves the theorem.

**Values.** For compact $K\subset[-M,M]^2$, let $V_T$ denote the unrestricted field in edge units with any common endpoint centering, and $V_{T,R}$ the field with $|U_1|,|U_2|\le R$ and physical feasibility imposed. With $R=M+r$ the same sample gives

$$
 \Pr\{\|V_T-V_{T,R}\|_{\infty,K}>0\}\le C e^{-cr^3}.
$$

Each feasible maximizing pair extends to a maximizing path by concatenating optimal block paths. Thus the bound also excludes exterior ties for the two-variable optimization. The nominal switches at $s_1,s_2$ ensure nonempty boxes eventually.

**Limit.** On each fixed box all switches become admissible. Apply the smoothing and coupling estimates to a bounded Lipschitz test of the three fields together, using their maximum norm. A cell occurs in just one block. The coupled errors vanish in probability, and disjoint Brownian blocks are independent. For duration $d_i$, use the centering $2d_i\sqrt n+2(y-x)n^{1/6}$ before multiplying by $n^{1/6}$, in local endpoint coordinates. Brownian scaling and [Dauvergne, Ortmann and Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3) give independent sheets $d_i^{1/3}\mathcal S_i(x/d_i^{2/3},y/d_i^{2/3})$. Indeed $N_i/(nd_i)=1+O(n^{-1})$, so the coordinate factors converge and the centering error is $O(n^{-1/3})$ on each compact.

For $S>R$, the two boxed maxima converge jointly by continuity on the larger box. The event $\|V_S-V_R\|_{\infty,K}>0$ is open in the pair of limiting fields. Portmanteau bounds its probability by the same $C e^{-cr^3}$. Increase $S$ through integers above $R$. These events are increasing, so the bound holds for the unrestricted supremum as well. Almost surely some finite box suffices on $K$, giving a continuous limiting field. This supplies both confinement estimates in [the box-removal criterion](../Analysis/PrimePassageLocalization.lean).

## 7. What the native model must supply

The proof uses the common physical clock in a precise way. Sorting conserves the combined score, while the shifted full passage and the two shifted prefixes have scalar upper and lower tail estimates. The two switches need no independence. No comparison of the joint distribution of their locations is required.

**A criterion for different rows.** For any continuous ordered row array, use the same $a,b,p,q$ as in Section 2. If $n^{1/6}G_{i,\sigma}>\delta$ for all four pairs $(i,\sigma)$, every path with deficit at most $\delta$ has $|U_i|<M+r$. It suffices to bound the lower tails of $F(a,b)$ and $P_k(p,q)$ and the upper tails of $P_k(a,q)$ and $F(p,b)$. For localization in the iterated limit, even tight one-point errors suffice if their limiting tail bounds are uniform as $r$ grows.

**Why compact slab limits alone cannot settle other models.** Fix outer coordinates $(0,0)$. Start with any continuous three-slab array having the desired compact limits. Take $u_n=n^{1/6}$ and $v_n=0$, a feasible pair eventually. Let $H_n$ be the unrestricted total at these outer endpoints and $g_n$ the score at $(u_n,0)$ in the same units. Add to the first slab, as a function of its outgoing switch $u$, the term

$$
 (H_n-g_n+1)\,(1-|u-u_n|)_+ .
$$

All three kernels on every fixed compact are eventually unchanged. The modified value at $(u_n,0)$ is $H_n+1$, whereas outside the bump the value is at most $H_n$. Every new optimizer therefore escapes. Even for row rewards, adding the same time potential to every row in the first block telescopes to this bump minus its value at the starting endpoint, which vanishes on compact endpoint sets eventually.

This example explains the scope of AIR-14. The theorem proves localization for the specified prime rows sampled from actual occurrences. A new kernel built from chronological gaps, conditioned windows or projected ordinates needs its own comparison at displaced endpoints or another exterior estimate.

**Formal scope.** [PrimeSwitchLocalization.lean](../Analysis/PrimeSwitchLocalization.lean) proves the sorting identity, prefix exchange, endpoint-uniform confinement, square-root identity and lower bound, and the outer measure inequalities reducing escape to scalar tails. The arithmetic comparison, strong approximation, Brownian tail and limiting-law arguments in this note are analytic proofs. The Lean statements keep their scalar probability inputs explicit.
