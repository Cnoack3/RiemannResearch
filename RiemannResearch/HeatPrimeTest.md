# Recovering the supremum of the horizontal displacements from finite prime sums

**Updated 13 December 2026.** The maximum normalized growth rate in a block of Gaussian prime sums converges to the supremum of the horizontal displacements. The test allows arbitrarily large gaps between blocks. The missing arithmetic estimate is a one-sided upper bound on these sums after centering. The argument below does not prove RH or GRH.

The finite power-sum step uses `DiskPowerDetection.one_sided_peak` in [DiskPowerDetection.lean](Analysis/DiskPowerDetection.lean). For zeta at the prescribed increment $H=k^4$, the Lean proof of the uniform comparison appears in §3 below. The general character extension and the other schedules in §2 are paper arguments.

## 1. The zeta test in the parameters used for formalization

For integers $k\ge1$ and $1\le m\le k^2$, set
$$
 j=k^2,\qquad H=k^4,\qquad n=mH,\qquad
 a_j=\frac12+\frac1{16j}.
$$
Define the normalized deficit
$$
 B_{k,m}=e^{-a_j n}\left[
 e^{(1+1/(4j))n}-
 \sqrt{\frac j{\pi n}}\!
 \sum_{2\le p\le e^{2n}}(\log p)
       \exp\!\left(-\frac{j(\log p-n)^2}{n}\right)
 \right].
$$
The sum is over primes. The kernel has squared bandwidth $n/j$, or variance $n/(2j)$ in probability notation. Let
$$
 D_\zeta=\sup_{\zeta(\beta+i\gamma)=0,\ 0<\beta<1}
                |\beta-1/2|.
$$
**Theorem.** The following are equivalent.

1. RH holds.
2. For all sufficiently large $k$, every $1\le m\le k^2$ satisfies $B_{k,m}\le1$.
3. For arbitrarily large $k$, every $1\le m\le k^2$ satisfies $B_{k,m}\le1$.

More precisely, with $[x]_+=\max(x,0)$,
$$
 \boxed{\displaystyle
 \lim_{k\to\infty}\max_{1\le m\le k^2}
     \frac{\log(1+[B_{k,m}]_+)}{mk^4}=D_\zeta .}
$$
On RH, $B_{k,m}=1/2+o(1)$ uniformly in the block. If RH fails, some positive entry in **every** sufficiently late block grows exponentially on its own scale $mk^4$. The detecting index may vary. A bound on one entry per block would not suffice for this proof.

The tests are finite but involve very large primes. The number of centers and the cost of summing over primes are different quantities.

## 2. A common kernel for zeta and a fixed character

The proof works more generally for any unbounded sequence of positive integers $j\to\infty$, any real $H=H(j)\ge j$, and the list $n=mH$, $1\le m\le j$. Put
$$
 g_{j,n}(v)=\sqrt{\frac{j}{\pi n}}e^{-j(v-n)^2/n},
 \qquad \Phi_j(s)=s+\frac{s^2}{4j}.
$$
Thus $a_j=\Phi_j(1/2)$. Completing the square gives the entire transform
$$
 \int_{\mathbb R}g_{j,n}(v)e^{sv}\,dv=e^{n\Phi_j(s)}.
$$
Take $F=\zeta$ or a fixed primitive nonprincipal Dirichlet character $F=\chi$. Write $c_\zeta(r)=1$, $c_\chi(r)=\Re\chi(r)$, and let $\delta_F$ be one for zeta and zero for a character. Set
$$
 B_{F,j,m}=e^{-a_jn}\left(\delta_F e^{n\Phi_j(1)}
      -\sum_{p\le e^{2n}}c_F(p)(\log p)g_{j,n}(\log p)\right).
$$
For $D_F$ use the supremum of $|\beta-1/2|$ over the nontrivial zeros of zeta or of $L(s,\chi)$, respectively. Reflection and conjugation give the same value as the supremum of $\beta-1/2$.

**General theorem.** For either choice of $F$,
$$
 \lim_{j\to\infty}\max_{1\le m\le j}
      \frac{\log(1+[B_{F,j,m}]_+)}{mH(j)}=D_F.
$$
For zeta the threshold 1 works for every such schedule. For a fixed character the assertion that all nontrivial zeros of $L(s,\chi)$ are critical is equivalent to $B_{\chi,j,m}\le j$ throughout arbitrarily late blocks, or throughout all sufficiently late blocks. In fact criticality gives an upper bound depending only on $\chi$. The argument allows a central zero of unknown multiplicity, so it gives no universal threshold 1 for characters.

## 3. Exact contour identity and the normalized remainder

Use the full prime-power sum
$$
 V_{F,j}(n)=\sum_{r\ge2}\Lambda(r)c_F(r)g_{j,n}(\log r).
$$
For zeta put $A_F=-\zeta'/\zeta$. For a character use
$$
 A_\chi(s)=-\frac12\left(\frac{L'}{L}(s,\chi)
                              +\frac{L'}{L}(s,\bar\chi)\right).
$$
In particular $c_\chi(p^r)=\Re(\chi(p)^r)$. Let $\mathcal Z_F$ denote the multiset of nontrivial zeros, with all signed ordinates and analytic multiplicities. For a character take the disjoint union for $\chi$ and $\bar\chi$, even if they coincide. Put $b_\zeta=1$, $b_\chi=1/2$. Write $\tau_F=1$ for an even nonprincipal primitive character and zero otherwise.

Inverting the Gaussian on $\Re s=2$, using absolute convergence there, and shifting to $\Re s=-1/2$ gives
$$
 \begin{aligned}
 V_{F,j}(n)
 &=\frac1{2\pi i}\int_{(2)}e^{n\Phi_j(s)}A_F(s)\,ds\\
 &=\delta_F e^{n\Phi_j(1)}-\tau_F
   -b_F\sum_{\rho\in\mathcal Z_F} e^{n\Phi_j(\rho)}
   +I_{F,j}(n),\\
 I_{F,j}(n)&=\frac1{2\pi i}\int_{(-1/2)}
                    e^{n\Phi_j(s)}A_F(s)\,ds .
 \end{aligned}
$$
The $-\tau_F$ term is the trivial zero at zero. Zeta is regular and nonzero there. No other trivial zero is crossed.

Here are the analytic details of the shift. For fixed conductor the zero count in any unit interval at absolute height $T\ge2$ is $O_F(\log(2+T))$. Choose upper and lower horizontal sides at heights tending to infinity in absolute value, at distance $\gg_F 1/\log(2+T)$ from every relevant ordinate. The union of the excluded intervals has length less than one in each unit interval if the implied constant is chosen small enough. The order-one Hadamard expansion for the completed functions, subtracted at $2+it$ and $\sigma+it$, bounds the logarithmic derivatives by $O_F(\log^2(2+T))$ there. There are $O_F(\log(2+T))$ nearby zeros, each costing $O_F(\log(2+T))$. The others cost
$O_F(\sum_{r\ge1}\log(2+T+r)/r^2)$ by subtraction. The gamma factors are controlled by Stirling's formula. The factor $e^{-nt^2/(4j)}$ removes both horizontal sides. On the left edge the functional equation and absolute convergence at $3/2$ give $A_F(-1/2+it)\ll_F\log(2+|t|)$. Hence
$$
 I_{F,j}(n)\ll_F e^{n(-1/2+1/(16j))}
 \quad\text{whenever }n/j\ge1/4 .
$$
The zero series is absolutely convergent. These estimates require no zero-spacing hypothesis.

Define $Q_{r,F}=\sum_p c_F(p^r)(\log p)g_{j,n}(r\log p)$ for $r\ge2$, and $W_F=\sum_{p>e^{2n}}c_F(p)(\log p)g_{j,n}(\log p)$. Subtraction gives the exact identity
$$
 B_{F,j,m}=b_F\sum_{\rho\in\mathcal Z_F}
     e^{n(\Phi_j(\rho)-a_j)}
 +e^{-a_j n}\left(\tau_F-I_{F,j}(n)+W_F+Q_{2,F}
                          +\sum_{r\ge3}Q_{r,F}\right).
$$
The omitted prime powers enter the deficit additively. Each is nonnegative for zeta, while a character can change the sign.

### The finite cutoff and higher powers

For $v>2n$ and $j\ge4$, the function
$2v-j(v-n)^2/n$ decreases and is at most $(4-j)n$. Consequently
$$
 |W_F|\le (\pi n/j)^{-1/2}e^{(4-j)n}
                       \sum_{p}\frac{\log p}{p^2}.
$$
For $r\ge3$ use
$e^{2v/5}g_{j,n}(v)\le (\pi n/j)^{-1/2}e^{n\Phi_j(2/5)}$.
The double sum $\sum_{r\ge3,p}(\log p)p^{-2r/5}$ converges, and $\Phi_j(2/5)-a_j\le-1/10$. These two errors after normalization tend uniformly to zero, including when $H$ grows arbitrarily fast.

### Why prime squares supply one half

The identity $g_{2j,n/2}(v)=2g_{j,n}(2v)$ gives
$$
 \frac12 V_{\zeta,2j}(n/2)=Q_{2,\zeta}+\sum_{r\ge2}Q_{2r,\zeta}.
$$
The last sum was just bounded. Apply the same contour formula at $(2j,n/2)$. Its main term is $e^{a_j n}$. Each zero contribution divided by that main term has modulus
$$
 \exp\!\left(\frac{n}{2}(\beta-1)+
         \frac{n}{16j}(\beta^2-1-\gamma^2)\right)
 \le e^{-(1-\beta)n/2-\gamma^2/16}.
$$
Every nontrivial zero has $\beta<1$. The right side is bounded by a summable Gaussian and tends to zero for each zero uniformly over $n\ge j$. Dominated convergence proves
$$
 e^{-a_jn}Q_{2,\zeta}=\tfrac12+o(1),
 \qquad |Q_{2,\chi}|\le Q_{2,\zeta}.
$$
No RH assumption enters this calculation.

### Truncating the zeros

For $|\gamma|>2\sqrt j$ and $0<\beta<1$,
$$
 \Re\Phi_j(\rho)-a_j
 \le \frac12+\frac{3}{16j}-\frac{\gamma^2}{4j}
 \le -\frac14-\frac{\gamma^2}{64j}.
$$
Since $n\ge j$, all discarded terms together cost
$O_F(e^{-n/4}\sum_\rho e^{-\gamma^2/64})=O_F(e^{-n/4})$.

Let $\mathcal C_{\zeta,j}$ consist of the zeros with $0<\gamma\le2\sqrt j$. Zeta has no real zero in the open strip, as follows from the alternating eta series. For $\mathcal C_{\chi,j}$ retain all copies in the paired multiset with $|\gamma|\le2\sqrt j$, including real zeros. Define
$$
 z_\rho=\exp\bigl(H(j)(\Phi_j(\rho)-a_j)\bigr),\qquad
 \kappa_\zeta=2,\quad \kappa_\chi=1/2 .
$$
The preceding exact formula and estimates prove
$$
 B_{F,j,m}=\kappa_F\Re\sum_{\rho\in\mathcal C_{F,j}}z_\rho^m+E_{F,j,m},
 \qquad
 E_{\zeta,j,m}=\tfrac12+o(1),\quad |E_{\chi,j,m}|\le\tfrac12+o(1)
$$
uniformly in $1\le m\le j$. In particular **the absolute residual is at most $3/4$ eventually**. For $j=k^2,H=k^4$, the zeta trace is exactly twice the real part of the sum at positive ordinates through $2k$. The next argument supplies the uniform Lean comparison at this schedule.

### Uniform zeta comparison in Lean (13 December 2026)

For the zeta block $j=k^2$, $n=mk^4$, the following estimates hold for **every** $k,m\ge1$. Write $F=e^{n/2+n/(16j)}$, $V=V_{\zeta,j}(n)$ and $Z=2\,\mathrm{trace}(k,m)$. Let $d_\rho$ denote analytic multiplicity and define the fixed constants
$$
 C_Z=2\sum_{\gamma>0}d_\rho e^{-\gamma^2/64},\qquad
 C_L=\frac1{2\pi}\int_{\mathbb R}e^{-t^2/4}
    |A_\zeta(-1/2+it)|\,dt .
$$

[RunRectangle](Analysis/RunRectangle.lean) allows the left edge anywhere in $[-1/2,0]$. The completed zeta function and the location of the zeros of the gamma factor exclude trivial zeros on this region. The proof pairs conjugates and counts the simple pole once. [RunMovingBoundary](Analysis/RunMovingBoundary.lean) uses `good_heights_full_landau_strip`, which combines local counts, partial fractions and the functional equation. For each fixed $n\ge j\ge1$ the horizontal integrals vanish along these heights. The real part of the normalized exponent on the left line is exactly $-n-nt^2/(4j)$, so $C_L e^{-n}$ bounds the normalized integral. Absolute convergence follows from logarithmic growth there.

[RunGaussianTrace](Analysis/RunGaussianTrace.lean) uses the summable ordinate heat trace at time $1/64$ for $C_Z$. [RunMovingContour](Analysis/RunMovingContour.lean) takes the limit of the rectangle equality, retaining both verticals. In [HeatMovingContour](Analysis/HeatMovingContour.lean), `contourResidual_identity` and `contourResidual_bound` give
$$
 \begin{aligned}
 C_{k,m}&=\frac{e^{n\Phi_j(1)}-V}{F}-Z\\
 &=2\sum_{\gamma>2k}d_\rho\,\Re e^{n(\Phi_j(\rho)-a_j)}
      -\frac{\Re I_{\zeta,j}(n)}{F},\\
 |C_{k,m}|&\le C_Ze^{-n/4}+C_Le^{-n}.
 \end{aligned}
$$
The strict cutoff in the tail is essential because the finite trace includes the endpoint. Taking the rectangle limit separately at each pair $(j,n)$ is legitimate here. The resulting constants are independent of both parameters. This proves `contourRate_all` for every horizon without any prime-square asymptotic.

For the stronger centered estimate, apply the identity again at $(2j,n/2)$ when $n\ge4j$. For each positive zero, the checked bound $\gamma>1$ and $0<\beta<1$ imply
$$
 \Re\Phi_q(\rho)-a_q\le\tfrac12-\gamma^2/(64q).
$$
Thus the full trace at center $h\ge q$, damped by $e^{-h/2}$, has modulus at most $C_Z$. The ratio of the new and old normalizations is $\exp(-n/4-3n/(64j))$. The first factor absorbs the trace growth. The exact square identity in [RunSquare](Analysis/RunSquare.lean) gives the following estimate for **all even exponents together**.
$$
 \left|\frac{V_{\zeta,2j}(n/2)}{2F}-\frac12\right|
 \le \frac{C_Z+C_L}{2}\,e^{-3n/(64j)}.
$$
Since $n/j=mk^2\ge k^2$, the prime tail and remaining odd powers also tend to zero uniformly. [HeatMovingCenter](Analysis/HeatMovingCenter.lean) proves `centered_primeReading_uniform`, hence $B_{k,m}-Z=1/2+o(1)$ uniformly in **all** positive $m$. The [short determinant criterion](ShortDeterminantHorizon.md) now has an exact converse as well as a forward implication. Proving the simultaneous arithmetic inequalities remains open.

## 4. The finite detection step and its accuracy

Let $N_j=|\mathcal C_{F,j}|$, counting copies, and take $j$ large enough that $N_j\ge1$. Ordinary zero counting gives $N_j=O_F(\sqrt j\log(2j))$, so $8N_j\le j$ eventually. Put
$$
 d_j=\max_{\rho\in\mathcal C_{F,j}}\bigl(\Re\Phi_j(\rho)-a_j\bigr),
 \qquad R_j=e^{H(j)d_j}=\max |z_\rho|.
$$
The triangle inequality gives $B_{F,j,m}\le\kappa_F N_j R_j^m+3/4$. Conversely, apply the finite disk lemma to $z_\rho/R_j$. One of these points has modulus one. For some $1\le m\le8N_j$,
$$
 B_{F,j,m}>\frac{\kappa_F}{4}R_j^m-\frac34.
$$
All zero occurrences count. Repeated or coincident phases cause no difficulty.

For completeness, the finite lemma follows by taking $L=8N+1$ and
$$
 K_L(z)=L+2\sum_{r=1}^{L-1}(L-r)\Re(z^r)
 =\left|\sum_{r=0}^{L-1}z^r\right|^2+
 (1-|z|^2)\sum_{q=0}^{L-1}\left|\sum_{r=0}^{q-1}z^r\right|^2 .
$$
The identity follows by telescoping and is nonnegative on the disk. For a unit point $w$ among $N$ disk points, sum $2K_L(z)+K_L(wz)+K_L(\bar w z)$ over the points. Its lower bound is $L^2+2K_L(w)$, retaining the unshifted term from $z=w$. If every real power sum were at most $1/4$ for $1\le r<L$, the coefficients $4(L-r)(1+\Re(w^r))\ge0$ would give the upper bound
$$
 4LN+\frac{L(L-2)}2+\frac{K_L(w)}2.
$$
These two bounds contradict $L=8N+1$. This proof uses a finite version of the modulation from Kadiri, Ng and Wong, with the unshifted contribution retained.

Write $A_j$ for the maximum normalized logarithm in the general theorem. The two estimates give the explicit comparison
$$
 [d_j]_+-\frac{\log(4/\kappa_F)}{H(j)}
 \ \le\ A_j\ \le\
 [d_j]_++\frac{\log(7/4+\kappa_F N_j)}{H(j)} .
$$
Indeed, at the detecting index $1+[B_{F,j,m}]_+>(\kappa_F/4)R_j^m$, and $A_j$ is always nonnegative. The upper bound follows from $R_j^m\le e^{mH(j)[d_j]_+}$. Both error terms vanish.

Finally
$$
 \Re\Phi_j(\rho)-a_j
   =\beta-\tfrac12+\frac{\beta^2-1/4-\gamma^2}{4j}
   \le D_F+\frac{3}{16j}.
$$
Each fixed zero on the right is included for all sufficiently large $j$, after conjugation for zeta if needed. Its displayed exponent tends to $\beta-1/2$. Taking the supremum over fixed zeros gives $[d_j]_+\to D_F$, proving the limit even if the supremum is never attained. The explicit comparison controls the error relative to $[d_j]_+$. It does not give a uniform rate for finding the first zero near the unknown supremum.

## 5. The on-line bounds and the arithmetic target

On the critical line the normalized residue has modulus $e^{-n\gamma^2/(4j)}$. For the schedule $j=k^2,H=k^4$ this is at most $e^{-k^2\gamma^2/4}$. Dominated convergence and the absence of real zeta zeros in the strip give the claimed uniform limit $1/2$.

Even for $H(j)=j$, on RH the zeta oscillation is bounded by
$$
 \sum_{\text{signed }\gamma}e^{-\gamma^2/4}
 \le 2\sum_{\text{signed }\gamma}\frac1{1/4+\gamma^2}
 =2(2+\gamma_E-\log(4\pi))<0.1 .
$$
Here $(x+1/4)e^{-x/4}\le4e^{-15/16}<2$ for $x\ge0$, and the equality is the classical Hadamard reciprocal sum. Thus the bound 1 remains valid. For a fixed character the analogous paired Gaussian sum is finite, including any central multiplicity, which gives $O_\chi(1)$ on the line. Conversely the threshold 1 for zeta or $j$ for a character makes the maximum normalized logarithm tend to zero along the tested subsequence. Reflection proves the corresponding critical-line assertion.

### A universal threshold for characters by differencing two scales

Assume $H(j)/j\to\infty$, as in the schedule $j=k^2,H=k^4$. Without changing any prime sample, put
$$
 \Delta B_{F,j,m}=\frac{B_{F,j,2m}-B_{F,j,m}}2,
 \qquad 1\le m\le\lfloor j/2\rfloor .
$$
Then for zeta and for every fixed primitive nonprincipal character,
$$
 \lim_{j\to\infty}\max_{1\le m\le\lfloor j/2\rfloor}
 \frac{\log(1+[\Delta B_{F,j,m}]_+)}{2mH(j)}=D_F.
$$
In particular the same bound $\Delta B_{F,j,m}\le1$ on every index of arbitrarily late blocks characterizes criticality for either choice of $F$.

To see this, on the line every central zero contributes a constant that cancels exactly in the difference. All other terms in the trace tend uniformly to zero by the summable majorant $e^{-\gamma^2/4}$ and the assumption on $H(j)/j$. The remainder therefore gives $|\Delta B_{F,j,m}|\le1/2+o(1)$, irrespective of the central multiplicity.

If $D_F>0$, then $d_j\to D_F$ and $R_j=e^{H(j)d_j}$ eventually dominates every polynomial in $j$. Apply the disk lemma to $z_\rho^2/R_j^2$, including their full multiplicities. At some $m\le8N_j\le\lfloor j/2\rfloor$,
$$
 \Delta B_{F,j,m}>
 \frac{\kappa_F}{8}R_j^{2m}-\frac{\kappa_F N_j}{2}R_j^m-\frac34
 \ge\frac{\kappa_F}{16}R_j^{2m}
$$
for all sufficiently large $j$. This gives the required lower limit. The upper limit follows from
$\Delta B_{F,j,m}\le\kappa_F N_j e^{2mH(j)[d_j]_+}+3/4$. The conclusion uses no assertion about nonvanishing at $s=1/2$.

### Using Ingham to reduce the number of centers

For zeta in the first schedule one may replace $k^2$ in the maximum and both block tests by
$$
 L_k=\left\lfloor 2k\exp(-\sqrt{\log(2k)})\right\rfloor.
$$
To prove this, if $D_\zeta=0$ the uniform on-line estimate suffices. If $D=D_\zeta>0$, keep only copies with $\beta>1/2+D/2$ through height $2k$. By reflection and [the short horizon bound](Analysis/NegativeRectangleHorizon.lean), eight times their number is at most $L_k$ eventually. The maximum $d_j$ still occurs among them. Indeed $d_j\to D$, and the rest have normalized exponent at most $D/2+3/(16j)$. For large $k$ the gap is at least $D/4$. Apply the disk lemma to the retained list. After dividing by $R_j^m$, the omitted copies have total modulus at most $N_j\exp(-mk^4D/4)=o(1)$ uniformly in $m\ge1$. Thus $1/4$ in the trace lower bound may be replaced by $1/8$, which makes no difference to the limit. This is a paper corollary. It uses no effective lower bound on $D$.

**Sparse schedules.** One may take $j=2^r$ and $H(j)=2^{2^j}$. Up to centers $e^n\le X$, the number of tests is $O(\log\log\log X)$ by summing the geometric sequence of possible block lengths. The exact limit still holds. This says nothing about the feasibility of evaluating the prime sums to the precision needed to resolve their main-term cancellation.

**Open estimate.** For zeta, the simplest remaining target for the first schedule is
$$
 \sqrt{\frac{j}{\pi n}}\sum_{p\le e^{2n}}(\log p)e^{-j(\log p-n)^2/n}
 \ \ge\ e^{n(1+1/(4j))}-e^{n(1/2+1/(16j))}
$$
for every index in arbitrarily late blocks. A weaker sufficient target is that for every $\varepsilon>0$, arbitrarily late blocks obey $B_{F,j,m}\le e^{\varepsilon mH(j)}$ simultaneously at every index. The explicit formula and the power lemma identify what a violation means. Neither supplies this prime lower bound.

## Sources and verification boundary

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, second edition, revised by D. R. Heath-Brown, chapters II and IX, for the functional equation, Hadamard product and local logarithmic derivatives. H. Davenport, *Multiplicative Number Theory*, third edition, revised by H. L. Montgomery, gives the analogous theory for primitive Dirichlet characters.
- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, [Counting zeros of Dirichlet L-functions](https://arxiv.org/abs/2005.02989), Corollary 1.2 and equation (2.1), for fixed-conductor counts and the functional equation.
- H. Kadiri, N. Ng and P.-J. Wong, [The least prime ideal in the Chebotarev density theorem](https://arxiv.org/abs/1902.08640), Theorem 2.2, for the modulated power-sum method. The precise finite constant used here is proved in section 4.
- R. P. Brent, D. J. Platt and T. S. Trudgian, [Accurate estimation of sums over zeros of the Riemann zeta-function](https://arxiv.org/abs/2009.13791), remark 2 after equation (25), for the reciprocal zero sum on RH. Their sum over positive ordinates is doubled above.

The shorter list uses the Ingham bound in [Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184) via the linked repository result.

The heat schedule, cutoff estimates and limiting statistic are derived in this note. No priority claim is made. The only number-theoretic inputs are classical analytic facts about the individual functions. No pair-correlation, universality, zero-density conjecture or prior RH proof is invoked.
