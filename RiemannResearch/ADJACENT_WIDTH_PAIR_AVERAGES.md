# Signed agreement on adjacent width intervals

Let $L=\log T/(2\pi)$, $D=TL$, and let $P_T(q)$ be the number of ordered occurrence pairs with $0<L(\gamma_j-\gamma_i)\le q$, divided by $D$. Repeated copies appear separately. If $m_T(\tau)$ is the number of labels at height $\tau$, write $C_T=D^{-1}\sum_\tau m_T(\tau)^2$.

Write $K(x)=\operatorname{sinc}(\pi x)$, $G(v)=\int_0^v(1-K(x)^2)\,dx$, and $M_{H,c}(v)$ for the integrated finite Mellin pair determinant. The repository uses $H=m+1$ with $m\in\mathbb N$ and $H\le c\le2H$. With $d_T=P_T-M_{H,c}$, the conclusion is

$$
 \frac1Q\left(\int_Q^{2Q}d_T(u)\,du-\int_0^Qd_T(u)\,du\right)\longrightarrow0
$$

for $Q\to\infty$, $Q=o(\log T)$, and $Q=o(\log H)$, uniformly over these centers. At the actual center $c=T$, taking $H=\lfloor T\rfloor$ works. More generally the center band alone implies $\log H\sim\log T$ when $c=T$. All statements about this contrast concern integrals of the signed discrepancy. The collision ratio can vary with $T$.

## The two cancellations

The actual triangle and the sine second moment satisfy the exact identities

$$
 F_T(v)=vC_T+2\int_0^vP_T(u)\,du,\qquad
 F_{\sin}(v)=v+2\int_0^v G(u)\,du .
$$

Every equal-height ordered pair contributes $v$ to the unnormalized triangle. An unequal pair of gap $0<s\le v$ contributes $v-s$ in each orientation. Subtracting the two identities gives

$$
 2\int_0^v d_T(u)\,du
 =v(1-C_T)+F_T(v)-F_{\sin}(v)-2\int_0^v(M_{H,c}(u)-G(u))\,du .
$$

For $u\ge1$, integration by parts in the squared-sinc tail gives
$G(u)-u+\tfrac12=(2\pi^2u)^{-1}+O(u^{-2})$.
Its integrable remainder gives
$F_{\sin}(v)=v^2+\pi^{-2}\log(2+v)+O(1)$.
GLSS's short-window estimate gives the same logarithm in $F_T$. The logarithmic cancellation matters for the stated rate. Also, with $\varepsilon=C/\log H$,

$$
 |M_{H,c}(u)-G(u)|\le u(4\varepsilon+2\varepsilon^2),\qquad 2\pi u\le\log H .
$$

Each of the two products in a two-by-two determinant has error at most $2\varepsilon+\varepsilon^2$, since the limiting entries have modulus at most one. The gauge factors cancel in the determinant. Consequently, for $1\le v\le L$ and $2\pi v\le\log H$,
$$
 A_T(v):=\frac1v\int_0^v d_T(u)\,du
 =\frac{1-C_T}{2}
 +O\!\left(\frac vL+\frac{\sqrt{\log(2+v)}}v+
           \frac{(\log T)^2}{Tv}+\frac v{\log H}\right).
$$
The desired expression is exactly $2(A_T(2Q)-A_T(Q))$. No bound or limit for $C_T$ is used in that subtraction. The Lean theorem uses the published uniform estimate through the named input `GLSSPhysicalUnitTriangle`. [Signed identity and limit](Analysis/MontgomeryAdjacentWidthAverage.lean) · [Sine variance remainder](Analysis/SineWindowLogarithm.lean) · [Finite Mellin error](RH/ParetoResidueMovingSineLimit.lean)

## The sharp count and its smooth coefficient

For $U=v/L\le1$, GLSS Propositions 1 and 2 and equations (5.2)–(5.6) compare $F_T(v)$ with the mean square of the smooth increment plus the mean square of the argument increment. The normalized endpoint and cross-term errors are $O((\log T)^2/T)$. The mean square of the argument increment is $\pi^{-2}\log(2+v)+O(\sqrt{\log(2+v)})$. Equation (3.7) uses $UL=v$ directly. [GLSS, §§3 and 5](https://arxiv.org/html/2503.15449v3#S3)

Put $b=\log(T/(2\pi))$. For $t\ge2$, integrating $0\le\log(x/t)\le(x-t)/t$ over $t\le x\le t+U$ gives
$$
 \Delta_U M(t)=\frac{U}{2\pi}\log\frac{t}{2\pi}+O(U^2/t).
$$
The pointwise square error is $O((1+\log T)/t)$ for $2\le t\le T$; integration costs $O((\log T)^2)$. The primitive of $(\log(t/(2\pi)))^2$ is $t[(\log(t/(2\pi)))^2-2\log(t/(2\pi))+2]$. Keeping the lower endpoint gives
$$
 F_T(v)=a_T v^2+\pi^{-2}\log(2+v)
       +O(\sqrt{\log(2+v)}+(\log T)^2/T),\qquad
 a_T=\frac{b^2-2b+2}{(\log T)^2}.
$$
In particular $0\le C_T\le F_T(1)=O(1)$. The expansion $a_T=1-2(1+\log(2\pi))/\log T+[(1+\log(2\pi))^2+1]/(\log T)^2$ shows why replacing $a_T$ by one inside the triangle can lose precision at the top of this range. [Exact primitive and smooth-square error](Analysis/MontgomerySmoothTriangleCoefficient.lean)

Monotonicity puts $C_T+2P_T(q)$ between the secants on $[q-h,q]$ and $[q,q+h]$, including when the sharp count jumps at $q$. For $8\le q\le L/2$, take $h=(1+\log(2+q))^{1/4}\le q/2$. The logarithm changes by $O(1)$ on $[q/2,2q]$. Subtracting the central logarithm before differencing gives a secant error of size $O(h+\sqrt{\log(2+q)}/h)$. It follows that
$$
 P_T(q)=a_Tq-C_T/2+O((\log(2+q))^{1/4}).
$$
Here $(a_T-1)q=O(1)$. On growing widths this proves relative agreement with the admissible finite model. In wider physical windows, $q/\log T\to\infty$ and $q/D\to0$ imply $P_T(q)/q\to1$ directly from the cumulative zero count. Choosing $H\ge\exp(2\pi q)$ then gives $(P_T(q)-M_{H,c}(q))/q\to0$. The wider-window theorem has a checked arithmetic provider. [Secants](Analysis/MontgomerySharpMesoscopicGap.lean) · [Both relative comparisons](Analysis/MontgomeryMellinMesoscopicComparison.lean)

## Uniform truncation in chronological rank

Let $P_T^{\le J}(q)$ retain index distances at most $J$ in the full occurrence list. Fix $Q>0$. A pair of physical span at most $Q/L$ lies in a window of length $2Q/L$ for a set of translations of length at least $Q/L$. If that window contains $K$ labels, their consecutive indices give exactly ${(K-J)_+\choose2}$ pairs of rank greater than $J$, including possible ties. This is an upper cover for the strictly positive pairs. Dividing by $D(Q/L)=TQ$ fixes the normalization.

The count is bounded by $K^{p+2}/J^p$ for $p\ge1$. A translated moment of order $p+2$ therefore gives $0\le P_T(q)-P_T^{\le J}(q)\ll_{Q,p}J^{-p}$, simultaneously for $q\in[0,Q]$ and $J\ge1$. Fixed-width moments follow on paper from Arias de Reyna–Rodgers, Corollary 35, by summing dyadic blocks. For the fourth moment the optimal finite inequality is
$$
 {(K-J)_+\choose2}\le\frac{K^4}{32J^2}.
$$
Indeed $4J(K-J)\le K^2$ for $K\ge J$. For $K=2J$ the ratio to the right side is $1-1/J$. Thus a fourth-moment bound $T^{-1}\int K^4\le C_Q$ gives $C_Q/(32QJ^2)$ for the omitted mass. The Lean Selberg input is an unshifted fourth moment of the **prime-polynomial approximation error** for the argument. [Sharp finite coefficient](Analysis/MicroscopicRankBinomialCover.lean) · [Arithmetic rank bounds](Analysis/MontgomeryPolynomialRankTail.lean) · [Selberg transfer](Analysis/SelbergShortWindowFourthMoment.lean) · [Corollary 35](https://arxiv.org/pdf/2311.13441)

With the stronger exceedance estimate $T^{-1}|\{t:K(t)>x\}|\le B e^{-cx}$, layer-cake integration bounds $T^{-1}\int K^2\mathbf1_{K>J}$ by $B(J^2+2J/c+2/c^2)e^{-cJ}$. Thus the omitted mass is $O_Q(e^{-c'J})$ for every $0<c'<c$. Simonič–Trudgian–Turnage-Butterbaugh give the argument exceedance bound on dyadic blocks at their specified shift. The repository explains the covering, translation and summation needed for the full zero-count window. Any $J(T)\to\infty$ removes the actual tail uniformly on $[0,Q]$. [Lemma 8](https://arxiv.org/pdf/2010.10675) · [Full-prefix transfer](RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md#truncating-positive-pairs-by-index-distance)

Under the reduced sine Palm law let $X$ count points in $(0,Q]$. The kernel is $K(x-y)-K(x)K(y)$. It is the Gram kernel of the two real features $\cos(\pi tx)-K(x)$ and $\sin(\pi tx)$ on $0<t<1$, with diagonal at most one. Every finite determinant lies in $[0,1]$. For $r=J+1$ its integral over the $r$-dimensional box equals $r!\,\mathbb E{X\choose r}$ by the factorial moment formula. Since $(X-J)_+\le{X\choose J+1}$, the model rank error is at most $Q^{J+1}/(J+1)!$. Adding this quantity to the arithmetic bound controls the two truncation errors in a rank-by-rank comparison. [Palm calculation and exact probabilistic input](Analysis/SinePalmRankTail.lean)

## Fixed widths

Suppose the lower proportion of simple critical zeros is at least $\alpha$. Order their distinct heights $s_1<\dots<s_m$. At subset rank $k$, the sum of the spans $s_{i+k}-s_i$ is at most $kT$, so at most $kD/q$ spans exceed $q/L$. The number of candidate spans before this exclusion is $(m-k)_+$. Distinct subset ranks give disjoint ordered pairs, even if full-list ranks differ. Passing to the lower limit gives
$$
 \liminf_{T\to\infty}P_T(q)\ \ge\ \sum_{k=1}^{\lfloor\alpha q\rfloor}(\alpha-k/q).
$$
At $q=3$, PRZZ's $\alpha=163/400$ yields $89/1200$ from rank one. Lamzouri's preprint gives $\alpha>269/400$, yielding $69/200$ from ranks one and two at the stated rational input. The repository independently proves $P_T(3)>345001/10^6$ eventually. [Finite-width lower bounds](Analysis/MontgomeryGapThreeLower.lean) · [PRZZ](https://doi.org/10.1007/s40687-019-0199-8) · [Lamzouri, preprint](https://arxiv.org/abs/2609.02882)

Lagarias and Rodgers' stationary, randomly translated half-lattice process matches the admissible band-limited sine correlations. Its positive pair mass is zero at $q=1/4$. By contrast, put $t=\pi u/2$ for $0\le u\le1$. The double-angle identity and Jordan's inequality give $1-K(u)^2\ge1-\cos^2t=\sin^2t\ge u^2$. Hence $G(q)\ge q^3/3$ for $0\le q\le1$, and $G(1/4)\ge1/192>1/288$. Numerically $G(1/4)=0.016315217554374\ldots$. The lattice model also matches the adjacent signed width averages with error $O(1/Q)$. [Quarter-width separation](Analysis/MontgomeryLatticeSineComparison.lean) · [Inverse-width agreement](Analysis/MontgomeryLatticeSineRate.lean) · [Lagarias–Rodgers, Theorem 4.7](https://arxiv.org/html/1905.12123v3#S4)

For actual zeros the remaining requirement is absolute convergence $P_T(q)-M_{H,c}(q)\to0$ at each fixed positive rational $q$. The growing-width contrast and the rank-tail bounds leave the retained ranks undetermined. BGSTB's unconditional form factor uses complex zero differences, with agreement with the ordinate form factor under RH on the established Fourier band. GLSS show that full positive PCC would give density one of simple critical-line occurrences. A density-one conclusion allows exceptional zeros. [BGSTB](https://arxiv.org/abs/2306.04799) · [GLSS, Theorems 1 and 2](https://arxiv.org/html/2503.15449v3#S2)
