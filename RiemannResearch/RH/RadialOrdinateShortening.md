# Radial shortening for reflected zeta zeros

For each nontrivial zero occurrence $\rho=\beta+i\gamma$ with $0<\gamma\le T$, put $d_\rho=|\beta-\tfrac12|$, $y_\rho=\tfrac12-d_\rho$ and $r_\rho=|\rho-\tfrac12|$. Every sum below counts multiplicity and uses the cutoff on the original ordinate $\gamma$. Reflection $\rho\mapsto1-\bar\rho$ preserves $\gamma,d_\rho,r_\rho$. Conjugation supplies the negative ordinates. Orthogonal projection onto the critical line sends the radius $r_\rho$ to $\gamma$. Its exact decrement is

$$
h_\rho=r_\rho-\gamma=\frac{d_\rho^2}{r_\rho+\gamma},\qquad
0\le h_\rho\le\frac{d_\rho^2}{2\gamma}\le\frac{1}{8\gamma}.
$$

Define the positive cost of replacing ordinate phases by radial phases by

$$
\mathcal R_T(U)=\sup_{|u|\le U}\frac1T\sum_{0<\gamma\le T}
\cosh(u d_\rho)\left|e^{iu r_\rho}-e^{iu\gamma}\right|.
$$

Reflection gives the exact identity $\sum e^{u(\rho-1/2)}=\sum e^{iu\gamma}\cosh(ud_\rho)$ for real $u$. Replacing $\gamma$ by $r_\rho$ in the phase on the right changes the normalized sum by at most $\mathcal R_T(U)$. The same bound applies with weights $1$ or $\cosh(ud_\rho)-1$. Estimating the original signed horizontal correction $\sum e^{iu\gamma}(\cosh(ud_\rho)-1)$ requires cancellation among ordinates. [Horizontal correction and exceptional frequencies](HorizontalCorrectionExceptionalFrequencies.md)

## An unconditional frequency band

Write $L=\log T$, $F=L^{3/5}(\log L)^{-1/5}$ and $A=1/48.0718$. For every fixed

$$
0\le\kappa<\kappa_*=
5\left(\frac{4A}{3}(5/3)^{1/3}\right)^{3/5}
=0.6444196\ldots
$$

there is $c_\kappa>0$ such that $\mathcal R_T(2L+\kappa F)\ll_\kappa \exp(-c_\kappa F)$ as $T\to\infty$. In particular, $\kappa=0.64$ works. The stated constant comes from optimizing the argument below.

**Proof.** Put $U=2L+\kappa F$. The phase difference has absolute value $2|\sin(uh_\rho/2)|\le |u|h_\rho$. Thus the positive cost is at most

$$
\frac U8\sum_{0<\gamma\le T}\gamma^{-1}
\exp(U/2-L-Uy_\rho).
$$

Fix $0<\eta<1/2$. The Riemann–von Mangoldt formula and partial summation give $\sum_{\gamma\le T}1/\gamma\ll L^2$ over positive ordinates. The contribution with $y_\rho\ge\eta$ is therefore $O(L^3\exp(-2\eta L+O(F)))$. Finitely many bounded-height occurrences also satisfy such a bound with their own positive minimum $y_\rho$.

For the others, group $e^j\le\gamma<e^{j+1}$ with $j$ integer and sufficiently large. By reflection their number in a shell is at most $2N(1-\eta,e^{j+1})$. Ingham's estimate bounds this by $O_\eta((j+1)^5e^{qj})$, with $q=3\eta/(1+\eta)<1$. Bellotti's asymptotic zero-free region and reflection give $y_\rho\ge A[(j+1)^{2/3}(\log(j+1))^{1/3}]^{-1}$. [Ingham's density estimate, as stated by Chourasiya and Simonič](https://arxiv.org/pdf/2507.15184#page=1) · [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

The shell contribution is at most a polynomial in $L$ times $\exp(\kappa F/2-B_j)$, where

$$
B_j=(1-q)j+\frac{UA}{(j+1)^{2/3}(\log(j+1))^{1/3}}.
$$

If $j/F\to s\in(0,\infty)$, then $B_j/F\to(1-q)s+2A(5/3)^{1/3}s^{-2/3}$ since $\log F/\log L\to3/5$. If $j/F\to\infty$, the first term divided by $F$ diverges. If $j/F\to0$, the second term divided by $F$ diverges, using $\log(j+1)\le\log(2F)$ eventually. Applying these alternatives to minimizing subsequences gives

$$
\liminf_{T\to\infty}\min_{j_0\le j\le L}\frac{B_j}{F}
\ \ge\ \min_{s>0}\{(1-q)s+2A(5/3)^{1/3}s^{-2/3}\}
\ =\ \tfrac12\kappa_*(1-q)^{2/5}.
$$

Choose $\eta$ small enough that $\kappa<\kappa_*(1-q)^{2/5}$. The positive margin absorbs the polynomial factors and the $O(L)$ shells, proving the claim.

## Recovering the width of the zero strip at two prescribed frequencies

Let $C_T(u)$ be the positive sum defining $\mathcal R_T$ at the single frequency $u$, including its factor $1/T$. Put $D=\sup_\rho|\beta-\tfrac12|$. If $D>0$, then at every fixed slope $\theta>0$, with $u=\theta\log T$,

$$
\lim_{T\to\infty}\frac{\log\max\{C_T(u),C_T(u-1)\}}{\log T}
=\lim_{T\to\infty}\frac{\log\mathcal R_T(u)}{\log T}
=\theta D-1.
$$

**Proof.** The radial decrement bound and $\sum_{\gamma\le T}1/\gamma\ll L^2$ give $\mathcal R_T(u)\ll_\theta L^3T^{\theta D-1}$. For the lower bound fix a positive-height off-line occurrence, with $d=d_\rho>0$ and $h=h_\rho>0$. Here $h<d<1/2$, since $\sqrt{\gamma^2+d^2}<\gamma+d$. At the two prescribed frequencies the triangle inequality gives

$$
\max\{|e^{iuh}-1|,|e^{i(u-1)h}-1|\}\ge\tfrac12|e^{ih}-1|=\sin(h/2)>0.
$$

For $u\ge1$ both weights are at least $\tfrac12e^{(u-1)d}$. Positivity of every summand therefore gives $\max\{C_T(u),C_T(u-1)\}\ge\tfrac12e^{-d}\sin(h/2)\,T^{\theta d-1}$ whenever this occurrence is included. Take logarithms, pass to the lower limit, and take the supremum over the fixed occurrences. The two frequencies belong to $[-u,u]$ for large $T$, which proves both limits.

There is also an exact lower coefficient for the closed band. Set $b=r_\rho-\gamma>0$, $U=\theta\log T$ and $k=\lfloor(Ub-\pi)/(2\pi)\rfloor$. Then $v=(2k+1)\pi/b$ lies in $(U-2\pi/b,U]$. For $U\ge 2\pi/b$, the frequency $v$ is in the band and its chord has length two. The one summand gives $\mathcal R_T(U)\ge e^{-2\pi d_\rho/b}T^{\theta d_\rho-1}$.

If the pair cost has vanishing liminf at slope $\theta$, the individual lower bound excludes every occurrence with $d\ge1/\theta$, including equality. Thus RH is equivalent to the existence of an unbounded set of positive slopes on each of which the pair cost has vanishing liminf. Equivalently one may use $\mathcal R_T(\theta\log T)$ on those slopes. For $D>0$ the supremum of the vanishing slopes is exactly $1/D$. Conjugation covers negative heights, and $\zeta(s)$ has no real zero for $0<s<1$ by the alternating eta series. On RH every decrement vanishes identically. The unconditional band above has limiting slope $2$.

The two-frequency exponent is formalized in `tendsto_log_pairCost_div_log`. Its proof includes the unconditional reciprocal-height estimate and works when the displacement supremum is unattained. [Lean proof](../Analysis/RadialStripExponent.lean)

## A single prescribed schedule for RH

Let $u=u(T)\to+\infty$ with $\log T/u(T)\to0$, and put $B_T=\max\{C_T(u),C_T(u-1)\}$. If $D>0$, then

$$
\lim_{T\to\infty}\frac{\log B_T}{u(T)}=D.
$$

Indeed, the same phase bound gives $B_T\ll u(\log T)^2 e^{uD}/T$ for large $T$. Each fixed positive-height off-line occurrence gives $B_T\ge c_\rho e^{ud_\rho}/T$, where $c_\rho=e^{-d_\rho}\sin(h_\rho/2)/2>0$. Divide the logarithmic bounds by $u$ and take the supremum of the resulting lower bounds over the fixed occurrences.

In particular, take $u(T)=(\log T)^2$. RH holds if and only if $B_T$ stays bounded along some sequence $T\to\infty$, equivalently if $\liminf_{T\to\infty} B_T<\infty$. On RH this pair cost is identically zero. Any off-line zero forces it to diverge along the full schedule.

Lean proves the general schedule limit in `tendsto_log_frequencyPairCost_div_schedule` and the log-squared bounded-sequence equivalence in `riemannHypothesis_iff_bounded_log_sq_pairCost`. The full-schedule divergence for positive strip width is `tendsto_frequencyPairCost_atTop_of_pos_width`. Boundedness on even one divergent height sequence remains open. [Schedule and strip-width proofs](../Analysis/RadialStripExponent.lean)

For the closed band, `eventually_radialBandCost_lower` gives the exact last-period lower coefficient and `displacement_lt_of_frequently_small_band` excludes equality at the threshold. The theorem `radialBandCost_decay_of_bellotti` gives the bound with $c=0.0005$. Its Lean statement takes Bellotti's published asymptotic zero-free region as an explicit input. [Band proof](../Analysis/ActualRadialBellottiBand.lean)
