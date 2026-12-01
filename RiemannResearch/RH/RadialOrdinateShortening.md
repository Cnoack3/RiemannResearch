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

## An RH criterion from the positive cost

For any fixed slope $\theta>0$, if $\liminf_{T\to\infty}\mathcal R_T(\theta\log T)=0$, then every nontrivial zero satisfies $|\beta-\tfrac12|<1/\theta$. Consequently RH is equivalent to the existence of an unbounded set of positive slopes $\theta$ for each of which this liminf vanishes.

**Proof.** Fix a positive-height off-line occurrence with $d=d_\rho>0$ and $h=h_\rho>0$. For every sufficiently large $T$ there is $u_T\in[\theta\log T-2\pi/h,\theta\log T]$ with $u_Th\equiv\pi\pmod{2\pi}$. Its single summand gives

$$
\mathcal R_T(\theta\log T)\ \ge\ \frac{2\cosh(u_Td)}T
\ \ge\ e^{-2\pi d/h}T^{\theta d-1}.
$$

Thus vanishing liminf excludes $\theta d\ge1$. If the allowed slopes are unbounded, this excludes all $d>0$. Conjugation covers negative heights, and $\zeta(s)$ has no real zero for $0<s<1$ by the alternating eta series. Conversely, on RH each $h_\rho=0$ and $\mathcal R_T(U)=0$ for every $T,U$. The unconditional band above has limiting slope $2$. The criterion requires an unbounded set of slopes.

These are analytic deductions from the cited published estimates. This note records the paper proof.
