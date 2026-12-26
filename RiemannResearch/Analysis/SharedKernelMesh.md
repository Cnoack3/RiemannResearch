# ZS-02 • Nonuniform samples and the cost of truncation

The finite calculations are unconditional. The zeta application below uses
conductor-one RH **and** the specified CY moment and change-of-variable
identities. They are analytic inputs to the reduction. Adding GRH does not
supply an estimate of the score. No zero-spacing or simplicity assumption is
made. The sources for the two scores are the user-provided decomposition and
the ZS-02 working notes 213, 1114, 1209 and 2006. The proof files and precise
status are listed in the [catalog](../THEOREM_CATALOG_SHARED_KERNEL_SAMPLES_20261223.md).

## What the test must detect

Use $A=M^{-1}$, $p=A'>0$ almost everywhere on the positive half-line.
For the CY application require

$$
\int p^2=2L,\qquad R=\int y p^2<\infty,\qquad
E=L-R=\sum_{\gamma>0}\frac{m_\gamma-1}{\gamma^2}.
$$

The sum is over distinct sites, with *all* $m_\gamma$ copies counted in $L$.
Under RH a positive ordinate determines its site. The finite excess $E_H$
restricts this sum to $0<\gamma\le H$. Hence $E_H\le E$.
A repeat at or below $H>0$ costs at least $1/H^2$. The strict slack below
therefore permits a **nonstrict** threshold on the certificate.
The Lean application uses the actual cutoff and zero multiplicity and takes
only $E_H\le L-R$ from this transfer. It proves the cutoff criterion directly.

## A smaller variation certificate

Write $x=b(d-c)$ and $y=c(a-b)$ when $0\le b\le a$ and $0\le c\le d$.
Then $bd-ac=x-y$ and $|x-y|=x+y-2\min(x,y)$. The old cell majorant
exceeds $x+y$ by $2(a-b)(d-c)$. In particular the new bound keeps the
one-sided drop below $c(a-b)$. On an arbitrary mesh, $a$ decreasing and $c$
increasing, using both nonnegative, put $d_i^a=a_i-a_{i+1}$. Thus

$$
\begin{aligned}
\mathrm{TV}(ac)&\le a_nc_n-a_0c_0+2\sum_{i<n}c_i d_i^a\\
&=c_n(a_0-a_n)+a_0(c_n-c_0)-2\sum_{i<n}(c_n-c_i)d_i^a.
\end{aligned}
$$

The first line sums the inner majorants exactly. The last sum credits even
rises of $c$ in *later* cells. The formulas include zero cells.

## Direct signed score

Use $C>0$ nonincreasing, $D(b)=\int_b^\infty C p^2$.
For the forward construction these are $C=c_Y\circ A$ and
$D=(d_Y\circ A)/Y$ for $Y>0$, using $d'_Y=-Yc_Y/g$, $d_Y(\infty)=0$
and the CY substitution. Choose $0=b_0<\cdots<b_j=1/2<\cdots<b_n=B$,
allowing $j=n$. Put $C_i=C(b_i)$, $D_i=D(b_i)$ and

$$
a_i=(1/2-b_i)_+,\quad c_i=1/C_{\min(i+1,n)},\quad
v_i=(b_i-1/2)_+/C_i,\quad w_i=a_ic_i-v_i.
$$

With $I_i=[b_i,b_{i+1})$ for $i<n$ and $I_n=[B,\infty)$, use
$m_i=\int_{I_i}p^2$, $q_i=\int_{I_i}yp^2$,
$S_i=D_i-D_{i+1}$ on compact cells and $S_n=D_n$. The terminal
contribution $w_nD_n$ is generally negative. Abel summation gives

$$
U=\sum_{i=0}^n w_i S_i
 =w_0D_0+\sum_{i<n}(w_{i+1}-w_i)D_{i+1}.
$$

The sign selects the correct endpoint of $C$. Pointwise on $I_i$,
$w_i C(y)\ge 1/2-b_i$, so
$$
U-E=\sum_{i=0}^n\left[q_i-b_i m_i+
  \left(w_i S_i-(1/2-b_i)m_i\right)\right]>0.
$$
Every bracket is nonnegative and the final horizontal loss is strictly
positive. For observational errors $|F_i-D_i|\le\delta_i$ the exact box
surcharge is
$$
\mathcal B= |w_0|\delta_0+\sum_{i<n}|w_{i+1}-w_i|\delta_{i+1}.
$$
Each coefficient can attain its extremum on an independent box. Under a
common radius $\delta$ the variation bound yields
$$
\mathcal B \le\delta\left[2\sum_{i<j}\frac{b_{i+1}-b_i}{C_{i+1}}
                 +\frac{B-1/2}{C_n}\right]
 \le \delta\,\frac{B+1/2}{C_n}.
$$

### Relative errors

With exact $C$ and $|F_i-D_i|\le\varepsilon D_i$, $0\le\varepsilon<1$,
write $\widehat U=U(w,F)$. Define $\rho_i=c_i(a_i-a_{i+1})+v_{i+1}-v_i$.
The signed increment obeys $|\Delta w_i|\le\Delta w_i+2\rho_i$.
For $P_i=b_i/C_i$, $\Delta P_i\ge\rho_i$. On the positive side the
difference is $b_i\Delta(1/C)_i$, and from the hinge onwards it is
$\tfrac12\Delta(1/C)_i$. Also $P_iS_i\le b_i m_i\le q_i$. Consequently
$$
\sum_{i<n}\rho_iD_{i+1}\le \sum_{i=0}^n P_i S_i\le R,\qquad
|\widehat U-U|\le\varepsilon(U+2R).
$$
Since $U>E$, this gives $(1+\varepsilon)E_H<\widehat U+2\varepsilon L$.
There is no dependence in this surcharge on the minimum of $C$, $B$ or
the cell count. A bound for $L$ from above suffices. If $C$ is uncertain,
a different safe option is the absolute box test with positive lower
denominators on the positive side and upper denominators on the negative
side. This increases the exact score since $S_i\ge0$. Recompute the signed
coefficients and their surcharge. The exact-$C$ relative formula cannot
simply ignore kernel uncertainty.

For nonuniform $0\le e_i<1$ with $|F_i-D_i|\le e_iD_i$, a
computable alternative uses $F_i/(1+e_i)\le D_i\le F_i/(1-e_i)$.
Put $\lambda_0=w_0$ and $\lambda_i=w_i-w_{i-1}$ for $i>0$. Use
$\lambda_i F_i/(1-e_i)$ when $\lambda_i\ge0$ and
$\lambda_i F_i/(1+e_i)$ otherwise. The sum is the box supremum of $U$.
It needs no estimate of $L$. The radius at a vanishing coefficient has
no effect on that score. This also works with the substituted denominators
above, provided the jumps are recomputed after substitution.

## Logarithmic trials with separate shifts

On the compact cells put $h_i=\int_{I_i}p$, $T_i=\int_{b_i}^\infty p^2$,
$t_i>-b_i$, $J_i=\log((t_i+b_{i+1})/(t_i+b_i))$.
Extend $t_n=t_{n-1}$ for a nonempty mesh. For arbitrary real trials $z_i$
with the convention $z_n=0$, let
$$
W=\sum_{i<n}(2h_i z_i-J_i z_i^2)+BT_n-\sum_{i<n} t_i(T_i-T_{i+1}).
$$
The tail part is exactly
$-t_0 T_0+\sum_{i<n}(t_i-t_{i+1})T_{i+1}+(t_n+B)T_n$.
Expansion of squares gives
$$
R-W=\sum_{i<n}\int_{I_i}(y+t_i)
       \left(p-\frac{z_i}{y+t_i}\right)^2
       +\int_B^\infty(y-B)p^2>0.
$$
The exact optimizer $z_i=h_i/J_i$ recovers the separate-shift score.
For a common shift $s$ and $T_0=2L$, the deficit is
$(1+2s)L-\sum h_i^2/J_i-(s+B)T_n$. In particular one can
use a certified lower bound on $T_n$ while retaining the signed credit.

To control numerical errors, keep $B,h,t,z$ fixed. Let $K,F$ replace $J,T$,
write $\tau_i=F_i-T_i$, and suppose
$K_i-J_i=\xi_{i+1}-\xi_i+r_i$. For $\widehat W=W(K,F)$, the signed
boundary correction and interior identity are
$$
\begin{aligned}
\mathcal A&=z_0^2\xi_0-z_n^2\xi_n-t_0\tau_0+(t_n+B)\tau_n,\\
\widehat W-W-\mathcal A
&=\sum_{i<n}\big[\Delta(z_i^2)\xi_{i+1}
     -\Delta t_i\,\tau_{i+1}-z_i^2r_i\big].
\end{aligned}
$$
Here $\Delta f_i=f_{i+1}-f_i$. With $|\xi_i|\le u_i$,
$|\tau_i|\le\delta_i$ and $|z_i^2r_i|\le\sigma_i$, the right side in
absolute value costs at most
$$
D_z+\sum_{i<n}(|\Delta t_i|\delta_{i+1}+\sigma_i),
\qquad D_z=\sum_{i<n}|\Delta(z_i^2)|u_{i+1}.
$$
For any $\varepsilon$ the exact difference
$\varepsilon\sum J_i z_i^2-D_z$ equals
$$
u_0z_0^2-u_nz_n^2+\sum_{i<n}
 \big[(\varepsilon J_i-u_i-u_{i+1})z_i^2+
 2\min(z_i^2,z_{i+1}^2)u_{i+1}\big].
$$
Thus $u_0=z_n=0$, $u_i+u_{i+1}\le\varepsilon J_i$, $\delta_i\le\delta$
and $\sigma_i\le\kappa|\Delta t_i|$ give the budget
$$
\mathcal E=\varepsilon\sum J_i z_i^2+(\delta+\kappa)\mathrm{TV}(t).
$$
Use the inner variation bound above for $t=ac$, adding $v_n-v_0$ for
$t=ac-v$ with $v$ increasing. For other shifts use actual variation.
The exact identity also holds without extending the last shift constantly,
but the last jump must then be included.

**Why the correction matters.** For uncertain levels use
$x_i=\log(t_i+b_i)$, so $J_i=\Delta x_i+\log((t_i+b_{i+1})/(t_{i+1}+b_{i+1}))$.
Take $\xi$ and $r$ to be the observed minus true values of $x$ and the
last logarithm respectively. If $b_j,\widehat b_j\in[l_j,s_j]$ inside
both incident log domains, the mean value theorem gives
$$
u_j=\log\frac{t_j+s_j}{t_j+l_j},\quad
 |r_i|\le |\Delta t_i|\,
 \frac{s_{i+1}-l_{i+1}}{(t_i+l_{i+1})(t_{i+1}+l_{i+1})}.
$$
Take $\kappa$ to be the maximum of the fraction times $z_i^2$.
For common shifts $r=0$. Certified lower bounds for $J_i$ suffice to
test the local width constraint, and upper bounds suffice in the budget.
Use the upper endpoint of the *signed* boundary correction for an
upper deficit. When an endpoint is also used inside the sum, combine its
coefficients before taking the worst case. With exact initial node,
$z_n=0$ and the constant extension, only $-t_0\tau_0+(t_n+B)\tau_n$
remains. If $\widehat B,\widehat h$ are used too, add
$(\widehat B-B)F_n+2\sum(\widehat h_i-h_i)z_i$ to the displacement.
These are deterministic enclosures of the same exact quantities.
Moving the underlying partition itself requires recomputing its cell data.

## Adaptive mesh and tail truncation

Write $\ell_i=b_{i+1}-b_i$ and $r_i^C=C_i/C_{i+1}-1$.
The compact kernel gap is bounded by
$\eta_i=r_i^C|1/2-b_i|m_i$ on either side of the sign change.
The finite estimate with the last ray still exact is
$$
0<U-E\le \sum_{i<n}(\ell_i m_i+\eta_i)
         + q_n-m_n/2+w_nD_n.
$$
The ray contribution lies between $q_n-Bm_n$ and $q_n$. For continuous
$C$, subdivide $b+\log(C_0/C(b))$ with step at most $\lambda$ and insert
the hinge. Then $\ell_i\le\lambda$ and $r_i^C\le e^\lambda-1$. Since
$\sum_{i<n}|1/2-b_i|m_i\le L+R\le2L$, the compact error is at most
$2L(\lambda+e^\lambda-1)$. Alternatively allocate local costs by
$\ell_i m_i+\eta_i$ with certified upper bounds. Integrability gives
$q_n\to0$ without a specified rate. This proves convergence of the exact
scores, which alone does not compare them with a moving $H^{-2}$ threshold.

### A restriction on uniform schedules

For either exact test the loss above $E$ is at least
$$
G(B)=\int_B^\infty(y-B)p^2\ \ge\ \tfrac12\int_{2B}^\infty yp^2.
$$
Assume in addition $A$ is locally absolutely continuous and onto the
positive half-line, so $\int^\infty p=\infty$. Suppose successful
certificates are obtained at $H_k\to\infty$, with cutoffs $B_k$ and
$G(B_k)\le H_k^{-2}$. This last bound follows because $E\ge0$ and the absolute-error
and trial certificates dominate their exact deficits. For the relative
certificate one may instead have
$G(B_k)\le [(1+\varepsilon_k)/(1-\varepsilon_k)]H_k^{-2}$,
by $\widehat U+2\varepsilon_k L\ge
(1-\varepsilon_k)U+2\varepsilon_k E$.
The argument holds unchanged up to a constant when the $\varepsilon_k$ stay uniformly below one.

For any increasing unbounded envelope $Y_k\ge 2B_k$, Cauchy–Schwarz gives
$$
\int_{Y_k}^{Y_{k+1}}p
 \le \left(\int_{Y_k}^\infty yp^2\right)^{1/2}
       \sqrt{\log(Y_{k+1}/Y_k)}
 \le \frac{\sqrt{2\log(Y_{k+1}/Y_k)}}{H_k}
$$
in the first case. The series of right sides must diverge. Thus on all
large dyadic $H_k=2^k$, even
$\log(2B_k)=O(H_k^2/(\log H_k)^{2+\eta})$ for any fixed $\eta>0$
is impossible. Indeed use $Y_k=\exp(C4^k/k^{2+\eta})$ for large $k$,
giving a summable $O(k^{-1-\eta/2})$ bound. In particular no polynomial
schedule works at every such height. This is a necessary condition under
the stated profile hypotheses. It gives no obstruction to arbitrarily
sparse cofinal heights or to sufficiently larger truncations.

## Open analytic input

Independently certify the CY inputs, including all sampling and tail
enclosures, and obtain at unbounded positive $H$ **one** of
$$
\widehat U+\mathcal B\le H^{-2},\qquad
\widehat U+2\varepsilon L^+\le(1+\varepsilon)H^{-2},\qquad
L^+-\widehat W+\mathcal A^+ +\mathcal E^+\le H^{-2}.
$$
Here superscripts denote rigorous upper enclosures, and the middle test
uses exact kernel samples. All data may depend on $H$. The strict slack
then gives $E_H<H^{-2}$ at these heights. Equivalently every fixed positive
zero lies below a threshold that excludes even one extra copy. RH places
the sites on the critical line and the conjugation symmetry accounts for
negative ordinates. Neither the passage to finer meshes nor GRH by itself
has furnished these independent inequalities in this argument.
