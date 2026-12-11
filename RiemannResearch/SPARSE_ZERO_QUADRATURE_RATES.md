# Macroscopic quadrature for actual zeta occurrences

Count positive ordinates through height $T$, with one label for each analytic occurrence. Write $n=N(T)>0$, $x_j=\gamma_j/T$, and $g_k=f_k/\sqrt{2\pi}$ for the selected Mellin features. The empirical mode Gram at rank $r$ and its limiting Gram have entries

$$
(A_{T,r})_{kl}=\frac1n\sum_{j=1}^n\overline{g_k(x_j)}g_l(x_j)\quad(k,l<r),
\qquad G_{kl}=\int_0^1\overline{g_k(x)}g_l(x)\,dx .
$$

The remaining rows and columns of $A_{T,r}$ are zero. Write $\tau=\operatorname{tr}G$, $\delta_r=\sum_{k\ge r}\int_0^1|g_k|^2$, and $F_T(x)=N(xT)/n$.

## Arithmetic input and feature modulus

For $m(t)=t(\log(t/(2\pi))-1)/(2\pi)$, $R=N-m$, and $a=T/(2\pi n)$, the exact identity is

$$
F_T(x)-x=a\,x\log x+\frac{R(xT)-xR(T)}n .
$$

At zero use $x\log x=0$. The project's dyadic Riemann–von Mangoldt theorem gives $R(2t)-R(t)=O(\log t)$. Summing along the doublings and bounding the initial compact interval gives $\sup_{0\le t\le T}|R(t)|\le C_0(1+\log^2 T)$ for $T\ge1$. Thus $\|F_T-\mathrm{id}\|_\infty\le a/e+2C_0(1+\log^2 T)/n\le K/\log T$ eventually. Equal-mass cells sorted by ordinate realize a coupling with this displacement, including at ties.

On the unit window the feature vector has a rank-independent Lipschitz constant $L$. The proof uses the first Taylor coefficient of each arithmetic core. On a shrinking interval of size $H=r_0\theta^k$, squared recovery of the first derivative costs an extra factor $H^{-2}$ relative to recovering the value. At a center with envelope order $m$, choose $\theta^{2m+3}=3/4$. The mass contribution to the derivative square then decays as $(2/3)^k$. A sufficiently large fixed Taylor degree makes the remainder geometrically summable. A finite cover and the product rule for the zeta envelope give the Lipschitz bound for $g=(g_k)_k$. Reflection conjugates the features, so $\delta_r\le2^{-r}$ for $r\ge1$ and $\tau\le1$.

## Trace and determinant estimates

Let $h=K/\log T\le1$, $d=Lh$, and $G_r=P_rGP_r$. The common realization by coupled columns gives

$$
\|A_{T,r}-G_r\|_1\le(2\sqrt{\tau-\delta_r}+d)d,\qquad
\|A_{T,r}-G\|_1\le(2\sqrt{\tau-\delta_r}+d)d+2\sqrt{\tau\delta_r}.
$$

The extra square root arises from the two off-diagonal blocks in mode coordinates. In window space the omitted operator is positive and its trace norm equals $\delta_r$.

A finite matrix comparison gives the better tail for scalar observables. Denote the continuum columns by $v_i$, the pulled empirical columns by $u_i=v_i+hw_i$, and their Gram by $\Gamma(\cdot)$. Put $B=\tau+L^2$. The matrix $C=\Gamma(u)+h\Gamma(v-w)$ dominates both Grams, with

$$
C-\Gamma(v)=h\Gamma(v)+(h+h^2)\Gamma(w).
$$

Since $\sum_i\|w_i\|^2\le L^2$, the sum of the two trace differences is at most $4Bh$ and $\operatorname{tr}C\le3B$. Eigenvalue monotonicity and finite product telescoping control the two spectra. Increasing the continuum rank costs exactly the omitted mass in the ordered spectra.

With $D_T(z)=\det(I+zA_{T,r})$ and $D(z)=\det(I+zG)$, there are constants $c,M>0$ independent of $r,T,z$ such that, eventually in $T$ and for every $r\ge1$,

$$
|D_T(z)-D(z)|\le |z|e^{M|z|}\left(\frac{c}{\log T}+\delta_r\right).
$$

For the determinantal selection of occurrence labels the count PGF is $P_T(z)=D_T(z)/D_T(1)$ and its limit is $P(z)=D(z)/D(1)$. On $|z|\le1$,

$$
|P_T(z)-P(z)|\le|z-1|\left(\frac{c}{\log T}+\delta_r\right).
$$

At $z=-1$ this controls signed parity with factor two. At $z=0$ it controls the probability of selecting no labels with factor one. The rank condition $2^r\ge\log T$ suffices for all these observable errors to be $O(1/\log T)$. The condition $2^r\ge(\log T)^2$ suffices for the padded mode-Gram estimate.

## Scope

The rates use actual zero counts and the concrete least-eligible sparse selector. The constants in the Lean statements are existential. The numerical derivative constants, sharp signed Gram bias and endpoint correction in the companion manuscript, and its total-variation argument are separate formalization targets. These macroscopic estimates leave consecutive zero gaps, microscopic pair correlations, and the horizontal coordinates of the zeros undetermined.
