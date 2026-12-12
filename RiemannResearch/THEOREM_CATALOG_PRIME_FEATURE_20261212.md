# Uniform actual prime features and trace-norm limits

Let $s_c=1/2+ic$, $F(s)=\zeta(s)/s$, $C=\log(2\pi)-\gamma$ and $L=\log p$.
Write $b_p$ for the Pareto norm of the actual residue generator. With
physical reference $dt/(2\pi)$, the chart $t=c+2\pi x/L$ gives the
unfolded feature against $dx$. For $m\ge0$ put
$\alpha=2\pi i x$, $a=F^{(m)}(s_c)/m!$ and $q_{p,c}=-e^{icL}$.

## Complex features

[ParetoPrimeFeatureUniform.lean](RH/ParetoPrimeFeatureUniform.lean) proves
the following in `RiemannResearch.RH.Pareto.PrimeFeature`.

- `phase_norm`, `phase_eq_neg_exp` and `corrected_eq` give the unit phase and exact identity
  $$q_{p,c} L^m\sqrt L\,\phi_{p,c}(x)
    =\frac{e^{-\alpha}+q_{p,c}/\sqrt p}{\sqrt p\, b_p}\,
      L^m F(s_c+\alpha/L).$$
- `amplitude_bounds` and `symbol_error` quantify the change from
  $\sqrt p\, b_p$ to $\sqrt C$ and control the full conductor factor uniformly
  in $x,c$. The error in the latter is $O(1/\sqrt p)$.
- `TaylorData.uniform` gives a bound $K_{c,m,R}/L$ for the difference
  between this corrected vector and
  $v(x)=e^{-\alpha}\alpha^m a/\sqrt C$ for $|x|\le R$ and all sufficiently
  large primes. `TaylorData.tendstoUniformlyOn` gives uniform convergence.
  `TaylorData.remainder` gives an error $O(L^{-m-3/2})$ for the original
  feature after restoring the phase and scale.
- The factorization is supplied by `TaylorData.leading` for $m=0$,
  `TaylorData.at_zero` for $m=1$ at every critical-line zero, and
  `TaylorData.of_order` at the specified exact order.
  `order_eq`, `coefficient_ne_zero` and `TaylorData.intrinsic` supply an
  exact finite order and a nonzero scalar at every center, using the
  nonvanishing of zeta somewhere on the connected domain away from its pole.
  They do not compute the multiplicity of a numerical zero.

### Error calculation

Write $F(s)=(s-s_c)^m g(s)$ locally with $g(s_c)=a$. Analyticity gives
$|g(s)-a|\le B |s-s_c|$ in a fixed neighborhood. Put $M=2\pi R$ and
$D=2+4(\zeta(2)+4)$. Once $M/L$ is smaller than the radius of that
neighborhood, $L^m F(s_c+\alpha/L)=\alpha^m g(s_c+\alpha/L)$.
The exact conductor factor has modulus at most $4$ and differs from
$e^{-\alpha}/\sqrt C$ by at most $D/\sqrt p$. Consequently

$\sup_{|x|\le R}|q_{p,c}L^m\sqrt L\,\phi_{p,c}(x)-v(x)|
   \le M^m(4 B M/L+D|a|/\sqrt p)
   \le M^m(4 B M+2D|a|)/L.$

The last inequality uses $\log p\le2\sqrt p$. This retains the sign
of the oscillatory factor until the final norm bound.

## Window operators

[HilbertNuclearRankOne.lean](Analysis/HilbertNuclearRankOne.lean)
proves the trace-norm comparison from a two-term nuclear representation.
With $(u\otimes v)f=u\langle v,f\rangle$, expand the difference as
$(u-v)\otimes u+v\otimes(u-v)$. This gives

$$\|u\otimes u-v\otimes v\|_1
  \le (\|u\|_2+\|v\|_2)\|u-v\|_2.$$

[ParetoPrimeFeatureTraceNorm.lean](RH/ParetoPrimeFeatureTraceNorm.lean)
uses $K_{p,c,W}=\phi_{p,c}|_W\otimes\phi_{p,c}|_W$ on $L^2(W,dx)$.
The constant phase cancels in `scaled_compression_eq`. The factor
$e^{-2\pi i(x-y)}$ remains in the limiting integral kernel.

- On bounded measurable windows `TaylorData.vector_rate` and
  `TaylorData.traceNorm_rate` give the $O(1/L)$ vector and trace-norm errors.
  `TaylorData.traceNorm_tendsto` and `intrinsic_limit` prove
  $$\|L^{2m+1}K_{p,c,W}-v|_W\otimes v|_W\|_1\longrightarrow0.$$
- At $m=0$, `leading_vector_tendsto` and `leading_traceNorm_tendsto`
  need only $\operatorname{vol}(W)\ne\infty$. Dominated convergence uses
  $L|\phi_{p,c}|^2\le784$. There is no bounded-window rate asserted
  on an arbitrary unbounded set.
- At a critical zero the first-order vector uses $a=\zeta'(s_c)/s_c$
  and may vanish. The intrinsic profile has rank one on positive-measure
  windows. A null window gives the zero operator.

The estimates concern one actual prime-period feature. They imply no
simplicity, RH or sine-kernel assertion.
