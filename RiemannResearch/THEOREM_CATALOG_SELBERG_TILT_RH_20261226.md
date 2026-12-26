# The inclusive Selberg tilt and the critical line

[SelbergTiltRH.lean](Analysis/SelbergTiltRH.lean) works in
`RiemannResearch.Analysis.ActualZeroOrdinate`. Write $N(T)$ for the number
of nontrivial zero occurrences with $0<\gamma\le T$. The inclusive count
$N_+(\sigma,T)$ keeps those with $\beta\ge\sigma$, with their multiplicities.
For $N(T)>0$ set

$$
F_b(T,y)=e^{by}\frac{N_+(1/2+y/\log T,T)}{N(T)}.
$$

## Conditional research reduction

**Open input** — `RiemannHypothesis`. No simplicity or density estimate is needed.

- `normalizedSelbergTilt_eq_of_RH` gives $F_b(T,y)=\mathbf 1_{\{0\}}(y)$
  for every real $b$ and $y\ge0$. The lemma
  `one_lt_height_of_count_pos` gives $T>1$. Under RH the inclusive cut
  keeps all occurrences at $y=0$ and none at $y>0$.
- `normalizedSelbergTilt_max_of_RH` gives the unique maximum $1$ at
  $y=0$, including for $b=1/4$ and $b=169/210$.
- `quarter_tilt_lt_of_RH` gives $F_{1/4}(T,y)<271749/1000000$ for every
  $y>0$. The earlier [density estimate](Analysis/SelbergLamzouriTilt.lean)
  uses separate analytic inputs and applies at sufficiently large heights.

## Established equivalence

`frequently_normalizedSelbergTilt_zero_iff_RH` proves that, for any one
fixed $y>0$ and any real-valued function $b(T)$, exact vanishing of
$F_{b(T)}(T,y)$ at arbitrarily large heights is equivalent to RH.

Indeed, $N(T)$ is eventually positive and the exponential never vanishes.
A zero at $\beta>1/2$ with positive ordinate $\gamma$ would contribute
at every $T\ge\gamma$ with $\log T>y/(\beta-1/2)$. Reflection rules out
$\beta<1/2$ as well. The equivalence uses exact vanishing. The numerical
upper bound alone does not supply this step.
