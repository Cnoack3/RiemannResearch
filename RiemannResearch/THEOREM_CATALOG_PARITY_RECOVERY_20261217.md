# Parity recovery and the Pareto projection residual

The observations are exact laws or Hilbert pairings. Identifiability
alone gives no error guarantee for inversion from a finite sample.

## Established results

* [ParityRecovery](Probability/ParityRecovery.lean) in
  `RiemannResearch.ParityRecovery` proves `parity_recovery`. Two probability
  laws on the nonnegative real line agree if their odd-floor probabilities
  agree for Lebesgue-almost every positive multiplier. No moment assumption
  occurs. The stronger `eq_of_response_ae_pos` treats arbitrary finite
  measures on the open positive half-line, with no hypothesis of equal mass.
  Normalization recovers the possible atom at zero for probability measures.
* Write $b(x)=\lfloor x\rfloor\bmod 2$. Integrating $b(u)-b(u/2)$ from
  zero to $x$ gives a periodic triangular primitive with first-period
  values $0,x-1,3-x,0$ on the four successive unit intervals. Dividing
  by $x$ gives a kernel supported in $[1,\infty)$, bounded by $1/x$.
  Its Mellin transform is analytic for $\Re s<1$ and positive at zero.
  Fubini on $\Re s=0$ uses only finite mass. Continuity cancels the
  isolated zeros before applying characteristic-function uniqueness to
  the log pushforwards. This alternative proof of the statement in
  *Integer Parts and Zeta* does not rely on RH or on a zero-free line.
* [ParetoScaleParity](RH/ParetoScaleParity.lean) in
  `RiemannResearch.RH.Pareto.ScaleParity` pairs the genuine Pareto vector
  $f$ with $b(nt)$, using $w_n=1/(n(n+1))$ on the physical sites $n\ge 1$.
  The exact signed series is `score_eq`. The two finite measures have
  masses $w_n f_n^+$ and $w_n f_n^-$, as expressed by `score_split`.
  The theorem `score_ae_zero_iff` separates every vector and
  `parity_total` proves density after removing any null set of scales.
* Write $r=1-P_V1$ for `limitResidual`, $D=\|r\|^2$ for
  `limitEnergy` and $B(t)=\sum_{n\ge1} w_n r_n b(nt)$.
  `reciprocal_packet_mem` and `residual_reciprocal` prove that the
  packet is legal and $B(1/m)=0$ for every positive integer $m$.
  The identities `score_left` and `residual_jump` give
  $B(1)=0$ and $B(1^-)=D$.
* For $t<1$ and $m(1-t)\le1$, the error packet
  $e_t(n)=b(nt)+b(n)-1$ vanishes on $1\le n\le m$.
  `residual_exact` retains $B(t)=D+\langle e_t,r\rangle$.
  `remainder_norm_sq`, `residual_bound` and `energy_le_score` give
  $\|e_t\|^2\le1/(m+1)$, $(B(t)-D)^2\le D/(m+1)$ and
  $D\le2B(t)+1/(m+1)$.

## RH equivalences and open estimate

The declarations `rh_iff_packet_mem` and `rh_iff_residual_score` make
almost-everywhere legality and vanishing of the signed response each
equivalent to RH. By `rh_iff_continuousAt_one`, continuity at the single
multiplier 1 is equivalent to RH. If RH fails, `eventual_gap_of_not_rh`
forces $B(t)>D/2>0$ throughout a sufficiently small interval immediately
to its left. The local criterion `rh_iff_frequently_small` requires only
$B(t)<\varepsilon$ arbitrarily close to one from below for every
$\varepsilon>0$.

**Open.** Prove this one-sided estimate for the actual residual independently
of RH. The reciprocal samples accumulate at zero, and the exact value at one
does not control the left limit.
