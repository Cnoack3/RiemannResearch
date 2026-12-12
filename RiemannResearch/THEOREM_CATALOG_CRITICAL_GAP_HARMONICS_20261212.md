# Critical harmonics of consecutive zero gaps

All results below concern the ordered list of actual positive zero occurrences,
retaining analytic multiplicity. Write $L=\log T$, $N=N(T)$, and
$G_{j,r}=L(\gamma_{j+r+1}-\gamma_{j+r})/(2\pi)$. Both transforms use
the $N-d$ genuine starts (zero starts when $N\le d$) and denominator $N$.

$$
F_T(\xi)=\frac1N\sum_{0\le j<N-d}e^{i\sum_r\xi_rG_{j,r}},\qquad
R_T(\xi)=\frac1N\sum_{0\le j<N-d}\prod_{r<d}
\left(\frac{e^{i\gamma_{j+r+1}/L}}{e^{i\gamma_{j+r}/L}}\right)^{k_r},
\quad k_r=\left\lfloor\frac{L^2\xi_r}{2\pi}+\frac12\right\rfloor.
$$

## Established

* [InverseLogAnchoredGapTests](Analysis/InverseLogAnchoredGapTests.lean).
  For fixed $d$ and any proposed probability law $\mu$ on $\mathbb R^d$,
  `unfoldedBlockLaw_iff_rational_roundedRatios` requires only
  $R_T(q)\to\widehat\mu(q)$ for $q\in\mathbb Q^d$. The proof uses
  equicontinuity before rounding and accounts for the genuine-start normalization.
* [CriticalOrdinateLag](Analysis/CriticalOrdinateLag.lean).
  `eventually_all_span_lower` gives $2\pi d\le
  (\gamma_{j+d}-\gamma_j+C)L$ for every genuine start and lag at large $T$.
  It follows from the proved cumulative Riemann–von Mangoldt error.
  The exact sum of spans exchanges the last and first $d$ labels. Together
  they imply `scaled_span_mean_abs_tendsto` and its critical specialization
  `critical_span_mean_abs_tendsto`. For $d/L^2\to c$,
  $$\frac1N\sum_{j<N-d}\left|\frac{\gamma_{j+d}-\gamma_j}{L}-2\pi c\right|\to0.$$
* [CriticalGapBlockRounding](Analysis/CriticalGapBlockRounding.lean).
  `moving_ratioBlock_tendsto_one` permits $d=o(N)$ with
  $\sum|k_r|=o(L^2)$. At $d/L^2\to c$,
  `critical_constant_ratioBlock` gives $e^{2\pi i k c}$ for the
  constant integer power $k$. With ideal order $-1/2\le a<1/2$ in every
  coordinate, `critical_rounding_defect` gives the signed limit
  $R_T-F_T\to 1-e^{2\pi i a c}$.
  `uniformBlockRounding_iff` proves that uniform error over **all**
  $d\le D(T)$ and all $\xi$ vanishes exactly when $D(T)=o(L^2)$.
* [SharpGapBlockRounding](Analysis/SharpGapBlockRounding.lean).
  `blockRoundingError_le` retains the valid fraction and half the mean
  absolute span error. For one length $d=d(T)$ with $d/L^2\to c<\infty$,
  `worstBlockRoundingError_tendsto` gives the exact limit
  $$\sup_{\xi\in\mathbb R^{d(T)}} |R_T(\xi)-F_T(\xi)|
    \longrightarrow 2\sin\!\left(\frac{\pi}{2}\min(c,1)\right).$$
  The common ideal order $-1/2$ attains this limit for $c\le1$.
  For $c\ge1$ use $-1/(2c)$. Both round to zero in the stated convention.

* [UniformGapBlockRounding](Analysis/UniformGapBlockRounding.lean).
  The theorem `uniform_worstBlockRoundingError` gives one remainder
  converging to zero uniformly over **all** block lengths. Put
  $v_T(d)=(N-d)_+/N$. Then

  $$\sup_{d\ge 0}\left|\sup_{\xi\in\mathbb R^d}|R_T(\xi)-F_T(\xi)|
  -2 v_T(d)\sin\!\left(\frac{\pi}{2}\min\{d/L^2,1\}\right)\right|\to0.$$

  The proof bounds the mean absolute span deviation simultaneously for
  $m\le L^2$ using the cumulative count remainder and the telescoping
  boundary sum. Above this length, `prefix_chord_lower` uses the first
  $\lfloor L^2\rfloor$ coordinates and zero frequencies on the rest.
  The denominator remains $N$ throughout. For $d\ge N$ the exact error is zero.

## Open

The rational-frequency criterion still requires the actual limits for a
chosen target such as the sine-Palm gap law. The growing-span calculation
evaluates coherent tests and does not supply those fixed-block values.
