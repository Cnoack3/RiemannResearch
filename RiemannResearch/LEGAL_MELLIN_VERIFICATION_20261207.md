# Legal Mellin verification: 7 December 2026

Source: the user-provided [DPP Atlas](https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd), sequence 95, and the repository at `f7e8bb8aa52ebcabe0a5d7b3f96eafb6e33b7940`.

## Scope

This development verifies specific ingredients of the proposed infinite-rank and natural-composite slow-center limits. The full local trace-norm, regularized-Palm, and Fredholm limit theorem remains a paper proof. No Hilbert–Pólya construction, RH theorem, or GRH theorem is claimed here.

## Slow-center auxiliary traces

In [ParetoPrimePalmMovingCenter.lean](RH/ParetoPrimePalmMovingCenter.lean), `unfoldedOrdinary_slowCenter_eventually_window_le` proves an eventual uniform bound of 2 on every fixed bounded unfolded window, assuming only

\[N_j\to\infty,\qquad (1+|c_j|)/\log(N_j+1)\to0.\]

`unfoldedPalm_slowCenter_set_trace_tendsto` then proves convergence of the auxiliary reduced-Palm trace on every bounded measurable window W to

\[S_W=\int_W\bigl(1-\operatorname{sinc}^2(\pi x)\bigr)\,dx.\]

The proof derives a dominator from the microscopic Gram estimate and uses the existing pointwise auxiliary limit. It requires neither prime periods nor critical-zero centers. It concerns the auxiliary kernel.

## Sharp natural-LCM budget

Let L_j=lcm(1,...,j+4), N_j=L_j-1, h_j=log L_j, and t_j(x)=c+2πx/h_j. The existing `divisor_diagonal_exact` identifies the actual legal diagonal using the full physical inverse Gram. Write R_L for `divisorResponse L` and

\[b_j(x)=x^2R_{L_j}(t_j(x))/h_j^3.\]

At any fixed simple critical-line zero s₀=1/2+ic, [ParetoNaturalLCMTraceBudget.lean](RH/ParetoNaturalLCMTraceBudget.lean) defines and proves positivity of

\[C(c)=4\pi^2\left|\frac{\zeta'(s_0)}{s_0}\right|^2.\]

The declarations `lcm_simple_zero_sharp_relative`, `lcm_simple_zero_budget_bounded`, and `lcm_simple_zero_remainder_uniform` prove the uniform sharp expansion on every compact window. Budget boundedness is derived from the positive lower comparison and the actual legal-to-ordinary projection bound; it is not an additional hypothesis.

`lcm_simple_zero_trace_remainder` proves

\[\int_W A_j(x,x)\,dx-C(c)\int_W b_j(x)\,dx\longrightarrow0.\]

`lcm_simple_zero_trace_limit_iff` proves, for every real target D,

\[\int_W A_j(x,x)\,dx\to D\quad\Longleftrightarrow\quad\int_W b_j(x)\,dx\to D/C(c).\]

The exact scalar deficit criterion is `lcm_simple_zero_trace_deficit_limit_iff`. In particular, `lcm_simple_zero_trace_deficit_zero_iff` gives

\[\int_W Q_j(x,x)\,dx-\int_W A_j(x,x)\,dx\to0\quad\Longleftrightarrow\quad\int_W b_j(x)\,dx\to S_W/C(c).\]

`lcm_simple_zero_maximal_trace_deficit_iff` records the complementary target: budget decay to zero is equivalent to deficit tending to the entire auxiliary trace S_W.

The required nonzero budget limit is not supplied by these equivalences. No operator ordering between the legal and reduced-Palm kernels is assumed in the scalar criterion, and no trace-norm conclusion is inferred from it.

## Selecting a slow-center LCM subsequence

`exists_strictMono_lcm_schedule` handles arbitrary real centers c_j and arbitrary positive scales b_j. It constructs a strictly increasing index sequence n_j satisfying

\[(j+1)(1+|c_j|+1/b_j)\le\log L_{n_j},\]

and proves N_{n_j}→∞, (1+|c_j|)/log L_{n_j}→0, and (log L_{n_j})b_j→∞. No uniform positive lower bound on b_j is required. This formalizes the stage-selection step when b_j is the magnitude of a nonzero anchor jet; it does not prove the analytic legal-kernel limit.

## Actual finite-prefix coefficients

[MobiusCoefficientBounds.lean](RH/MobiusCoefficientBounds.lean) exposes the existing physical dual-coefficient and operator-norm bounds for reuse. The first-site Gram application now calls this common API.

[ParetoFinitePrefixCoefficientGrowth.lean](RH/ParetoFinitePrefixCoefficientGrowth.lean) first records exact signed finite Möbius recovery in `residuePrefix_coefficient_mobius`. It then proves, for the actual residue atoms g₂,...,gₙ₊₁,

\[\sum_{i<n}|a_i|\le2n(n+2)^2\left\|\sum_{i<n}a_i g_{i+2}\right\|_P\]

for real coefficients, and

\[\sum_{i<n}\|a_i\|\le4n(n+2)^2\left\|\sum_{i<n}a_i\,\operatorname{complexify}(g_{i+2})\right\|_P\]

for complex coefficients in the existing `ComplexThresholdHilbert`. The actual real/imaginary splitting is proved in `complexResiduePrefix_eq_parts`.

The bounds are cubic in maximum conductor. They do not establish the sharper exponent 3/2 stated in the paper. They supply polynomial coefficient control for a future smooth-tail proof; that analytic proof is not included here.

## Remaining formalization obligations

| Obligation | Current boundary |
| --- | --- |
| Uniform smooth physical mean and periodic Mellin tail | The coefficient bound is available; periodic primitive estimates and integration-by-parts bounds still need proofs. |
| Actual legal recovery vectors | Requires the quadrature estimate, the weighted Taylor limit, and the classical mean-square Mellin tail input. |
| Natural factorial/LCM/balanced divisor mesh | The paper sieve and prime-gap construction is not formalized here. |
| Band projection and polynomial jet deletion | Requires actual legal kernel convergence and the finite-jet Fourier-space identification. |
| Local trace-norm convergence | Existing nuclear rank-one series provide groundwork; no applicable general positive weak-plus-trace theorem was located in the bounded source audit. |
| Infinite Fredholm/DPP passage | Existing finite determinant and window-count laws do not themselves construct the nonempty infinite continuous limiting operator or law. |

The paper audit found no contradiction in the stated smooth-recovery argument. In particular, it does not require a uniform condition-number bound on the complete inverse Gram. The entries above describe formal proof work still required, rather than extra assumptions that may be silently inserted.

## Verification evidence

The initial Bazel/BuildBuddy check `job_Z1q2OhBEjdQzaagg58SMCp6eDGLZFG9I` succeeded in 127.810 seconds. Its axiom guard audited ten existing declarations spanning the actual divisor identity, zero-trace criterion, auxiliary slow-center convergence, finite legal Palm regularization, and fixed-window trace escape. The permitted foundations were exactly `propext`, `Classical.choice`, and `Quot.sound`.

The combined new-source candidate `job_7qjk0ejfqJXKcAp0dbDKgtFG6TH7G4-9` passed Bazel/BuildBuddy in 105.406 seconds, with code SHA-256 `55f842c8fc6b38a8d6a0989c2cd59858861a82420c7b6e0a5bdfbe34d8596d9a`. The integrated-module check and axiom guard `job_hlRGtjtSjo0suA_sXIrHFJ699SjecRK3` succeeded in 203.809 seconds ([BuildBuddy invocation](https://app.buildbuddy.io/invocation/2a02b42f-abf1-4365-b03c-8f8a7c4ada82)). It audited 30 declarations: 19 newly public theorems, the updated first-site consumer, and the ten baseline declarations. Every dependency belonged to the permitted foundation set above. The final managed publication receipt is recorded with the task result. A source snippet or focused module check is not a full-project build; publication requires the managed checkpoint's successful validation of the complete project and any integrated upstream source.
