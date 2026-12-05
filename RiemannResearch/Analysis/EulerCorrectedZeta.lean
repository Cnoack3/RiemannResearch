/-
Copyright the PrimeNumberTheoremAnd contributors. Modified 2026 by Anthropic PBC.
Released under Apache 2.0 license as described in the file LICENSE.
The proofs of the finite derivative and the logarithmic integral estimate
adapt the corresponding steps in the vendored FromPNTPlus.ZetaBounds.
-/
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ZetaBounds

/-!
# Euler truncation at a prescribed integer

Let Z_N(s) be the finite Dirichlet sum through N plus N^(1-s)/(s-1).
On Re s ≥ 1/2 away from the pole, the value error is at most
(1 + 2 ‖s‖) N^(-Re s) and the derivative error is at most
10 (1 + ‖s‖) (1 + log N) N^(-Re s). The exponent depends on the point.
This dependence matters when the row kernel grows like N^(Re s-1/2).

We use the Euler summation formula and its derivative in
FromPNTPlus.ZetaBounds. In the centered convention the value remainder
is -N^(-s)/2 plus s times the integral of
(floor x + 1/2 - x) x^(-s-1) over (N,∞). The logarithmic integral in
the derivative is bounded at the *same prescribed N*. The estimates
apply to every N ≥ 1 and are independent of any zero hypothesis.

See [DLMF 25.2.8](https://dlmf.nist.gov/25.2.E8) for Euler summation.
-/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.EulerCorrectedZeta

/-- The finite Dirichlet sum through N and its integral correction.
The summand at index zero vanishes for Re s > 0. -/
def zetaApprox (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- (N : ℂ) ^ (1 - s)) / (1 - s)

theorem zetaApprox_eq (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    zetaApprox N s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) := by
  have hz : s ≠ 0 := by intro h; simp [h] at hs
  have hf : (Finset.range (N + 1)).erase 0 = Finset.Icc 1 N := by
    ext k
    simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  have h := Finset.sum_erase_add (Finset.range (N + 1)) (fun n : ℕ => 1 / (n : ℂ) ^ s)
    (Finset.mem_range.mpr (show 0 < N + 1 by omega))
  simp [hf, Complex.zero_cpow hz] at h
  have htail : (- (N : ℂ) ^ (1 - s)) / (1 - s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [show (s - 1) = -(1 - s) by ring, div_neg, neg_div]
  unfold zetaApprox
  rw [htail]
  simp only [one_div, Complex.cpow_neg]
  rw [h]

/-- An explicitly finite derivative of the corrected polynomial. -/
def zetaApproxDeriv (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n) +
    (-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2 + Real.log N * (N : ℂ) ^ (1 - s) / (1 - s))

theorem hasDerivAt_zetaApprox {N : ℕ} (_hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HasDerivAt (zetaApprox N) (zetaApproxDeriv N s) s := by
  unfold zetaApprox zetaApproxDeriv
  apply HasDerivAt.fun_sum ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact hs1.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp

theorem deriv_zetaApprox {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv (zetaApprox N) s = zetaApproxDeriv N s := (hasDerivAt_zetaApprox hN hs hs1).deriv

theorem differentiableAt_zetaApprox {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (zetaApprox N) s := (hasDerivAt_zetaApprox hN hs hs1).differentiableAt

theorem analyticAt_zetaApprox {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (zetaApprox N) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [isOpen_aux.mem_nhds (show s ≠ 1 ∧ 0 < s.re from ⟨hs1,hs⟩)] with z hz
  exact differentiableAt_zetaApprox hN hz.2 hz.1

private def centered (N : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1)

private def centeredLog (N : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * (-Real.log x)

private theorem value_identity {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - zetaApprox N s = -(N : ℂ) ^ (-s) / 2 + s * centered N s := by
  rw [← Zeta0EqZeta hN hs hs1, riemannZeta0_apply]
  unfold zetaApprox centered
  rw [show -(s + 1) = -s - 1 by ring]
  ring

private theorem deriv_identity {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s - deriv (zetaApprox N) s =
      Real.log N * (N : ℂ) ^ (-s) / 2 + (centered N s + s * centeredLog N s) := by
  rw [← DerivZeta0EqDerivZeta hN hs hs1, (HasDerivAtZeta0 hN hs hs1).deriv,
    deriv_zetaApprox hN hs hs1]
  unfold ζ₀' zetaApproxDeriv centered centeredLog
  ring

private theorem centered_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖centered N s‖ ≤ 2 * (N : ℝ)^(-s.re) := by
  have hp : 0 < s.re := by linarith
  have hi := ZetaBnd_aux1b N hN (t := s.im) hp
  rw [Complex.re_add_im] at hi
  simp only [div_cpow_eq_cpow_neg, show -(s + 1) = -s - 1 by ring] at hi
  apply hi.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_nonneg (show 0 ≤ (N : ℝ)^(-s.re) by positivity)
    (show 0 ≤ 2*s.re - 1 by linarith)]

private theorem norm_centeredLog {N : ℕ} (hN : 1 ≤ N) {σ t : ℝ} (hσ : 0 < σ) :
    ‖centeredLog N (σ + t * I)‖ ≤
      1 / σ^2 * (N:ℝ)^(-σ) + 1 / σ * (N:ℝ)^(-σ) * Real.log N := by
  let s : ℂ := σ + t * I
  change ‖centeredLog N s‖ ≤ _
  unfold centeredLog
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x : ℝ) in Ioi (N : ℝ), ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x : ℝ) in Ioi (N : ℝ), |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (hN'.trans hx.le)
    _ ≤ ∫ (x : ℝ) in Ioi (N : ℝ), x ^ (-σ - 1) * x.log := by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        change (N:ℝ) < x at hx
        exact DerivUpperBnd_aux7_2 (hN'.trans hx.le)
      · exact DerivUpperBnd_aux7_5 hσ hN'
      · exact DerivUpperBnd_aux7_4 hσ hN'
    _ = _ := DerivUpperBnd_aux7_integral_eq hN' hσ

private theorem centeredLog_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖centeredLog N s‖ ≤ (4 + 2 * Real.log N) * (N : ℝ)^(-s.re) := by
  have hp : 0 < s.re := by linarith
  have hi := norm_centeredLog hN (t := s.im) hp
  rw [Complex.re_add_im] at hi
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : (1:ℝ)/s.re ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have h2 : (1:ℝ)/s.re^2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  apply hi.trans
  calc
    _ ≤ 4 * (N:ℝ)^(-s.re) + 2 * (N:ℝ)^(-s.re) * Real.log N := by gcongr
    _ = _ := by ring

private theorem norm_head {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ‖(N : ℂ)^(-s)‖ = (N : ℝ)^(-s.re) :=
  Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega)) (-s)

theorem value_error {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - zetaApprox N s‖ ≤ (1 + 2 * ‖s‖) * (N : ℝ)^(-s.re) := by
  rw [value_identity hN (by linarith) hs1]
  calc
    _ ≤ ‖-(N : ℂ)^(-s) / 2‖ + ‖s * centered N s‖ := norm_add_le _ _
    _ = (N:ℝ)^(-s.re)/2 + ‖s‖ * ‖centered N s‖ := by
      rw [norm_div, norm_neg, norm_head hN, norm_mul]
      norm_num
    _ ≤ (N:ℝ)^(-s.re)/2 + ‖s‖ * (2 * (N:ℝ)^(-s.re)) := by
      gcongr
      exact centered_le hN hs
    _ ≤ _ := by nlinarith [show 0 ≤ (N:ℝ)^(-s.re) by positivity]

theorem deriv_error {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) :
    ‖deriv riemannZeta s - deriv (zetaApprox N) s‖ ≤
      10 * (1 + ‖s‖) * (1 + Real.log (N:ℝ)) * (N:ℝ)^(-s.re) := by
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [deriv_identity hN (by linarith) hs1]
  calc
    _ ≤ ‖Real.log N * (N:ℂ)^(-s) / 2‖ + (‖centered N s‖ + ‖s * centeredLog N s‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ = Real.log N * (N:ℝ)^(-s.re)/2 + (‖centered N s‖ + ‖s‖ * ‖centeredLog N s‖) := by
      rw [norm_div, norm_mul, norm_head hN, Complex.norm_of_nonneg hlog, norm_mul]
      norm_num
    _ ≤ Real.log N * (N:ℝ)^(-s.re)/2 +
        (2 * (N:ℝ)^(-s.re) + ‖s‖ * ((4 + 2 * Real.log N) * (N:ℝ)^(-s.re))) := by
      have h1 := centered_le hN hs
      have h2 := centeredLog_le hN hs
      gcongr
    _ = (Real.log N/2 + 2 + ‖s‖ * (4 + 2 * Real.log N)) * (N:ℝ)^(-s.re) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) hlog]

/-- info: 'RiemannResearch.Analysis.EulerCorrectedZeta.deriv_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_error
end RiemannResearch.Analysis.EulerCorrectedZeta
