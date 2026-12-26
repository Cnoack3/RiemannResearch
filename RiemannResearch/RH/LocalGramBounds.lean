import Lean.Util.CollectAxioms
import RiemannResearch.RH.LocalGram
import RiemannResearch.RH.ParetoMultiPalm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit local Mellin Gram error

Source: page 13 of Fredholm Gaps and Prime Windows. The proof uses the
logarithmic mean between two nodes and the sine zero at their integer spacing.
-/

namespace RiemannResearch.RH.Pareto.ResidueMellin.LocalGram
noncomputable section

private theorem log_secant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (Real.log a - Real.log b) ≤ a - b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul (a / b) 1 b, div_mul_cancel₀ _ hb.ne', one_mul, mul_comm _ b] at h'
  exact h'

private theorem ordered_bound (m n : ℕ) {y R : ℝ}
    (hy : 0 < y) (hn : 0 < n) (hmn : n < m)
    (hmr : |(m : ℝ) - y| ≤ R) (hnr : |(n : ℝ) - y| ≤ R) :
    |Real.sinc (Real.pi * (y * Real.log ((m : ℝ) / y) -
      y * Real.log ((n : ℝ) / y)))| ≤ R / y := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_trans hn hmn)
  let d := Real.log (m : ℝ) - Real.log (n : ℝ)
  have hd : 0 < d := sub_pos.mpr (Real.log_lt_log hn' (Nat.cast_lt.mpr hmn))
  have hk : |y * d - ((m : ℝ) - n)| ≤ R * d := by
    have hl : (n : ℝ) * d ≤ (m : ℝ) - n := log_secant hm' hn'
    have hu : (m : ℝ) - n ≤ (m : ℝ) * d := by
      unfold d
      linarith only [log_secant hn' hm']
    rw [abs_le]
    constructor
    · linarith only [hu, mul_le_mul_of_nonneg_right (abs_le.mp hmr).2 hd.le]
    · linarith only [hl, mul_le_mul_of_nonneg_right (abs_le.mp hnr).1 hd.le]
  have hz : Real.sin (Real.pi * ((m : ℝ) - n)) = 0 := by
    rw [mul_comm]
    simpa using Real.sin_int_mul_pi ((m : ℤ) - n)
  have hp : 0 < Real.pi * (y * d) := mul_pos Real.pi_pos (mul_pos hy hd)
  have hs := Real.abs_sin_sub_sin_le (Real.pi * (y * d)) (Real.pi * ((m : ℝ) - n))
  rw [hz, sub_zero, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at hs
  rw [Real.log_div hm'.ne' hy.ne', Real.log_div hn'.ne' hy.ne', ← mul_sub,
    sub_sub_sub_cancel_right]
  change |Real.sinc (Real.pi * (y * d))| ≤ R / y
  rw [Real.sinc_of_ne_zero hp.ne', abs_div, abs_of_pos hp, div_le_div_iff₀ hp hy]
  calc
    _ ≤ Real.pi * (R * d) * y := mul_le_mul_of_nonneg_right
      (hs.trans (mul_le_mul_of_nonneg_left hk Real.pi_pos.le)) hy.le
    _ = _ := by ring

variable {ι : Type*} {y R : ℝ} {n : ι → ℕ}

theorem off_diagonal (hy : 0 < y) (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (hr : ∀ i, |(n i : ℝ) - y| ≤ R) {i j : ι} (hij : i ≠ j) :
    ‖sineEntry (freq y n i) (freq y n j)‖ ≤ R / y := by
  unfold sineEntry
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (hi.ne hij) with h | h
  · rw [← neg_sub (freq y n j) (freq y n i), mul_neg, Real.sinc_neg]
    exact ordered_bound _ _ hy (hn i) h (hr j) (hr i)
  · exact ordered_bound _ _ hy (hn j) h (hr i) (hr j)

variable [Fintype ι]

theorem probe_error (hy : 0 < y) (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (hr : ∀ i, |(n i : ℝ) - y| ≤ R) (a : ι → ℂ) {M : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ M) (i : ι) :
    ‖probe (freq y n) (signal (freq y n) a) i - a i‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (R / y * M) := by
  classical
  let z := freq y n
  let f (j : ι) := sineEntry (z i) (z j) * a j
  have hfi : f i = a i := by simp [f, sineEntry]
  rw [probe_signal]
  change ‖(∑ j, f j) - a i‖ ≤ _
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), hfi, add_sub_cancel_right]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, R / y * M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      rw [show f j = sineEntry (z i) (z j) * a j by rfl, norm_mul]
      have hb := off_diagonal hy hn hi hr (Ne.symm (Finset.mem_erase.mp hj).1)
      exact mul_le_mul hb (ha j) (norm_nonneg _) (le_trans (norm_nonneg _) hb)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul]

/-- Uniform inverse estimate in maximum norm on the observed coefficients. -/
theorem inverse_bound (hy : 0 < y) (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (hr : ∀ i, |(n i : ℝ) - y| ≤ R)
    (hc : ((Fintype.card ι - 1 : ℕ) : ℝ) * (R / y) < 1) (a : ι → ℂ) {ε : ℝ}
    (he : ∀ i, ‖probe (freq y n) (signal (freq y n) a) i‖ ≤ ε) (i : ι) :
    ‖a i‖ ≤ ε / (1 - ((Fintype.card ι - 1 : ℕ) : ℝ) * (R / y)) := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => ‖a j‖) ⟨i, Finset.mem_univ i⟩
  have ha (j : ι) : ‖a j‖ ≤ ‖a k‖ := hk j (Finset.mem_univ j)
  have herr := probe_error hy hn hi hr a ha k
  let b := probe (freq y n) (signal (freq y n) a) k
  have hb : ‖a k‖ ≤ ‖b‖ + ‖b - a k‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le b (b - a k)
  refine (ha i).trans ((le_div_iff₀ (sub_pos.mpr hc)).mpr ?_)
  have h := hb.trans (add_le_add (he k) herr)
  linarith only [h]


end
end RiemannResearch.RH.Pareto.ResidueMellin.LocalGram

run_cmd do
  for decl in [``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.off_diagonal,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.probe_error,
      ``RiemannResearch.RH.Pareto.ResidueMellin.LocalGram.inverse_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
