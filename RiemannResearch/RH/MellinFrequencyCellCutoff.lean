import RiemannResearch.RH.MellinFrequencyLogUpper
import RiemannResearch.Analysis.MellinStepSeries
import RiemannResearch.Analysis.WeightedComplexPairing
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# High-frequency cell cancellation in the legal Mellin prefix

At s=1/2+it the integral on the jth physical cell has exact coefficient
(j^(-s) - (j+1)^(-s))/s. The Pareto dual square cost of cells up to floor(t)
is bounded after division by |s|². Beyond that point Cauchy–Schwarz costs
only log(X/Y), where Y=floor(t)+1 and X=max(Y,(n+1)^3).

The resulting height-sensitive diagonal estimate is uniform in the rank.
It applies to the finite legal Mellin kernel at every real frequency t≥1.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace RiemannResearch.RH.Pareto.MellinFrequency
open RiemannResearch.Analysis.Cesaro RiemannResearch.Analysis.WeightedPairing

/-- Taking endpoint norms of the exact signed first difference bounds
the dual cell energy without a factor |s|². -/
theorem critical_cell_dual_le (t : ℝ) (k : ℕ) :
    ‖mellinFirst (criticalPoint t) (k + 1)‖ ^ 2 / paretoWeight k ≤ 4 * ((k : ℝ) + 2) := by
  let a : ℝ := (k : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hn (y : ℝ) (hy : 0 < y) : ‖(y : ℂ) ^ (-criticalPoint t)‖ = 1 / Real.sqrt y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.neg_re, criticalPoint_re,
      Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, one_div]
  have hdiff : ‖mellinFirst (criticalPoint t) (k + 1)‖ ≤ 2 / Real.sqrt a := by
    change ‖((k+1 : ℕ) : ℂ)^(-criticalPoint t) - ((k+1+1 : ℕ) : ℂ)^(-criticalPoint t)‖ ≤ _
    have he1 : ((k+1 : ℕ) : ℂ) = (a : ℂ) := by simp [a]
    have he2 : ((k+1+1 : ℕ) : ℂ) = ((a+1 : ℝ) : ℂ) := by simp [a]
    rw [he1, he2]
    apply (norm_sub_le _ _).trans
    rw [hn a ha, hn (a + 1) (by positivity)]
    have hl := one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha)
      (Real.sqrt_le_sqrt (show a ≤ a + 1 by linarith))
    exact (add_le_add le_rfl hl).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  rw [div_pow, Real.sq_sqrt ha.le] at hsq
  have h := (le_div_iff₀ ha).mp hsq
  calc
    _ = (‖mellinFirst (criticalPoint t) (k + 1)‖ ^ 2 * a) * ((k : ℝ) + 2) := by
      simp only [paretoWeight, div_div_eq_mul_div, div_one, a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num at h; exact h) (by positivity)

private theorem critical_prefix_sum_le (t : ℝ) (H : ℕ) (v : ℕ → ℂ) {N : ℝ} (hN : 0 ≤ N)
    (hE : HasSum (fun k => paretoWeight k * ‖v (k + 1)‖ ^ 2) (N ^ 2)) :
    ‖∑ k ∈ Finset.range H, mellinFirst (criticalPoint t) (k + 1) * v (k + 1)‖ ≤
      (2 * ((H : ℝ) + 1)) * N := by
  let b (k : ℕ) := mellinFirst (criticalPoint t) (k + 1)
  have hb : (∑ k ∈ Finset.range H, ‖b k‖ ^ 2 / paretoWeight k) ≤
      (2 * ((H : ℝ) + 1)) ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.range H, 4 * ((H : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : (k : ℝ) + 1 ≤ (H : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        exact (critical_cell_dual_le t k).trans (by linarith)
      _ ≤ _ := by simp; nlinarith [Nat.cast_nonneg (α := ℝ) H]
  have he := sum_le_hasSum (Finset.range H)
    (fun k _ => mul_nonneg (paretoWeight_pos k).le (sq_nonneg ‖v (k + 1)‖)) hE
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact (finite_pairing_norm_sq_le paretoWeight paretoWeight_pos b (fun k => v (k + 1))
    (Finset.range H)).trans (mul_le_mul hb he
      (Finset.sum_nonneg fun k _ => mul_nonneg (paretoWeight_pos k).le (sq_nonneg _)) (sq_nonneg _))

/-- Exact physical splitting at floor(t)+1 followed by a cubic or larger tail cutoff. -/
theorem legal_diagonal_height_log_upper (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (kernel n t t).re ≤
      (Real.sqrt (max (3 * Real.log ((n : ℝ) + 1) - Real.log t) 0) + 12) ^ 2 := by
  let a : ℝ := (n : ℝ) + 1
  let H : ℕ := ⌊t⌋₊
  let Y : ℝ := (H : ℝ) + 1
  let X := max (a ^ 3) Y
  let C := 2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)
  let s := criticalPoint t
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) H]
  have hY0 := zero_lt_one.trans_le hY
  have ht0 := zero_lt_one.trans_le ht
  have hYX : Y ≤ X := le_max_right _ _
  have hAX : a ^ 3 ≤ X := le_max_left _ _
  have htY : t ≤ Y := (Nat.lt_floor_add_one t).le
  have hnorm : t ≤ ‖s‖ := by
    have him : s.im = t := by simp [s, criticalPoint, Complex.mul_im]
    rw [← him]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hYnorm : Y ≤ 2 * ‖s‖ := by
    have hfloor : (H : ℝ) ≤ t := Nat.floor_le ht0.le
    dsimp only [Y]
    linarith only [hfloor, ht, hnorm]
  have hlog : Real.log (X / Y) ≤ max (3 * Real.log a - Real.log t) 0 := by
    rw [Real.log_div (hY0.trans_le hYX).ne' hY0.ne']
    by_cases h : a ^ 3 ≤ Y
    · rw [show X = Y from max_eq_right h, sub_self]
      exact le_max_right _ _
    · rw [show X = a ^ 3 from max_eq_left (le_of_not_ge h), Real.log_pow]
      exact (sub_le_sub_left (Real.log_le_log ht0 htY) _).trans (le_max_left _ _)
  have htail : 2 * C / Real.sqrt X ≤ 8 := cubic_tail_factor_le n hAX
  apply legal_diagonal_of_complex_step_bound n t (by positivity)
  intro v N hN hv hen
  obtain ⟨hW, hE⟩ := complexStep_memLp_energy hen
  let F (x : ℝ) := v ⌊x⌋₊ * (x : ℂ) ^ (-s - 1)
  have hi : IntegrableOn F (Ioi 1) :=
    complexStepMellin_integrable_of_bounded v (C * N) hv s
      (by dsimp [s]; rw [criticalPoint_re]; norm_num)
  have he : (∫ x in Ioi 1, F x) =
      (∑ k ∈ Finset.range H, mellinFirst s (k + 1) * v (k + 1)) / s + ∫ x in Ioi Y, F x := by
    have h := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hY))
    rw [show (∫ x in (1 : ℝ)..Y, F x) = _ from
      complexStepMellin_prefix v s (criticalPoint_ne_zero t) H hi] at h
    exact h.symm
  have hhead : ‖(∑ k ∈ Finset.range H, mellinFirst s (k + 1) * v (k + 1)) / s‖ ≤ 4 * N := by
    rw [norm_div, div_le_iff₀ (ht0.trans_le hnorm)]
    exact (critical_prefix_sum_le t H v hN hen).trans (by
      change (2 * Y) * N ≤ 4 * N * ‖s‖
      nlinarith only [mul_le_mul_of_nonneg_right hYnorm hN])
  have htailN : 2 * (C * N) / Real.sqrt X ≤ 8 * N := by
    calc
      2 * (C * N) / Real.sqrt X = (2 * C / Real.sqrt X) * N := by ring
      _ ≤ 8 * N := mul_le_mul_of_nonneg_right htail hN
  have hrem := critical_complex_step_tail_bound v hv hN hW hE.le t hY hYX
  change ‖∫ x in Ioi 1, F x‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  have hband := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hN
  change ‖∫ x in Ioi Y, F x‖ ≤ N * Real.sqrt (Real.log (X / Y)) + 2 * (C * N) / Real.sqrt X at hrem
  change _ ≤ (Real.sqrt (max (3 * Real.log a - Real.log t) 0) + 12) * N
  linarith only [hhead, hrem, htailN, hband]

end RiemannResearch.RH.Pareto.MellinFrequency
