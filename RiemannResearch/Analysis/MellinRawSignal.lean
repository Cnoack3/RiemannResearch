import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.MellinAdjacent
import RiemannResearch.Analysis.MellinWheelCrossing
import RiemannResearch.Analysis.TwinEulerSurplus
import RiemannResearch.Analysis.GallagherCRTMean
import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Adjacent test using the actual signed residual alone
Use the first pair of blocks unless the cutoff moves. In this case
the second pair shares a common wheel. Only the normalization drifts.
-/

namespace RiemannResearch.Analysis.MellinTwinResidual
noncomputable section
open Filter Finset CalibratedTwins Gallagher

theorem weight_bounds {y : ℕ} (hy : 1 ≤ y) : 0 ≤ weight y ∧ weight y ≤ y := by
  refine ⟨by unfold weight; positivity, ?_⟩
  induction y, hy using Nat.le_induction with
  | base =>
    have he : primesThrough 1 = ∅ := by
      ext p
      have := p.property.two_le
      simp [mem_primesThrough, show ¬ p.val ≤ 1 by omega]
    simp [weight, he, period, slots]
  | succ y hy ih =>
    by_cases hp : (y + 1).Prime
    · let p : Nat.Primes := ⟨y + 1, hp⟩
      have he : primesThrough (y + 1) = insert p (primesThrough y) := by
        ext q
        simp only [mem_primesThrough, mem_insert]
        rw [show q = p ↔ q.val = y + 1 from Subtype.ext_iff]
        omega
      have hn : p ∉ primesThrough y := by
        intro h
        exact Nat.not_succ_le_self y ((mem_primesThrough p y).mp h)
      have hw : weight (y + 1) = (↑(y + 1 : ℕ) / (y : ℝ)) * weight y := by
        unfold weight period slots
        rw [he, prod_insert hn, prod_insert hn, show p.val = y + 1 by rfl, Nat.add_sub_cancel,
          Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
      have hj : 0 < (y : ℝ) := by positivity
      rw [hw]
      exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (↑(y + 1 : ℕ) / (y : ℝ)))).trans_eq
        (div_mul_cancel₀ _ hj.ne')
    · have he : primesThrough (y + 1) = primesThrough y := by
        ext q
        have hne : q.val ≠ y + 1 := fun h => hp (h ▸ q.property)
        simp only [mem_primesThrough]
        omega
      unfold weight at ih ⊢
      rw [he]
      exact ih.trans (by exact_mod_cast Nat.le_succ y)

theorem log_step {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    a * (Real.log b - Real.log a) ≤ (b : ℝ) - a := by
  have h₁ : (0 : ℝ) < a := by positivity
  have h₂ : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have hf := mul_le_mul_of_nonneg_left h h₁.le
  rwa [mul_sub (a : ℝ) (_ / _) _, mul_div_cancel₀ _ h₁.ne', mul_one] at hf

theorem cutoff_mono : Monotone logCut := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha, logCut]
  apply Nat.floor_mono
  apply Real.sqrt_le_sqrt
  exact Real.log_le_log (by positivity) (by exact_mod_cast hab)

theorem no_double_jump {X : ℕ} (hx : 1 < X) (h : logCut (X + 1) ≠ logCut X) :
    logCut (2 * X + 1) = logCut (2 * X) := by
  by_contra hn
  have h₁ := cutoff_mono (show X ≤ X + 1 by omega)
  have h₂ := cutoff_mono (show X + 1 ≤ 2 * X by omega)
  have h₃ := cutoff_mono (show 2 * X ≤ 2 * X + 1 by omega)
  have h₄ : (logCut X : ℝ) + 2 ≤ logCut (2 * X + 1) := by
    exact_mod_cast (show logCut X + 2 ≤ logCut (2 * X + 1) by omega)
  have h₅ : Real.log X < ((logCut X : ℝ) + 1) ^ 2 := by
    have hs : Real.sqrt (Real.log X) < (logCut X : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith [Real.sq_sqrt (Real.log_natCast_nonneg X), Real.sqrt_nonneg (Real.log X)]
  have h₆ : Real.log (↑(2 * X + 1 : ℕ)) - Real.log X ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (X : ℝ))
    apply (log_step (by omega : 0 < X) (by omega : X ≤ 2 * X + 1)).trans
    push_cast
    linarith [show (1 : ℝ) < X by exact_mod_cast hx]
  nlinarith [logCut_sq (2 * X + 1), Nat.cast_nonneg (α := ℝ) (logCut X)]

def height (t : ℕ) : ℝ := weight (logCut t) / Real.log t

theorem height_eq (m : ℕ → ℕ) {t : ℕ} (ht : 1 < t) (hm : m t ≤ t) :
    scaled m t = pairSum (logCut t) (height t) t := by
  rw [scaled_eq m ht hm, pairSum]
  apply sum_congr rfl
  intro n _
  simp only [base, wheel, mask, height, ite_div, zero_div]

theorem height_bounds {t : ℕ} (ht : 1 < t) (hy : 6 ≤ logCut t) :
    0 ≤ height t ∧ height t ≤ 1 / 4 := by
  have hl := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast ht)
  have hv := weight_bounds (by omega : 1 ≤ logCut t)
  refine ⟨div_nonneg hv.1 hl.le, (div_le_iff₀ hl).mpr ?_⟩
  nlinarith [logCut_sq t, show (6 : ℝ) ≤ logCut t by exact_mod_cast hy, hv.2]

theorem drift_bound {t : ℕ} (ht : 1 < t) (hy : 6 ≤ logCut t)
    (he : logCut (t + 1) = logCut t) :
    ((t : ℝ) + 1) * (2 * |height (t + 1) - height t|) < 1 / 16 := by
  have h₀ : (1 : ℝ) < t := by exact_mod_cast ht
  have hl := Real.log_pos h₀
  have hl' : Real.log t ≤ Real.log (↑(t + 1 : ℕ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ t)
  have hp := hl.trans_le hl'
  obtain ⟨hv,hvy⟩ := weight_bounds (by omega : 1 ≤ logCut t)
  have hh : height (t + 1) ≤ height t := by
    rw [height, he]
    exact div_le_div_of_nonneg_left hv hl hl'
  rw [abs_of_nonpos (sub_nonpos.mpr hh), neg_sub, height, height, he]
  have hs := log_step (by omega : 0 < t) (Nat.le_succ t)
  rw [show (↑(t + 1 : ℕ) : ℝ) - t = 1 by push_cast; ring] at hs
  have hu : ((t : ℝ) + 1) * (Real.log (↑(t + 1 : ℕ)) - Real.log t) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) + 1 ≤ 2 * t)
      (sub_nonneg.mpr hl')]
  have h₁ : 6 * (logCut t : ℝ) ≤ Real.log t := by
    nlinarith [logCut_sq t, show (6 : ℝ) ≤ logCut t by exact_mod_cast hy]
  have h₂ : 36 ≤ Real.log (↑(t + 1 : ℕ)) := by
    linarith [show (6 : ℝ) ≤ logCut t by exact_mod_cast hy]
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) hl.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hv, h₃, hvy,
    show (6 : ℝ) ≤ logCut t by exact_mod_cast hy]

theorem pair_drift (t y : ℕ) {h k : ℝ} (hh : 0 ≤ h ∧ h ≤ 1 / 4)
    (hk : 0 ≤ k ∧ k ≤ 1 / 4) :
    |pairSum y h t - pairSum y k t| ≤ (t : ℝ) * (2 * |h - k|) := by
  have hu (n : ℕ) {u : ℝ} (h' : 0 ≤ u ∧ u ≤ 1 / 4) : |mask y u n| ≤ 1 := by
    rw [abs_le, mask, indicator]
    split_ifs <;> constructor <;> linarith
  have hd (n : ℕ) : |mask y h n - mask y k n| ≤ |h - k| := by
    unfold mask
    split_ifs
    · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    · simp
  rw [pairSum, pairSum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∑ _n ∈ Ioc t (2 * t), 2 * |h - k| = (t : ℝ) * (2 * |h - k|) := by
    rw [sum_const, Nat.card_Ioc, show 2 * t - t = t by omega, nsmul_eq_mul]
  rw [← hs]
  apply sum_le_sum
  intro n _
  rw [show mask y h n * mask y h (n + 2) - mask y k n * mask y k (n + 2) =
        (mask y h n - mask y k n) * mask y h (n + 2) +
        mask y k n * (mask y h (n + 2) - mask y k (n + 2)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (hd n) (hu (n + 2) hh) (abs_nonneg _) (abs_nonneg _)
  have h₂ := mul_le_mul (hu n hk) (hd (n + 2)) (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂]

theorem next_error (m : ℕ → ℕ) {t : ℕ} (ht : 1 < t) (hy : 6 ≤ logCut t)
    (he : logCut (t + 1) = logCut t) (hm : m (t + 1) ≤ t + 1) :
    |scaled m (t + 1) - pairSum (logCut t) (height t) (t + 1)| < 1 / 16 := by
  rw [height_eq m (by omega) hm, he]
  have hd := pair_drift (t + 1) (logCut t)
    (height_bounds (by omega : 1 < t + 1) (by omega)) (height_bounds ht hy)
  rw [Nat.cast_add, Nat.cast_one] at hd
  exact hd.trans_lt (drift_bound ht hy he)

def rawDiff (m : ℕ → ℕ) (X : ℕ) : ℝ :=
  if logCut (X + 1) = logCut X then scaled m (X + 1) - scaled m X
  else scaled m (2 * X) - scaled m (2 * X + 1)

theorem raw_test (m : ℕ → ℕ) {X : ℕ} (hx : 1 < X) (hr : X % 3 = 2)
    (hy : 6 ≤ logCut X) (hm : ∀ t ≥ X, m t ≤ t) :
    1 / 2 < rawDiff m X ↔ (2 * X + 1).Prime ∧ (2 * X + 3).Prime := by
  have hlo := logCut_le X
  unfold rawDiff
  split
  next he =>
    obtain ⟨hl,hu⟩ := height_bounds hx hy
    apply pair_robust (by omega : logCut X < 2 * X + 1) hl hu
    rw [← (adjacent (by omega : 3 ≤ logCut X) hlo hr (height X)).1, height_eq m hx (hm X le_rfl),
      sub_sub_sub_cancel_right]
    exact next_error m hx hy he (hm _ (by omega))
  next he =>
    have hx' : 1 < 2 * X := by omega
    have hy' := hy.trans (cutoff_mono (by omega : X ≤ 2 * X))
    have hw : logCut (2 * X) ≤ X := by
      by_contra h
      have hl : (X : ℝ) + 1 ≤ logCut (2 * X) := by
        exact_mod_cast (show X + 1 ≤ logCut (2 * X) by omega)
      have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (↑(2 * X : ℕ) : ℝ))
      have hs := logCut_sq (2 * X)
      push_cast at hb hs
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    obtain ⟨hl,hu⟩ := height_bounds hx' hy'
    apply pair_robust (by omega : logCut (2 * X) < 2 * X + 1) hl hu
    rw [← (adjacent (by omega : 3 ≤ logCut (2 * X)) hw hr (height (2 * X))).2,
      height_eq m hx' (hm _ (by omega)), sub_sub_sub_cancel_left, abs_sub_comm]
    exact next_error m hx' hy' (no_double_jump hx he) (hm _ (by omega))

theorem raw_iff (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, X % 3 = 2 ∧ 1 / 2 < rawDiff m X := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 hm
  have he : ∀ᶠ X : ℕ in atTop,
      (X % 3 = 2 ∧ 1 / 2 < difference m X 3 (1 / 4)) ↔
      (X % 3 = 2 ∧ 1 / 2 < rawDiff m X) := by
    filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3,
      logCut_top.eventually (eventually_ge_atTop 6)] with X hk hx hy
    by_cases hr : X % 3 = 2
    · rw [raw_test m (by omega) hr hy (fun t ht => hK t (by omega))]
      apply and_congr_right
      intro _
      exact moving_test m le_rfl hx hr (hK X hk) (hK _ (by omega))
        (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl (by norm_num)
    · simp [hr]
  rw [adjacent_iff m hm]
  exact ⟨fun h => (h.and_eventually he).mono fun _ p => p.2.mp p.1,
    fun h => (h.and_eventually he).mono fun _ p => p.2.mpr p.1⟩

end
end RiemannResearch.Analysis.MellinTwinResidual

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinTwinResidual.weight_bounds,
      ``RiemannResearch.Analysis.MellinTwinResidual.log_step,
      ``RiemannResearch.Analysis.MellinTwinResidual.cutoff_mono,
      ``RiemannResearch.Analysis.MellinTwinResidual.no_double_jump,
      ``RiemannResearch.Analysis.MellinTwinResidual.height_eq,
      ``RiemannResearch.Analysis.MellinTwinResidual.height_bounds,
      ``RiemannResearch.Analysis.MellinTwinResidual.drift_bound,
      ``RiemannResearch.Analysis.MellinTwinResidual.pair_drift,
      ``RiemannResearch.Analysis.MellinTwinResidual.next_error,
      ``RiemannResearch.Analysis.MellinTwinResidual.raw_test,
      ``RiemannResearch.Analysis.MellinTwinResidual.raw_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
