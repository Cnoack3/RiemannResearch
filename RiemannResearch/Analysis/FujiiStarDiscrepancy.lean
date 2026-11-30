import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an exponential primitive budget to Fujii's star discrepancy bound

A positive empirical circle law loses at most K times the length in the
forward direction after subtracting Haar. This preserves an extremum on a
one-sided interval of length 1/K. The exponential translation budget is
the analytic input in `RH/FujiiTranslatedArcMoments.md`. Endpoint atoms are
counted with the half-open convention by an integer-ceiling lift.
-/

open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace RiemannResearch.Analysis.FujiiStar

private theorem persistent_value {c K M Y a : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    {F : ℝ → ℝ} (hperiod : ∀ v, IntervalIntegrable (fun y => Real.exp (c * |F y|))
      volume v (v + 1) ∧ (∫ y in v..(v + 1), Real.exp (c * |F y|)) ≤ M)
    (hfloor : ∀ y ∈ Icc a (a + K⁻¹), Y - 1 ≤ |F y|) :
    Y ≤ 1 + Real.log (M * K) / c := by
  have hk : 0 < K := by linarith
  have hd : 0 < K⁻¹ := inv_pos.mpr hk
  have hd1 : K⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ hk]; simpa using hK
  have hab : a ≤ a + K⁻¹ := by linarith
  have hbd : a + K⁻¹ ≤ a + 1 := by linarith
  obtain ⟨hf, hm⟩ := hperiod a
  have hf' : IntervalIntegrable (fun y => Real.exp (c * |F y|)) volume a (a + K⁻¹) :=
    hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by linarith : a ≤ a + 1)]
      exact Icc_subset_Icc le_rfl hbd)
  have hlo : (∫ _y in a..(a + K⁻¹), Real.exp (c * (Y - 1))) ≤
      ∫ y in a..(a + K⁻¹), Real.exp (c * |F y|) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hf' fun y hy =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfloor y hy) hc.le)
  have hhi : (∫ y in a..(a + K⁻¹), Real.exp (c * |F y|)) ≤ M :=
    (intervalIntegral.integral_mono_interval le_rfl hab hbd
      (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le) hf).trans hm
  have hg : K⁻¹ * Real.exp (c * (Y - 1)) ≤ M := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hlo.trans hhi
  have hx : Real.exp (c * (Y - 1)) ≤ M * K := calc
    _ = K * (K⁻¹ * Real.exp (c * (Y - 1))) := by rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    _ ≤ K * M := mul_le_mul_of_nonneg_left hg hk.le
    _ = _ := mul_comm _ _
  have hlog := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hlog
  have hy : Y - 1 ≤ Real.log (M * K) / c := (le_div_iff₀ hc).mpr (by linarith)
  linarith

/-- One-period exponential integrability and the forward linear drift bound
yield a pointwise bound at every endpoint, including jumps. -/
theorem primitive_abs_le_log {F : ℝ → ℝ} {c K M : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hdrift : ∀ x y, x ≤ y → F x - K * (y - x) ≤ F y)
    (hperiod : ∀ v, IntervalIntegrable (fun y => Real.exp (c * |F y|)) volume v (v + 1) ∧
      (∫ y in v..(v + 1), Real.exp (c * |F y|)) ≤ M) (u : ℝ) :
    |F u| ≤ 1 + Real.log (M * K) / c := by
  have hk : 0 < K := by linarith
  have hmul : K * K⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  apply abs_le.mpr
  constructor
  · have h := persistent_value (Y := -F u) (a := u - K⁻¹) hc hK hperiod (by
      intro y hy
      have hleft := hy.1
      have hright : y ≤ u := by linarith [hy.2]
      have hlength : K * (u - y) ≤ 1 := hmul ▸ mul_le_mul_of_nonneg_left (by linarith : u - y ≤ K⁻¹) hk.le
      have hstep := hdrift y u hright
      linarith [neg_le_abs (F y)])
    linarith
  · apply persistent_value (a := u) hc hK hperiod
    intro y hy
    have hlength : K * (y - u) ≤ 1 := hmul ▸ mul_le_mul_of_nonneg_left (by linarith [hy.2] : y - u ≤ K⁻¹) hk.le
    have hstep := hdrift u y hy.1
    linarith [le_abs_self (F y)]

/-- A lift of the centered empirical primitive. Its integer jumps implement
strict right endpoints in [0,t). -/
def empiricalLift {ι : Type*} [Fintype ι] (θ : ι → ℝ) (T center u : ℝ) : ℝ :=
  (∑ j, (⌈u - θ j⌉ : ℤ) : ℝ) / T - ((Fintype.card ι : ℝ) / T) * u - center

private theorem ceil_arc {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1) :
    (⌈u - x⌉ : ℝ) = if x < u then 1 else 0 := by
  have hl : (-1 : ℤ) < ⌈u - x⌉ := Int.lt_ceil.mpr (by push_cast; linarith [hu.1, hx.2])
  have hr : ⌈u - x⌉ ≤ (1 : ℤ) := Int.ceil_le.mpr (by push_cast; linarith [hu.2, hx.1])
  split_ifs with h
  · have hp : (0 : ℤ) < ⌈u - x⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast (show ⌈u - x⌉ = (1 : ℤ) by omega)
  · have hn : ⌈u - x⌉ ≤ (0 : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
    exact_mod_cast (show ⌈u - x⌉ = (0 : ℤ) by omega)

/-- Fujii's pointwise star-discrepancy extraction at each height; the
exponential budget M is for the T-normalized empirical primitive. -/
theorem empirical_star_le {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (hθ : ∀ j, θ j ∈ Ico (0 : ℝ) 1) {T c M center : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hK : 1 ≤ (Fintype.card ι : ℝ) / T)
    (hbudget : ∀ v, IntervalIntegrable (fun y => Real.exp (c * |empiricalLift θ T center y|)) volume v (v + 1) ∧
      (∫ y in v..(v + 1), Real.exp (c * |empiricalLift θ T center y|)) ≤ M)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(∑ j, (if θ j < u then (1 : ℝ) else 0)) / (Fintype.card ι : ℝ) - u| ≤
      2 * (1 + Real.log (M * ((Fintype.card ι : ℝ) / T)) / c) / ((Fintype.card ι : ℝ) / T) := by
  let K := (Fintype.card ι : ℝ) / T
  have hk : 0 < K := by dsimp [K]; linarith
  have hN : 0 < (Fintype.card ι : ℝ) := by
    have h := (lt_div_iff₀ hT).mp hk
    simpa using h
  have drift : ∀ x y, x ≤ y → empiricalLift θ T center x - K * (y - x) ≤ empiricalLift θ T center y := by
    intro x y hxy
    have hs : (∑ j, (⌈x - θ j⌉ : ℤ) : ℝ) ≤ (∑ j, (⌈y - θ j⌉ : ℤ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact_mod_cast (Int.ceil_mono (sub_le_sub_right hxy (θ j)))
    have hd := div_le_div_of_nonneg_right hs hT.le
    dsimp [empiricalLift, K]
    linarith
  have h1 := primitive_abs_le_log hc hK drift hbudget u
  have h0 := primitive_abs_le_log hc hK drift hbudget 0
  have hdiff := (abs_sub (empiricalLift θ T center u) (empiricalLift θ T center 0)).trans
    (add_le_add h1 h0)
  have he : empiricalLift θ T center u - empiricalLift θ T center 0 =
      K * ((∑ j, (if θ j < u then (1 : ℝ) else 0)) / (Fintype.card ι : ℝ) - u) := by
    unfold empiricalLift
    have hz (j : ι) : (⌈(0 : ℝ) - θ j⌉ : ℝ) = 0 := by
      rw [ceil_arc (by constructor <;> norm_num) (hθ j), if_neg (not_lt_of_ge (hθ j).1)]
    simp_rw [ceil_arc hu (hθ _), hz]
    dsimp [K]
    simp
    field_simp
    <;> ring
  rw [he, abs_mul, abs_of_pos hk] at hdiff
  apply (le_div_iff₀ hk).mpr
  linarith

open RiemannResearch.Analysis.ActualZeroOrdinate Zeta23

/-- Actual zero ordinates, including every multiplicity copy. The analytic
one-period exponential budget is the only distributional hypothesis. -/
theorem actual_star_le (α T center c M : ℝ) (hT : 0 < T) (hc : 0 < c)
    (hK : 1 ≤ (Ncount 0 T : ℝ) / T)
    (hbudget : ∀ v, IntervalIntegrable (fun y => Real.exp
        (c * |empiricalLift (fun z : Copies T => Int.fract (α * copyOrdinate T z)) T center y|)) volume v (v + 1) ∧
      (∫ y in v..(v + 1), Real.exp
        (c * |empiricalLift (fun z : Copies T => Int.fract (α * copyOrdinate T z)) T center y|)) ≤ M)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(∑ z : Copies T, (if Int.fract (α * copyOrdinate T z) < u then (1 : ℝ) else 0)) / (Ncount 0 T : ℝ) - u| ≤
      2 * (1 + Real.log (M * ((Ncount 0 T : ℝ) / T)) / c) / ((Ncount 0 T : ℝ) / T) := by
  simpa only [card_copies] using empirical_star_le (fun z : Copies T => Int.fract (α * copyOrdinate T z))
    (fun z => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hT hc (by simpa only [card_copies] using hK) hbudget hu

end RiemannResearch.Analysis.FujiiStar
