import RiemannResearch.Analysis.CharacterMellinFixedZero
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# A fixed off-line exclusion from the actual primitive character modulo four

The single centered character row is one until physical scale three, and is
zero or one everywhere. Summing the lengths of its residue intervals in
the reciprocal coordinate gives the exact squared error 1 − π/4. The
resulting Mellin certificate excludes every point in an explicit region.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.ImprimitiveEuler.ModFourTrial
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman
open CharacterTrial

def chiFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem coefficient (n : ℕ) :
    coeff chiFour n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  change (Int.castRingHom ℂ) (ZMod.χ₄ (n : ZMod 4)) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- The value at three prevents descent to modulus two. -/
theorem chiFour_isPrimitive : chiFour.IsPrimitive := by
  have hthree : chiFour (3 : ZMod 4) = -1 := by
    have h := coefficient 3
    norm_num [coeff] at h
    exact h
  have noTwo : ¬ chiFour.FactorsThrough 2 := by
    rintro ⟨hdiv, ψ, hψ⟩
    have hcop : IsCoprime (3 : ℤ) (4 : ℕ) := ⟨-1, 1, by norm_num⟩
    have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdiv hcop
    have hmod : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [hmod, map_one] at he
    have hf := hthree
    rw [hψ] at hf
    norm_num at he hf
    exact (by norm_num : (1 : ℂ) ≠ -1) (he.symm.trans hf)
  have h2 : ¬ chiFour.conductor ∣ 2 := fun h =>
    noTwo ((DirichletCharacter.mem_conductorSet_iff_conductor_dvd chiFour (by decide : 2 ∣ 4)).mpr h)
  have h4 := chiFour.conductor_dvd_level
  have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
  change chiFour.conductor = 4
  generalize hx : chiFour.conductor = d at h2 h4 hle ⊢
  interval_cases d <;> first
    | rfl
    | exact (h2 (by decide)).elim
    | revert h4; decide

theorem sum_four (n : ℕ) :
    sumThrough (coeff chiFour) n = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n with
  | zero => norm_num [sumThrough]
  | succ n ih =>
    rw [sumThrough, ih, coefficient]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · have h₄ : (n + 1) % 4 = 1 := by omega
      have h₂ : (n + 1) % 2 = 1 := by omega
      norm_num [h, h₄, h₂]
    · have h₄ : (n + 1) % 4 = 2 := by omega
      have h₂ : (n + 1) % 2 = 0 := by omega
      norm_num [h, h₄, h₂]
    · have h₄ : (n + 1) % 4 = 3 := by omega
      have h₂ : (n + 1) % 2 = 1 := by omega
      norm_num [h, h₄, h₂]
    · have h₄ : (n + 1) % 4 = 0 := by omega
      have h₂ : (n + 1) % 2 = 0 := by omega
      norm_num [h, h₄, h₂]

private theorem mean_zero : periodMean chiFour = 0 := by norm_num [periodMean, sum_four]

theorem centered_four (y : ℝ) :
    centered chiFour y = if ⌊y⌋₊ % 4 = 1 ∨ ⌊y⌋₊ % 4 = 2 then 1 else 0 := by
  simp [centered, mean_zero, characterSum, sum_four]

private theorem binary (y : ℝ) : centered chiFour y = 0 ∨ centered chiFour y = 1 := by
  rw [centered_four]
  split_ifs <;> simp

private theorem initial_one {y : ℝ} (hy : 1 ≤ y) (hy' : y < 3) : centered chiFour y = 1 := by
  have ha : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hb : ⌊y⌋₊ < 3 := (Nat.floor_lt (zero_le_one.trans hy)).mpr (by simpa using hy')
  have h : ⌊y⌋₊ = 1 ∨ ⌊y⌋₊ = 2 := by omega
  rcases h with h | h <;> norm_num [centered_four, h]

private theorem mem_four : MemLp (fun t : ℝ => centered chiFour t⁻¹) 2 intervalMeasure := by
  apply MemLp.of_bound ((centered_measurable chiFour).comp measurable_inv).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro t
  rcases binary t⁻¹ with h | h <;> simp [h]

def trial : Hilbert := mem_four.toLp _

private theorem trial_rep : ⇑trial =ᵐ[intervalMeasure] fun t : ℝ => centered chiFour t⁻¹ :=
  mem_four.coeFn_toLp

theorem trial_transform {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    intervalMellin trial s = chiFour.LFunction s / s := by
  rw [interval_as_mellin trial trial_rep]
  have hi : mellin ((Ioc (0 : ℝ) 1).indicator (fun t : ℝ => centered chiFour t⁻¹)) s =
      mellin (fun t : ℝ => centered chiFour t⁻¹) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t : ℂ) ^ (s - 1) •
      (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => centered chiFour t⁻¹) t =
      (t : ℂ) ^ (s - 1) • centered chiFour t⁻¹
    by_cases h : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h⟩)]
    · have hlow : t⁻¹ < 1 := by rw [← one_div]; exact (div_lt_one ht).mpr (lt_of_not_ge h)
      rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun hp => h hp.2),
        centered_below_one chiFour hlow, mean_zero, zero_mul, neg_zero]
  rw [hi, mellin_comp_inv, (centered_hasMellin_LFunction chiFour hs (Or.inr hs')).2]

theorem trial_error_le_third : ‖unitVector - trial‖ ^ 2 ≤ 1 / 3 := by
  let J := Ioc (0 : ℝ) (1 / 3)
  let H := J.indicator (fun _ : ℝ => (1 : ℝ))
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hsub : J ⊆ Ioc (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩
  have harea : (∫ y, H y ∂intervalMeasure) = 1 / 3 := by
    simp only [H, intervalMeasure, integral_indicator hJ, Measure.restrict_restrict_of_subset hsub]
    change (∫ _ : ℝ in Ioc 0 (1 / 3), (1 : ℝ)) = 1 / 3
    rw [← intervalIntegral.integral_of_le (show 0 ≤ (1 / 3 : ℝ) by norm_num)]
    norm_num
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rw [← harea]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_const (μ := intervalMeasure) (1 : ℝ)).indicator hJ)
  filter_upwards [Lp.coeFn_sub unitVector trial, unitVector_ae, trial_rep,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
    with y hy hu hv hI
  rw [hy, Pi.sub_apply, hu, hv]
  by_cases hsmall : y ≤ 1 / 3
  · have hym : y ∈ J := ⟨hI.1, hsmall⟩
    rcases binary y⁻¹ with hz | hz <;> norm_num [H, indicator_of_mem hym, hz]
  · have h1 : 1 ≤ y⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hI.1).mpr (by simpa using hI.2)
    have h3 : y⁻¹ < 3 := by rw [← one_div]; apply (div_lt_iff₀ hI.1).mpr; linarith
    have hym : y ∉ J := fun hh => hsmall hh.2
    simp [indicator_of_notMem hym, initial_one h1 h3]

/-- A bounded region of the critical strip certified by the single actual primitive row. -/
theorem nonzero_in_disk {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1)
    (hd : ‖s‖ ^ 2 < 3 * (2 * s.re - 1)) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have hp : 0 < s.re := by linarith
  have h0 : intervalMellin trial s = 0 := by rw [trial_transform hp hs', hz, zero_div]
  have hh := (zero_evaluation_error_lower trial hs h0).trans trial_error_le_third
  have hnorm : 0 < ‖s‖ ^ 2 := pow_pos (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hp)) 2
  have hb := (div_le_iff₀ hnorm).mp hh
  linarith

theorem nonzero_at_three_quarters_half :
    chiFour.LFunction ((3 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I) ≠ 0 := by
  apply nonzero_in_disk
  · norm_num [Complex.add_re, Complex.mul_re]
  · norm_num [Complex.add_re, Complex.mul_re]
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private def errorFunction (t : ℝ) := ‖1 - centered chiFour t⁻¹‖ ^ 2

private theorem error_bounds (t : ℝ) : 0 ≤ errorFunction t ∧ errorFunction t ≤ 1 := by
  rcases binary t⁻¹ with h | h <;> norm_num [errorFunction, h]

private theorem error_integrable (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable errorFunction volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable errorFunction :=
    (measurable_const.sub ((centered_measurable chiFour).comp measurable_inv)).norm.pow_const 2
  apply (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc a b) ≠ ⊤)).mono'
    hm.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (error_bounds t).1]
    using (error_bounds t).2

private theorem energy_integral :
    ‖unitVector - trial‖ ^ 2 = ∫ t in (0 : ℝ)..1, errorFunction t := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub unitVector trial, unitVector_ae, trial_rep] with t h hu hg
  rw [h, Pi.sub_apply, hu, hg]
  rfl

private def leftEnd (k : ℕ) : ℝ := 1 / (4 * (k : ℝ) + 1)
private def middleEnd (k : ℕ) : ℝ := 1 / (4 * (k : ℝ) + 3)

private theorem ends (k : ℕ) :
    0 < leftEnd (k + 1) ∧ leftEnd (k + 1) ≤ middleEnd k ∧ middleEnd k ≤ leftEnd k := by
  unfold leftEnd middleEnd
  push_cast
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

private theorem floor_between {t : ℝ} {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hl : 1 / (b : ℝ) < t) (hu : t ≤ 1 / (a : ℝ)) :
    a ≤ ⌊t⁻¹⌋₊ ∧ ⌊t⁻¹⌋₊ < b := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (ha.trans_le hab)
  have ht : 0 < t := (by positivity : 0 < 1 / (b : ℝ)).trans hl
  have h1 := (le_div_iff₀ ha').mp hu
  have h2 := (div_lt_iff₀ hb').mp hl
  rw [← one_div]
  exact ⟨Nat.le_floor ((le_div_iff₀ ht).mpr (by linarith only [h1, mul_comm (a : ℝ) t])),
    (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ ht).mpr
      (by linarith only [h2, mul_comm (b : ℝ) t]))⟩

private theorem block_integral (k : ℕ) :
    (∫ t in leftEnd (k + 1)..leftEnd k, errorFunction t) = middleEnd k - leftEnd (k + 1) := by
  obtain ⟨_, h1, h2⟩ := ends k
  have one : (∫ t in leftEnd (k + 1)..middleEnd k, errorFunction t) = middleEnd k - leftEnd (k + 1) := by
    rw [intervalIntegral.integral_of_le h1]
    have he (t : ℝ) (ht : t ∈ Ioc (leftEnd (k + 1)) (middleEnd k)) : errorFunction t = 1 := by
      have left : leftEnd (k + 1) = 1 / ((4 * k + 5 : ℕ) : ℝ) := by
        unfold leftEnd
        push_cast
        ring
      have hn := floor_between (a := 4 * k + 3) (b := 4 * k + 5) (by omega) (by omega)
        (by simpa only [left] using ht.1)
        (by simpa [middleEnd] using ht.2)
      have hm : ¬ (⌊t⁻¹⌋₊ % 4 = 1 ∨ ⌊t⁻¹⌋₊ % 4 = 2) := by omega
      simp [errorFunction, centered_four, hm]
    rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const, Real.volume_real_Ioc_of_le h1]
    simp
  have zero : (∫ t in middleEnd k..leftEnd k, errorFunction t) = 0 := by
    rw [intervalIntegral.integral_of_le h2]
    have he (t : ℝ) (ht : t ∈ Ioc (middleEnd k) (leftEnd k)) : errorFunction t = 0 := by
      have hn := floor_between (a := 4 * k + 1) (b := 4 * k + 3) (by omega) (by omega)
        (by simpa [middleEnd] using ht.1) (by simpa [leftEnd] using ht.2)
      have hm : ⌊t⁻¹⌋₊ % 4 = 1 ∨ ⌊t⁻¹⌋₊ % 4 = 2 := by omega
      simp [errorFunction, centered_four, hm]
    rw [setIntegral_congr_fun measurableSet_Ioc he]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (error_integrable _ _ h1)
    (error_integrable _ _ h2), one, zero, add_zero]

private def analyticTail (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (4 * k + 2) / (1 + x ^ 2)

private theorem kernel_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ (4 * k + 2) / (1 + x ^ 2)) volume 0 1 :=
  (show Continuous (fun x : ℝ => x ^ (4 * k + 2) / (1 + x ^ 2)) from
    (show Continuous (fun x : ℝ => x ^ (4 * k + 2)) by fun_prop).div
      (show Continuous (fun x : ℝ => 1 + x ^ 2) by fun_prop)
      (fun x => (show 0 < 1 + x ^ 2 by positivity).ne')).intervalIntegrable _ _

private theorem monomial_integral (n : ℕ) :
    (∫ x : ℝ in 0..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  simp [integral_pow]

private theorem analyticTail_step (k : ℕ) :
    analyticTail k - analyticTail (k + 1) = middleEnd k - leftEnd (k + 1) := by
  unfold analyticTail
  rw [← intervalIntegral.integral_sub (kernel_integrable k) (kernel_integrable (k + 1))]
  have eqn (x : ℝ) : x ^ (4 * k + 2) / (1 + x ^ 2) - x ^ (4 * (k + 1) + 2) / (1 + x ^ 2) =
      x ^ (4 * k + 2) - x ^ (4 * k + 4) := by
    rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, show 4 * k + 4 = (4 * k + 2) + 2 by omega,
      pow_add, pow_add]
    field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity] <;> ring
  simp_rw [eqn]
  have int (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 1 :=
    (show Continuous (fun x : ℝ => x ^ n) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (int _) (int _), monomial_integral, monomial_integral]
  unfold leftEnd middleEnd
  push_cast
  ring

private theorem tail_bounds (k : ℕ) :
    0 ≤ analyticTail k ∧ analyticTail k ≤ middleEnd k := by
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact div_nonneg (pow_nonneg hx.1 _) (by positivity)
  · have he : analyticTail k ≤ ∫ x : ℝ in 0..1, x ^ (4 * k + 2) := by
      apply intervalIntegral.integral_mono_on zero_le_one (kernel_integrable k)
        (continuous_id.pow _ |>.intervalIntegrable _ _)
      intro x hx
      exact div_le_self (pow_nonneg hx.1 _) (by nlinarith [sq_nonneg x])
    rw [monomial_integral] at he
    convert he using 1 <;> simp [middleEnd] <;> ring

/-- The physical excess has an exact arithmetic value. Every residue block
contributes its reciprocal length, which is the corresponding decrement
of the integral of x^(4k+2)/(1+x²). -/
theorem trial_error_exact : ‖unitVector - trial‖ ^ 2 = 1 - Real.pi / 4 := by
  let E := fun k : ℕ => ∫ t in (0 : ℝ)..leftEnd k, errorFunction t
  have le0 (k : ℕ) : 0 ≤ leftEnd k := by unfold leftEnd; positivity
  have el (k : ℕ) : 0 ≤ E k ∧ E k ≤ leftEnd k := by
    refine ⟨intervalIntegral.integral_nonneg (le0 k) (fun t _ => (error_bounds t).1), ?_⟩
    have h := intervalIntegral.integral_mono_on (le0 k) (error_integrable _ _ (le0 k))
      (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => (error_bounds t).2)
    simpa [E] using h
  have dif (k : ℕ) : E 0 - analyticTail 0 = E k - analyticTail k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have step := intervalIntegral.integral_add_adjacent_intervals (error_integrable _ _ (le0 (k + 1)))
        (error_integrable _ _ ((ends k).2.1.trans (ends k).2.2))
      rw [block_integral k] at step
      change E (k + 1) + (middleEnd k - leftEnd (k + 1)) = E k at step
      linarith only [ih, step, analyticTail_step k]
  have lt0 : Tendsto leftEnd atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => (1 : ℝ) / (4 * (k : ℝ) + 1)) atTop (𝓝 0)
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with k hk
    have hnk : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hN, hnk, hk0]
  have e0 : Tendsto E atTop (𝓝 0) :=
    squeeze_zero (fun k => (el k).1) (fun k => (el k).2) lt0
  have a0 : Tendsto analyticTail atTop (𝓝 0) :=
    squeeze_zero (fun k => (tail_bounds k).1) (fun k => (tail_bounds k).2.trans (ends k).2.2) lt0
  have same : E 0 = analyticTail 0 := by
    have h : Tendsto (fun _ : ℕ => E 0 - analyticTail 0) atTop (𝓝 0) :=
      (show Tendsto (fun k => E k - analyticTail k) atTop (𝓝 0) by simpa using e0.sub a0).congr
        (fun k => (dif k).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)
  have hE : ‖unitVector - trial‖ ^ 2 = E 0 := by simpa [E, leftEnd] using energy_integral
  rw [hE, same]
  unfold analyticTail
  have identity (x : ℝ) : x ^ (4 * 0 + 2 : ℕ) / (1 + x ^ 2) = 1 - 1 / (1 + x ^ 2) := by
    norm_num
    field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity] <;> ring
  simp_rw [identity]
  have invint : IntervalIntegrable (fun x : ℝ => 1 / (1 + x ^ 2)) volume 0 1 :=
    (continuous_const.div (show Continuous (fun x : ℝ => 1 + x ^ 2) by fun_prop)
      (fun x => (show 0 < 1 + x ^ 2 by positivity).ne')).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) invint, integral_one_div_one_add_sq,
    Real.arctan_one, Real.arctan_zero]
  simp

theorem nonzero_of_exact_trial {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1)
    (hd : (1 - Real.pi / 4) * ‖s‖ ^ 2 < 2 * s.re - 1) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have hp : 0 < s.re := by linarith
  have h0 : intervalMellin trial s = 0 := by rw [trial_transform hp hs', hz, zero_div]
  have h := zero_evaluation_error_lower trial hs h0
  rw [trial_error_exact] at h
  exact (not_lt_of_ge ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr
    (Complex.ne_zero_of_re_pos hp)) 2)).mp h)) hd

theorem nonzero_at_three_quarters_add_I :
    chiFour.LFunction ((3 / 4 : ℂ) + Complex.I) ≠ 0 := by
  apply nonzero_of_exact_trial
  · norm_num [Complex.add_re]
  · norm_num [Complex.add_re]
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im]
    linarith [Real.pi_gt_three]

#print axioms trial_error_exact
#print axioms nonzero_of_exact_trial
end RiemannResearch.ImprimitiveEuler.ModFourTrial
