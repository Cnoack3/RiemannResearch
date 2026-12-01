import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open Set MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace RiemannResearch.Analysis.MonotoneMesh

/-- The two powers controlling the origin and infinity have integrable exponents. -/
theorem integrable_of_power_bounds {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : Measurable f) (hp : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hh : ∀ t : ℝ, 0 < t → f t ≤ t ^ (-d) / 2)
    (ht : ∀ t : ℝ, 0 < t → f t ≤ t ^ (-1 - d)) :
    IntegrableOn f (Ioi 0) := by
  have head : IntegrableOn f (Ioc 0 1) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < -d)).1
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (hp t h.1)]
    have := hh t h.1
    linarith [Real.rpow_nonneg (le_of_lt h.1) (-d)]
  have tail : IntegrableOn f (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - d < -1) zero_lt_one).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    have hpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1) (show 1 < t from h)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp t hpos)]
    exact ht t hpos
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor <;> intro ht'
    · rcases ht' with h | h
      · exact h.1
      · linarith
    · rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht', h⟩
      · exact Or.inr h
  rw [← hu]
  exact head.union tail

/-- A right-endpoint sum for an integrable decreasing function on the open positive ray.
The first cell accounts for the entire discrepancy, including an unbounded origin. -/
theorem right_sum_bounds {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (ha : AntitoneOn f (Ioi 0)) (hp : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hi : IntegrableOn f (Ioi 0)) :
    0 ≤ (∫ t in Ioi (0 : ℝ), f t) - h * (∑' n : ℕ, f (((n : ℝ) + 1) * h)) ∧
    (∫ t in Ioi (0 : ℝ), f t) - h * (∑' n : ℕ, f (((n : ℝ) + 1) * h)) ≤ ∫ t in (0 : ℝ)..h, f t := by
  let g : ℝ → ℝ := fun t => f (t * h)
  have gi : IntegrableOn g (Ioi 0) := (integrableOn_Ioi_comp_mul_right_iff f 0 hh).mpr
    (by simpa using hi)
  have gi1 : IntegrableOn g (Ioi 1) := gi.mono_set (Ioi_subset_Ioi zero_le_one)
  have ga : AntitoneOn g (Ici (1 : ℝ)) := fun _ hu _ hv huv =>
    ha (mul_pos (zero_lt_one.trans_le hu) hh) (mul_pos (zero_lt_one.trans_le hv) hh)
      (mul_le_mul_of_nonneg_right huv hh.le)
  have gp : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t := fun t ht => hp _ (mul_pos (zero_lt_one.trans ht) hh)
  have gs : Summable (fun n : ℕ => g (n : ℝ)) :=
    AntitoneOn.summable_of_integrableOn_Ioi (N := 1) (by simpa using ga)
      (by simpa using gi1) (by simpa using gp)
  have gss := (summable_nat_add_iff (f := fun n : ℕ => g (n : ℝ)) 1).mpr gs
  have gl := AntitoneOn.integral_le_tsum_comp_add (f := g) 1 (by simpa using ga)
    gs (by simpa using gp)
  have gu := AntitoneOn.tsum_comp_add_le_integral (f := g) 1 (by simpa using ga)
    (by simpa using gi1) (by simpa using gp)
  simp only [Nat.cast_one] at gl gu
  have gspl : (∑' n : ℕ, g ((n + 1 : ℕ) : ℝ)) =
      g 1 + ∑' n : ℕ, g ((n + 1 + 1 : ℕ) : ℝ) := by
    simpa only [Nat.zero_add, Nat.cast_one] using gss.tsum_eq_zero_add
  have gfirst : g 1 ≤ ∫ t in (0 : ℝ)..1, g t := by
    have gint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (gi.mono_set Ioc_subset_Ioi_self)
    have hc := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_const (c := g 1)) gint
      (fun t ht => ha (mul_pos ht.1 hh) (mul_pos zero_lt_one hh)
        (mul_le_mul_of_nonneg_right ht.2.le hh.le))
    simpa using hc
  have gsplit := intervalIntegral.integral_interval_add_Ioi gi gi1
  have unit : 0 ≤ (∫ t in Ioi (0 : ℝ), g t) - (∑' n : ℕ, g ((n + 1 : ℕ) : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), g t) - (∑' n : ℕ, g ((n + 1 : ℕ) : ℝ)) ≤ ∫ t in (0 : ℝ)..1, g t :=
    ⟨by linarith only [gu, gspl, gfirst, gsplit], by linarith only [gl, gsplit]⟩
  have v0 : h * (∫ t in Ioi (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), f t := by
    simpa only [g, smul_eq_mul, zero_mul] using integral_comp_mul_right_Ioi' f 0 hh
  have v1 : h * (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..h, f t := by
    simpa only [g, smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f h)
  have vs : (∑' n : ℕ, g ((n + 1 : ℕ) : ℝ)) = ∑' n : ℕ, f (((n : ℝ) + 1) * h) := by
    simp only [g, Nat.cast_add, Nat.cast_one]
  rw [vs] at unit
  rw [← v0, ← v1, ← mul_sub]
  exact ⟨mul_nonneg hh.le unit.1, mul_le_mul_of_nonneg_left unit.2 hh.le⟩

theorem first_cell_le {f : ℝ → ℝ} {h d : ℝ} (hh : 0 < h) (hd1 : d < 1)
    (hi : IntegrableOn f (Ioi 0)) (hbound : ∀ t : ℝ, 0 < t → f t ≤ t ^ (-d) / 2) :
    (∫ t in (0 : ℝ)..h, f t) ≤ h ^ (1 - d) / (2 * (1 - d)) := by
  have hf := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have hpow := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := h) (by linarith : -1 < -d)
  calc
    _ ≤ ∫ t in (0 : ℝ)..h, t ^ (-d) / 2 :=
      intervalIntegral.integral_mono_on_of_le_Ioo hh.le hf (hpow.div_const 2)
        (fun t ht => hbound t ht.1)
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < -d)),
        show - d + 1 = 1 - d by ring, Real.zero_rpow (by linarith : 1 - d ≠ 0), sub_zero]
      field_simp [show 1 - d ≠ 0 by linarith] <;> ring

end RiemannResearch.Analysis.MonotoneMesh
