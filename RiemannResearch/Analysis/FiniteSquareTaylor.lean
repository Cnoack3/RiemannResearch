import RiemannResearch.Analysis.PositiveTaylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single real interval for finitely many complex Taylor series
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Theorem 6.
The norm-square sum has nonnegative coefficients, even for complex inputs.
-/
noncomputable section
open Filter Set FormalMultilinearSeries
open scoped Topology ENNReal NNReal

namespace RiemannResearch.Analysis.PositiveTaylor

variable {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)

def squareCoeff (n : ℕ) : ℝ := ∑ i ∈ s, ‖a i n‖ ^ 2

theorem squareCoeff_nonneg (n : ℕ) : 0 ≤ squareCoeff s a n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareCoeff_mul (t : ℝ) (n : ℕ) :
    squareCoeff s a n * (t^2)^n = ∑ i ∈ s, (‖a i n‖ * t^n)^2 := by
  rw [squareCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow,pow_right_comm]

private theorem eventually_one {u : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < (ofScalars ℂ u).radius) :
    ∀ᶠ n : ℕ in atTop, ‖u n‖ * r ^ n ≤ 1 := by
  let R : ℝ≥0 := ⟨r,hr⟩
  rw [show ENNReal.ofReal r = (R : ℝ≥0∞) by exact ENNReal.ofReal_coe_nnreal (p := R)] at h
  have ht := ((ofScalars ℂ u).summable_norm_mul_pow h).tendsto_atTop_zero
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  rw [ofScalars_norm] at hn
  exact hn.le

private theorem lower {u : ℕ → ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, ‖u n‖ * r ^ n ≤ C) :
    ENNReal.ofReal r ≤ (ofScalars ℂ u).radius := by
  let R : ℝ≥0 := ⟨r,hr⟩
  rw [show ENNReal.ofReal r = (R : ℝ≥0∞) by exact ENNReal.ofReal_coe_nnreal (p := R)]
  apply FormalMultilinearSeries.le_radius_of_eventually_le _ C
  filter_upwards [h] with n hn
  rw [ofScalars_norm]
  exact hn

/-- Characterize every strict radius comparison, including an infinite radius. -/
theorem square_radius {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (r^2) < (series (squareCoeff s a)).radius ↔
      ∀ i ∈ s, ENNReal.ofReal r < (ofScalars ℂ (a i)).radius := by
  constructor
  · intro h i hi
    have hne : ∀ᶠ t : ℝ in 𝓝[>] r,
        ENNReal.ofReal (t^2) < (series (squareCoeff s a)).radius :=
      ((ENNReal.continuous_ofReal.comp (continuous_id.pow 2)).continuousWithinAt
        (x := r)).eventually (gt_mem_nhds h)
    obtain ⟨t,hrt,ht⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] r, r < t from self_mem_nhdsWithin).and hne).exists
    change r < t at hrt
    have ht0 := hr.trans_lt hrt
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hrt)
    apply lower (C := 1) ht0.le
    have hu := eventually_one (u := fun n => (squareCoeff s a n : ℂ)) (sq_nonneg t) ht
    filter_upwards [hu] with n hn
    rw [Complex.norm_real, Real.norm_of_nonneg (squareCoeff_nonneg s a n),
      squareCoeff_mul] at hn
    have hb := (Finset.single_le_sum (f := fun k => (‖a k n‖ * t^n)^2)
      (fun k _ => sq_nonneg _) hi).trans hn
    nlinarith only [hb]
  · intro h
    have hne : ∀ᶠ t : ℝ in 𝓝[>] r,
        ∀ i ∈ s, ENNReal.ofReal t < (ofScalars ℂ (a i)).radius := by
      apply (Finset.eventually_all s).mpr
      intro i hi
      exact ENNReal.continuous_ofReal.continuousWithinAt.eventually (gt_mem_nhds (h i hi))
    obtain ⟨t,hrt,ht⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] r, r < t from self_mem_nhdsWithin).and hne).exists
    change r < t at hrt
    have ht0 := hr.trans_lt hrt
    have hlt : r^2 < t^2 := by nlinarith
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg r)).mpr hlt)
    apply lower (u := fun n => (squareCoeff s a n : ℂ)) (C := s.card) (sq_nonneg t)
    have he : ∀ᶠ n in atTop, ∀ i ∈ s, ‖a i n‖ * t^n ≤ 1 :=
      (Finset.eventually_all s).mpr fun i hi => eventually_one ht0.le (ht i hi)
    filter_upwards [he] with n hn
    rw [Complex.norm_real, Real.norm_of_nonneg (squareCoeff_nonneg s a n), squareCoeff_mul]
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
        simpa using pow_le_pow_left₀ (by positivity) (hn i hi) 2
      _ = _ := by simp

theorem closed_interval_iff :
    RegularOn (squareCoeff s a) (Icc 0 1) ↔
      ∀ i ∈ s, 1 < (ofScalars ℂ (a i)).radius := by
  rw [regular_iff (squareCoeff_nonneg s a) (left_mem_Icc.mpr zero_le_one)
    (fun _ hx _ hy => ⟨hy.1,hy.2.trans hx.2⟩) (fun _ hx => hx.1)]
  have ht := square_radius s a (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [one_pow, ENNReal.ofReal_one] at ht
  rw [← ht]
  exact ⟨fun h => by simpa using h 1 (right_mem_Icc.mpr zero_le_one),
    fun h _ hx => (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using h)⟩

theorem open_interval_iff :
    RegularOn (squareCoeff s a) (Ico 0 1) ↔
      ∀ i ∈ s, 1 ≤ (ofScalars ℂ (a i)).radius := by
  rw [regular_iff (squareCoeff_nonneg s a) (left_mem_Ico.mpr zero_lt_one)
    (fun _ hx _ hy => ⟨hy.1,hy.2.trans_lt hx.2⟩) (fun _ hx => hx.1)]
  constructor
  · intro h i hi
    by_contra! hl
    let R := (ofScalars ℂ (a i)).radius
    have hR : R < 1 := hl
    have hf := hR.trans ENNReal.one_lt_top
    have ht : R.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hf.ne ENNReal.one_ne_top).mpr hR
    have he := (square_radius s a (ENNReal.toReal_nonneg (a := R))).mp
      (h (R.toReal ^ 2) ⟨sq_nonneg _, by nlinarith [ENNReal.toReal_nonneg (a := R)]⟩) i hi
    rw [ENNReal.ofReal_toReal hf.ne] at he
    exact (lt_irrefl R) he
  · intro h t ht
    rw [← Real.sq_sqrt ht.1, square_radius s a (Real.sqrt_nonneg t)]
    intro i hi
    apply lt_of_lt_of_le _ (h i hi)
    rw [ENNReal.ofReal_lt_one]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht.2)

#print axioms square_radius
#print axioms closed_interval_iff
#print axioms open_interval_iff

end RiemannResearch.Analysis.PositiveTaylor
