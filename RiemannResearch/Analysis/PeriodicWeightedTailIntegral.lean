import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted half-line integrals of bounded functions and primitives of periodic functions. -/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.PeriodicWeightedTailIntegral

/-! ## Fubini transfer on the half-line -/

private def w (x : ℝ) : ℝ := 2 / x ^ 3

private lemma rpow2 (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg_ofNat, zpow_neg]
  norm_cast

private lemma rpow3 (x : ℝ) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  rw [Real.rpow_neg_ofNat, zpow_neg]
  norm_cast

lemma int2 {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi T) := by
  simpa only [rpow2] using
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT)

lemma mass2 {T : ℝ} (hT : 0 < T) :
    (∫ u in Ioi T, (u ^ 2)⁻¹) = T⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at h
  simpa only [rpow2, div_neg, div_one, neg_neg] using h

private lemma intW {T : ℝ} (hT : 0 < T) : IntegrableOn w (Ioi T) := by
  have h : Integrable (fun u : ℝ => u ^ (-3 : ℝ)) (volume.restrict (Ioi T)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  change Integrable (fun u : ℝ => 2 / u ^ 3) (volume.restrict (Ioi T))
  simpa only [div_eq_mul_inv, rpow3] using h.const_mul 2

private lemma massW {T : ℝ} (hT : 0 < T) :
    (∫ s in Ioi T, w s) = (T ^ 2)⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, rpow2] at h
  simp only [rpow3] at h
  unfold w
  simp only [div_eq_mul_inv, integral_const_mul]
  rw [h]
  ring

lemma integrable_tail {g : ℝ → ℝ} {M T : ℝ} (hT : 0 < T)
    (hm : Measurable g) (hM : ∀ u, |g u| ≤ M) :
    IntegrableOn (fun u => g u / u ^ 2) (Ioi T) := by
  refine ((int2 hT).const_mul M).mono'
    ((hm.div (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with u
  change ‖g u / u ^ 2‖ ≤ M * (u ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg u), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM u) (by positivity)

private lemma section_mass {T u : ℝ} (hT : 0 < T) (hu : T < u) (a : ℝ) :
    (∫ s in Ioi T, if u ≤ s then a * w s else 0) = a / u ^ 2 := by
  have he : (fun s => if u ≤ s then a * w s else 0) =
      (Ici u).indicator (fun s => a * w s) := by
    ext s
    simp only [Set.indicator, mem_Ici]
  have hs : Ioi T ∩ Ici u = Ici u :=
    inter_eq_right.mpr fun _ hx => hu.trans_le hx
  rw [he, setIntegral_indicator measurableSet_Ici, hs, integral_Ici_eq_integral_Ioi,
    integral_const_mul, massW (hT.trans hu), div_eq_mul_inv]

/-- Uniform control of the primitive implies the weighted tail bound. The
triangle is integrated in both orders, so jumps of g need no derivative API. -/
theorem clip_of_primitive {g : ℝ → ℝ} {M D T : ℝ} (hT : 0 < T)
    (hm : Measurable g) (hM : ∀ u, |g u| ≤ M)
    (hD : ∀ s, T ≤ s → |∫ u in T..s, g u| ≤ D) :
    |∫ u in Ioi T, g u / u ^ 2| ≤ min (D / T ^ 2) (M / T) := by
  let μ : Measure ℝ := volume.restrict (Ioi T)
  let f : ℝ → ℝ → ℝ := fun u s => if u ≤ s then g u * w s else 0
  have hw : Integrable w μ := intW hT
  have hfm : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then g z.1 * w z.2 else 0)
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hm.comp measurable_fst).mul (by unfold w; fun_prop)) measurable_const
  have aeT : ∀ᵐ u ∂μ, T < u := ae_restrict_mem measurableSet_Ioi
  have hfi : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff hfm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      have he : (fun s => f u s) = (Ici u).indicator (fun s => g u * w s) := by
        funext s
        by_cases hs : u ≤ s <;> simp [f, Set.indicator, hs]
      change Integrable (fun s => f u s) μ
      rw [he]
      exact (hw.const_mul (g u)).indicator measurableSet_Ici
    · have H := integrable_tail (g := fun u => |g u|) hT
        (continuous_abs.measurable.comp hm) (M := M) (fun u => by
        simpa only [abs_abs] using hM u)
      apply (show Integrable (fun u => |g u| / u ^ 2) μ from H).congr
      filter_upwards [aeT] with u hu
      change |g u| / u ^ 2 = ∫ s in Ioi T, ‖f u s‖
      rw [← section_mass hT hu |g u|]
      apply integral_congr_ae
      filter_upwards [aeT] with s hs
      have hs0 := hT.trans hs
      have hw0 : 0 ≤ w s := by unfold w; positivity
      by_cases h : u ≤ s <;>
        simp [f, h, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  refine le_min ?_ ?_
  · have hswap : (∫ u in Ioi T, g u / u ^ 2) = ∫ s, (∫ u, f u s ∂μ) ∂μ := by
      rw [← integral_integral_swap (f := f) hfi]
      apply integral_congr_ae
      filter_upwards [aeT] with u hu
      exact (section_mass hT hu (g u)).symm
    rw [hswap]
    calc
      _ ≤ ∫ s, |∫ u, f u s ∂μ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ s, D * w s ∂μ := by
        apply integral_mono_ae hfi.integral_prod_right.abs (hw.const_mul D)
        filter_upwards [aeT] with s hs
        have hs0 := hT.trans hs
        have hw0 : 0 ≤ w s := by unfold w; positivity
        have he : (fun u => f u s) = (Iic s).indicator (fun u => g u * w s) := by
          ext u
          simp only [f, Set.indicator, mem_Iic]
        have hint : (∫ u, f u s ∂μ) = (∫ u in T..s, g u) * w s := by
          change (∫ u in Ioi T, f u s) = _
          rw [he, setIntegral_indicator measurableSet_Iic,
            show Ioi T ∩ Iic s = Ioc T s by ext u; rfl,
            integral_mul_const, intervalIntegral.integral_of_le hs.le]
        change |∫ u, f u s ∂μ| ≤ D * w s
        rw [hint, abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_right (hD s hs.le) hw0
      _ = _ := by
        change (∫ s in Ioi T, D * w s) = _
        rw [integral_const_mul, massW hT, div_eq_mul_inv]
  · calc
      _ ≤ ∫ u in Ioi T, |g u / u ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Ioi T, M * (u ^ 2)⁻¹ := by
        apply integral_mono (integrable_tail hT hm hM).abs ((int2 hT).const_mul M)
        intro u
        change |g u / u ^ 2| ≤ M * (u ^ 2)⁻¹
        rw [abs_div, abs_of_nonneg (sq_nonneg u), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hM u) (by positivity)
      _ = _ := by rw [integral_const_mul, mass2 hT, div_eq_mul_inv]

/-! ## The short remainder of a periodic integral -/

private lemma range_interval {g : ℝ → ℝ} {A B x y : ℝ} (hxy : x ≤ y)
    (hi : IntervalIntegrable g volume x y) (h : ∀ t, g t ∈ Icc (-A) B) :
    -(A * (y-x)) ≤ (∫ u in x..y, g u) ∧ (∫ u in x..y, g u) ≤ B * (y-x) := by
  have l : (∫ _ in x..y, -A) ≤ ∫ u in x..y, g u :=
    intervalIntegral.integral_mono_on hxy intervalIntegrable_const hi (fun t _ => (h t).1)
  have r : (∫ u in x..y, g u) ≤ ∫ _ in x..y, B :=
    intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const (fun t _ => (h t).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at l r
  constructor <;> linarith

theorem period_primitive {g : ℝ → ℝ} {L A B : ℝ} (hL : 0 < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A+B)
    (hm : Measurable g) (hp : Function.Periodic g L) (hz : (∫ t in (0:ℝ)..L, g t) = 0)
    (h : ∀ t, g t ∈ Icc (-A) B) (x y : ℝ) :
    |∫ u in x..y, g u| ≤ A*B*L/(A+B) := by
  have hi (s t : ℝ) : IntervalIntegrable g volume s t := by
    apply intervalIntegrable_iff.mpr
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (A+B) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(h u).1, (h u).2]
  have zero (t : ℝ) : (∫ u in t..t+L, g u) = 0 := by
    rw [hp.intervalIntegral_add_eq t 0, zero_add, hz]
  let k : ℤ := ⌊(y-x)/L⌋
  let z := x + k • L
  have hzy : z ≤ y := by
    have t := (le_div_iff₀ hL).mp (Int.floor_le ((y-x)/L))
    rw [show z = x + (k:ℝ)*L by unfold z; rw [zsmul_eq_mul]]
    unfold k
    linarith
  have hyz : y ≤ z+L := by
    have t := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((y-x)/L))
    rw [show z = x + (k:ℝ)*L by unfold z; rw [zsmul_eq_mul]]
    unfold k
    linarith
  have hxz : (∫ u in x..z, g u) = 0 := by
    dsimp [z]
    rw [hp.intervalIntegral_add_zsmul_eq k x hi, zero, smul_zero]
  have split := intervalIntegral.integral_add_adjacent_intervals (hi x z) (hi z y)
  rw [hxz, zero_add] at split
  have comp := intervalIntegral.integral_add_adjacent_intervals (hi z y) (hi y (z+L))
  rw [zero] at comp
  obtain ⟨l, r⟩ := range_interval hzy (hi z y) h
  obtain ⟨l', r'⟩ := range_interval hyz (hi y (z+L)) h
  rw [← split, le_div_iff₀ hAB, ← abs_of_pos hAB, ← abs_mul, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l hB,
      mul_le_mul_of_nonneg_left r' hA, congrArg (fun v : ℝ => A*v) comp]
  · linarith only [mul_le_mul_of_nonneg_left r hA,
      mul_le_mul_of_nonneg_left l' hB, congrArg (fun v : ℝ => B*v) comp]

/--
info: 'RiemannResearch.Analysis.PeriodicWeightedTailIntegral.clip_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clip_of_primitive

/--
info: 'RiemannResearch.Analysis.PeriodicWeightedTailIntegral.period_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms period_primitive

end RiemannResearch.Analysis.PeriodicWeightedTailIntegral
