import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleRigidity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially small samples on the positive zeta ordinates

Source: *Mellin sampling at zeta ordinates*, p. 7. A normalized indicator
and dominated convergence replace the dyadic summation on the real axis.
The logarithmic integral and the transfer to ordinate counts are hypotheses.
-/

noncomputable section
open Filter Set MeasureTheory Real Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleSmall
open AriasRodgersHeight ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap
open MicroscopicRankCover

open UnitProbe.MellinSampling

def sublevel (F : ℝ → ℝ) (b R : ℝ) : Set ℝ :=
  {u | u ∈ Ioc 0 R ∧ |F u| ≤ exp (-b * R)}

def logWeight (F : ℝ → ℝ) (M v t : ℝ) : ℝ :=
  log (M / |F t|) / (t ^ 2 + v ^ 2)

def Transfer (F : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → Tendsto (fun R : ℝ =>
    fraction (fun u => |F u| ≤ exp (-b * R)) R -
      volume.real (sublevel F b R) / R) atTop (𝓝 0)

/-- For a union of O(R) intervals, after division by the total zero count,
the two endpoint errors on each interval are bounded by e(R)/R. The
remaining global error d(R) accounts for the main term and any truncation. -/
def EndpointBudget (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (e d : ℝ → ℝ), Tendsto e atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
    ∀ᶠ R : ℝ in atTop, ∃ (s : Finset ℕ) (a b : ℕ → ℝ),
      (s.card : ℝ) ≤ C * R ∧ 0 ≤ e R ∧
      |f R - ∑ i ∈ s, (a i - b i)| ≤ d R ∧
      ∀ i ∈ s, |a i| ≤ e R / R ∧ |b i| ≤ e R / R

theorem transfer_of_endpoints {f : ℝ → ℝ} (h : EndpointBudget f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, e, d, he, hd, h⟩ := h
  have hlim := hd.add (he.const_mul (2 * C))
  simp only [mul_zero, add_zero] at hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hlim.eventually (gt_mem_nhds hε),
    eventually_gt_atTop (0 : ℝ)] with R h hεR hR
  obtain ⟨s, a, b, hs, hp, hsum, hab⟩ := h
  have ha : |∑ i ∈ s, (a i - b i)| ≤ 2 * C * e R := by
    calc
      _ ≤ ∑ i ∈ s, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, (e R / R + e R / R) := Finset.sum_le_sum (fun i hi =>
        (abs_sub _ _).trans (add_le_add (hab i hi).1 (hab i hi).2))
      _ = (s.card : ℝ) * (e R / R + e R / R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * R * (e R / R + e R / R) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by field_simp; ring
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hεR
  have hsub := abs_sub_le (f R) (∑ i ∈ s, (a i - b i)) 0
  simp only [sub_zero] at hsub
  exact hsub.trans (add_le_add hsum ha)

/-- On the fixed exponential sublevel set the logarithm dominates a
multiple of R and the quadratic denominator is at most 2R². -/
theorem majorize {F : ℝ → ℝ} {M b R t v : ℝ}
    (hM : 0 < M) (hb : 0 < b) (hv : 0 < v) (hR : v ≤ R)
    (hL : -2 * log M / b ≤ R) (hne : F t ≠ 0) (ht : t ∈ sublevel F b R) :
    1 / R ≤ 4 / b * |logWeight F M v t| := by
  have ht' := ht.1
  have hp : 0 < R := hv.trans_le hR
  have hlog := Real.log_le_log (abs_pos.mpr hne) ht.2
  rw [Real.log_exp] at hlog
  have hl : b * R / 2 ≤ log (M / |F t|) := by
    rw [Real.log_div hM.ne' (abs_pos.mpr hne).ne']
    rw [div_le_iff₀ hb] at hL
    linarith
  have hs : t ^ 2 + v ^ 2 ≤ 2 * R ^ 2 := by
    nlinarith [pow_le_pow_left₀ ht'.1.le ht'.2 2, pow_le_pow_left₀ hv.le hR 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 4 / b))
  unfold logWeight
  rw [div_mul_div_comm, div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl hp.le, mul_le_mul_of_nonneg_left hs hb.le]

/-- The normalized indicator is dominated by a single integrable function.
Its pointwise limit is zero, even at an actual zero of F. -/
theorem small_length {F : ℝ → ℝ} {M v b : ℝ} (hF : Measurable F)
    (hM : 0 < M) (hv : 0 < v) (hne : ∀ᵐ t, F t ≠ 0)
    (hlog : Integrable (logWeight F M v)) (hb : 0 < b) :
    Tendsto (fun R : ℝ => volume.real (sublevel F b R) / R) atTop (𝓝 0) := by
  classical
  let f := fun R : ℝ => (sublevel F b R).indicator (fun _ => 1 / R)
  have hm (R : ℝ) : MeasurableSet (sublevel F b R) :=
    measurableSet_Ioc.inter (measurableSet_le hF.abs measurable_const)
  have hf (R : ℝ) : AEStronglyMeasurable (f R) volume :=
    (measurable_const.indicator (hm R)).aestronglyMeasurable
  have hdom : ∀ᶠ R : ℝ in atTop, ∀ᵐ t, ‖f R t‖ ≤ 4 / b * |logWeight F M v t| := by
    filter_upwards [eventually_ge_atTop v, eventually_ge_atTop (-2 * log M / b)] with R hR hL
    filter_upwards [hne] with t ht
    rw [Real.norm_eq_abs]
    by_cases hs : t ∈ sublevel F b R
    · rw [show f R t = 1 / R from indicator_of_mem hs _, abs_of_pos
        (one_div_pos.mpr (hv.trans_le hR))]
      exact majorize hM hb hv hR hL ht hs
    · rw [show f R t = 0 from indicator_of_notMem hs _, abs_zero]
      positivity
  have hlim (t : ℝ) : Tendsto (fun R => f R t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      by_cases ht : t ∈ sublevel F b R <;> simp [f, ht, hR.le]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      by_cases ht : t ∈ sublevel F b R <;> simp [f, ht, hR.le]
  have ht := tendsto_integral_filter_of_dominated_convergence (F := f)
    (f := fun _ => (0 : ℝ)) (μ := volume) (l := atTop)
    (fun t => 4 / b * |logWeight F M v t|) (Eventually.of_forall hf) hdom
    (hlog.abs.const_mul _) (ae_of_all _ hlim)
  simp only [integral_zero] at ht
  apply ht.congr'
  filter_upwards with R
  unfold f
  rw [integral_indicator_const _ (hm R), smul_eq_mul, ← mul_div_assoc, mul_one]

/-- Below δR, count every label. Above δR the moving threshold is
bounded by the fixed threshold exp(-cδR). -/
theorem split_count (F : ℝ → ℝ) (δ R : ℝ) {c : ℝ} (hc : 0 < c) :
    fraction (fun u => |F u| ≤ exp (-c * u)) R ≤
      (Ncount 0 (δ * R) : ℝ) / Ncount 0 R +
        fraction (fun u => |F u| ≤ exp (-(c * δ) * R)) R := by
  classical
  let A := hits (fun u => |F u| ≤ exp (-c * u)) R
  let B := hits (fun u => |F u| ≤ exp (-(c * δ) * R)) R
  have hs : A ⊆ Finset.range (Ncount 0 (δ * R)) ∪ B := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj, hu⟩
    apply Finset.mem_union.mpr
    by_cases h : ordinate j ≤ δ * R
    · exact Or.inl (Finset.mem_range.mpr ((ordinate_le_iff_count _ _).mp h))
    · refine Or.inr (Finset.mem_filter.mpr ⟨hj, hu.trans (Real.exp_le_exp.mpr ?_)⟩)
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hc.le]
  have hn : A.card ≤ Ncount 0 (δ * R) + B.card := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hn

/-- Page 7: the fraction of positive ordinate labels at which the
transform is exponentially small tends to zero. -/
theorem small_density {F : ℝ → ℝ} {M v : ℝ} (hF : Measurable F)
    (hM : 0 < M) (hv : 0 < v) (hne : ∀ᵐ t, F t ≠ 0)
    (hlog : Integrable (logWeight F M v)) (htr : Transfer F)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fraction (fun u => |F u| ≤ exp (-c * u))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  have hb := mul_pos hc hd
  have h0 := (htr (c * δ) hb).add (small_length hF hM hv hne hlog hb)
  simp only [sub_add_cancel, add_zero] at h0
  have h1 := (MellinSamplePositive.count_ratio hd.le).add h0
  rw [add_zero] at h1
  have hδε : δ < ε := half_lt_self hε
  filter_upwards [h1.eventually (gt_mem_nhds hδε)] with R hR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold fraction; positivity)]
  exact (split_count F δ R hc).trans_lt hR

end RiemannResearch.Analysis.MellinSampleSmall
