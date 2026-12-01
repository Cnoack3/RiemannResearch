import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap
import RiemannResearch.Analysis.SineWindowLogarithm
import RiemannResearch.RH.ParetoResidueMovingSineLimit

/-! # Signed discrepancy on adjacent width intervals

Goldston, Lee, Schettler and Suriajaya, §§3 and 5 of arXiv:2503.15449,
supply the uniform actual triangle estimate on paper. The sine variance
and the finite moving Mellin error are evaluated separately below.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance
open RiemannResearch.RH.Pareto.ResidueMellin

/-- The signed discrepancy of cumulative strictly positive pair counts. -/
def movingPairDiscrepancy (T : ℝ) (m : ℕ) (c u : ℝ) : ℝ :=
  positiveGapMass T u - ∫ x in (0 : ℝ)..u, squarePeriodPair m c x

private theorem mellinPrimitive_integrable {m : ℕ} {c v : ℝ} (hm : 2 ≤ m)
    (hc : (m : ℝ) + 1 ≤ c ∧ c ≤ 2 * ((m : ℝ) + 1)) (hv : 0 ≤ v)
    (hw : 2 * Real.pi * v ≤ Real.log ((m : ℝ) + 1)) :
    IntervalIntegrable (fun u => ∫ x in (0 : ℝ)..u, squarePeriodPair m c x) volume 0 v := by
  let s := fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hd : IntervalIntegrable (fun x => squarePeriodPair m c x - s x) volume 0 v := by
    apply (intervalIntegrable_const (c := squarePeriodPairError m)).mono_fun'
      (((measurable_squarePeriodPair m c).sub hs.measurable).aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le hv] at hx
    exact squarePeriod_pair_growingWindow_bound hm hc.1 hc.2 hw
      (x := x) (by simpa only [abs_of_pos hx.1] using hx.2)
  have hi : IntervalIntegrable (squarePeriodPair m c) volume 0 v := by
    simpa only [sub_add_cancel] using hd.add (hs.intervalIntegrable 0 v)
  exact (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).intervalIntegrable

/-- Finite one-width identity, including the Mellin remainder with its sign. -/
theorem widthIntegral_eq_triangle_difference {T c v : ℝ} {m : ℕ}
    (hT : 1 < T) (hm : 2 ≤ m) (hc : (m : ℝ) + 1 ≤ c ∧ c ≤ 2 * ((m : ℝ) + 1))
    (hv : 0 ≤ v) (hw : 2 * Real.pi * v ≤ Real.log ((m : ℝ) + 1)) :
    2 * (∫ u in (0 : ℝ)..v, movingPairDiscrepancy T m c u) =
      v * (1 - (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) +
      unfoldedWindowEnergy T v - sineWindowEnergy v -
      2 * (∫ u in (0 : ℝ)..v, (∫ x in (0 : ℝ)..u, squarePeriodPair m c x) - sineGapMass u) := by
  have hi := mellinPrimitive_integrable hm hc hv hw
  unfold movingPairDiscrepancy unfoldedWindowEnergy sineWindowEnergy
  rw [physicalTriangle_eq_collision_add_positive_gaps hT hv,
    intervalIntegral.integral_sub (positiveGapMass_mono hT).intervalIntegrable hi,
    intervalIntegral.integral_sub hi sineGapMass_mono.intervalIntegrable]
  ring

private theorem mellinPrimitive_error {m : ℕ} {c v : ℝ} (hm : 2 ≤ m)
    (hc : (m : ℝ) + 1 ≤ c ∧ c ≤ 2 * ((m : ℝ) + 1)) (hv : 0 ≤ v)
    (hw : 2 * Real.pi * v ≤ Real.log ((m : ℝ) + 1)) :
    |∫ u in (0 : ℝ)..v, (∫ x in (0 : ℝ)..u, squarePeriodPair m c x) - sineGapMass u| ≤
      v ^ 2 / 2 * squarePeriodPairError m := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun u => (∫ x in (0 : ℝ)..u, squarePeriodPair m c x) - sineGapMass u)
    (g := fun u => u * squarePeriodPairError m) hv
    (Eventually.of_forall (fun u hu => by
      have hu' := (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 2 * Real.pi)).trans hw
      exact squarePeriod_pair_integral_growingWindow_bound hm hc.1 hc.2 hu.1.le hu'))
    ((continuous_id.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const, integral_id] at h
  simpa [Real.norm_eq_abs] using h

/-- The common log term disappears already at a single width. The inputs E
and B bound the actual and sine triangle remainders, respectively. -/
theorem widthAverage_centered_bound {T c v E B : ℝ} {m : ℕ}
    (hT : 1 < T) (hm : 2 ≤ m) (hc : (m : ℝ) + 1 ≤ c ∧ c ≤ 2 * ((m : ℝ) + 1))
    (hv : 0 < v) (hw : 2 * Real.pi * v ≤ Real.log ((m : ℝ) + 1))
    (hact : |unfoldedWindowEnergy T v - v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤ E)
    (hsine : |sineWindowEnergy v - v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤ B) :
    |(∫ u in (0 : ℝ)..v, movingPairDiscrepancy T m c u) / v -
      (1 - (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) / 2| ≤
      (E + B) / (2 * v) + v / 2 * squarePeriodPairError m := by
  have hid := widthIntegral_eq_triangle_difference hT hm hc hv.le hw
  have hmod := abs_le.mp (mellinPrimitive_error hm hc hv.le hw)
  obtain ⟨al, au⟩ := abs_le.mp hact
  obtain ⟨sl, su⟩ := abs_le.mp hsine
  rw [show ∀ x y : ℝ, x / v - y / 2 = (2 * x - v * y) / (2 * v) by
    intros; field_simp [hv.ne'] <;> ring, abs_div, abs_of_pos (by positivity : 0 < 2 * v),
    div_le_iff₀ (by positivity : 0 < 2 * v)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity : 2 * v ≠ 0)]
  exact abs_le.mpr ⟨by nlinarith only [hid, al, su, hmod.2], by nlinarith only [hid, au, sl, hmod.1]⟩

/-- One signed width average tracks the moving collision intercept. -/
theorem widthAverage_collision_centered_tendsto (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hsmall : Tendsto (fun T => q T / (Real.log T / (2 * Real.pi))) atTop (𝓝 0))
    (m : ℝ → ℕ) (c : ℝ → ℝ) (hm : Tendsto m atTop atTop)
    (hmodel : Tendsto (fun T => q T / Real.log ((m T : ℝ) + 1)) atTop (𝓝 0))
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ) + 1 ≤ c T ∧ c T ≤ 2 * ((m T : ℝ) + 1)) :
    Tendsto (fun T => (∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) (c T) u) / q T -
      (1 - (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) / 2) atTop (𝓝 0) := by
  obtain ⟨A, hA, hraw⟩ := hG
  obtain ⟨B, _, hB⟩ := sineWindowEnergy_log_bounded
  let K := (4 + 2 * squarePeriodErrorConstant) * squarePeriodErrorConstant
  have hlog := logHeight_atTop.comp hm
  have hinv : Tendsto (fun T => (Real.sqrt (q T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hq)
  have hlim := (((hsmall.const_mul (A / 2)).add (hinv.const_mul A)).add
    ((tendsto_inv_atTop_zero.comp hq).const_mul (B / 2))).add (hmodel.const_mul (K / 2))
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_ge_atTop 1, hraw, hc,
    hm.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hsmall.eventually_lt_const zero_lt_one,
    hmodel.eventually_lt_const (by positivity : 0 < 1 / (2 * Real.pi))] with T ht hv hr hc' hm' hl hs hw
  let v := q T
  let L := Real.log T / (2 * Real.pi)
  let l := Real.log ((m T : ℝ) + 1)
  have hp : 0 < v := zero_lt_one.trans_le hv
  have hL : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have vL : v ≤ L := by simpa [L, v] using ((div_lt_iff₀ hL).mp hs).le
  have vl : 2 * Real.pi * v ≤ l := by
    have h := (div_lt_div_iff₀ hl' (by positivity : 0 < 2 * Real.pi)).mp hw
    change 2 * Real.pi * q T ≤ Real.log ((m T : ℝ) + 1)
    linarith
  have bound := widthAverage_centered_bound ht hm' hc' hp vl (hr v hv vL) (hB v hv)
  have he := squarePeriodPairError_le_inv_log hl
  have hroot : Real.sqrt (Real.log (2 + v)) ≤ 2 * Real.sqrt v := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + v)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h, hv, Real.sq_sqrt hp.le]⟩
  apply bound.trans
  change (A * (v ^ 2 / L + Real.sqrt (Real.log (2 + v))) + B) / (2 * v) + v / 2 * squarePeriodPairError (m T) ≤
    A / 2 * (v / L) + A * (Real.sqrt v)⁻¹ + B / 2 * v⁻¹ + K / 2 * (v / l)
  calc
    _ ≤ (A * (v ^ 2 / L + 2 * Real.sqrt v) + B) / (2 * v) + v / 2 * (K / l) :=
      add_le_add (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hroot) hA) le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by
      have hs : Real.sqrt v / v = (Real.sqrt v)⁻¹ := by
        apply (div_eq_iff hp.ne').2
        calc Real.sqrt v = (Real.sqrt v)⁻¹ * (Real.sqrt v) ^ 2 := by
               field_simp [(Real.sqrt_pos.mpr hp).ne']
             _ = _ := by rw [Real.sq_sqrt hp.le]
      rw [← hs]
      field_simp [hp.ne', hL.ne', hl'.ne'] <;> ring

/-- The difference of the two signed averages converges to zero. The center
may move anywhere in its height band. No hypothesis on collisions occurs. -/
theorem adjacentWidth_movingMellin_tendsto (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hsmall : Tendsto (fun T => q T / (Real.log T / (2 * Real.pi))) atTop (𝓝 0))
    (m : ℝ → ℕ) (c : ℝ → ℝ) (hm : Tendsto m atTop atTop)
    (hmodel : Tendsto (fun T => q T / Real.log ((m T : ℝ) + 1)) atTop (𝓝 0))
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ) + 1 ≤ c T ∧ c T ≤ 2 * ((m T : ℝ) + 1)) :
    Tendsto (fun T => ((∫ u in (q T)..(2 * q T), movingPairDiscrepancy T (m T) (c T) u) -
      (∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) (c T) u)) / q T) atTop (𝓝 0) := by
  let q₂ := fun T => 2 * q T
  have h₂ : Tendsto q₂ atTop atTop := hq.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have dbl {x : ℝ → ℝ} (h : Tendsto (fun T => q T / x T) atTop (𝓝 0)) :
      Tendsto (fun T => q₂ T / x T) atTop (𝓝 0) := by
    simpa only [q₂, mul_div_assoc, mul_zero] using h.const_mul 2
  have hs := widthAverage_collision_centered_tendsto hG hq hsmall m c hm hmodel hc
  have hd := widthAverage_collision_centered_tendsto hG h₂ (dbl hsmall) m c hm (dbl hmodel) hc
  have h := (hd.sub hs).const_mul 2
  simp only [sub_self, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually_gt_atTop 0, hc, hm.eventually_ge_atTop 2,
    (logHeight_atTop.comp hm).eventually_gt_atTop 0,
    (dbl hmodel).eventually_lt_const (by positivity : 0 < 1 / (2 * Real.pi))] with T ht hv hc' hm' hl hw
  have hw' : 2 * Real.pi * (2 * q T) ≤ Real.log ((m T : ℝ) + 1) := by
    have e := (div_lt_div_iff₀ hl (by positivity : 0 < 2 * Real.pi)).mp hw
    dsimp [q₂] at e
    linarith
  have hi := (positiveGapMass_mono ht).intervalIntegrable.sub
    (mellinPrimitive_integrable hm' hc' (by positivity : 0 ≤ 2 * q T) hw')
  have hmid : q T ∈ uIcc 0 (2 * q T) := by rw [uIcc_of_le (by positivity)]; exact ⟨hv.le, by linarith⟩
  have hleft := hi.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hmid)
  have hright := hi.mono_set (Set.uIcc_subset_uIcc hmid right_mem_uIcc)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  change (∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) (c T) u) +
    (∫ u in (q T)..(2 * q T), movingPairDiscrepancy T (m T) (c T) u) =
    (∫ u in (0 : ℝ)..(2 * q T), movingPairDiscrepancy T (m T) (c T) u) at hadd
  dsimp only [q₂, Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  rw [← hadd]
  field_simp [hv.ne'] <;> ring

/-- At the actual height as model center, the admissible band implies the
model-side scale condition from the single arithmetic condition q=o(log T). -/
theorem adjacentWidth_sameHeight_tendsto (hG : GLSSPhysicalUnitTriangle)
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hsmall : Tendsto (fun T => q T / Real.log T) atTop (𝓝 0))
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop)
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ) + 1 ≤ T ∧ T ≤ 2 * ((m T : ℝ) + 1)) :
    Tendsto (fun T => ((∫ u in (q T)..(2 * q T), movingPairDiscrepancy T (m T) T u) -
      (∫ u in (0 : ℝ)..(q T), movingPairDiscrepancy T (m T) T u)) / q T) atTop (𝓝 0) := by
  apply adjacentWidth_movingMellin_tendsto hG hq _ m id hm _ hc
  · have h := hsmall.mul_const (2 * Real.pi)
    simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, zero_mul] using h
  · have hu := hsmall.const_mul 2
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [hq.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ),
      hc, hm.eventually_ge_atTop 2] with T hq' ht hb hm'
    let H := (m T : ℝ) + 1
    have hH : 2 ≤ H := by
      have e : (2 : ℝ) ≤ m T := by exact_mod_cast hm'
      dsimp [H]; linarith
    have hp : 0 < Real.log H := Real.log_pos (by linarith)
    have hlog := Real.log_le_log (zero_lt_one.trans ht) hb.2
    change Real.log T ≤ Real.log (2 * H) at hlog
    rw [Real.log_mul (by norm_num) (by linarith : H ≠ 0)] at hlog
    have hupper : Real.log T ≤ 2 * Real.log H := by
      linarith only [hlog, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hH]
    change ‖q T / Real.log H‖ ≤ 2 * (q T / Real.log T)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hq' hp), ← mul_div_assoc]
    apply (div_le_div_iff₀ hp (Real.log_pos ht)).2
    nlinarith only [mul_le_mul_of_nonneg_left hupper hq'.le]

end RiemannResearch.Analysis.MontgomeryPositiveGap
