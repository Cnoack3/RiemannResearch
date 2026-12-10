import RiemannResearch.Analysis.ContourJointVoid
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The height-sampled counting measure of zeta occurrences

The DPP Atlas's canonical height process uses actual signed occurrence
ranks, so a repeated ordinate produces repeated Dirac mass. The half-open
physical count and the multiwindow signed exclusion test identify actual
Borel events of the same probability law. See Arias de Reyna and Rodgers,
Expositiones Mathematicae (2024), Theorem 2, for the unfolding convention.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped ENNReal Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersHeight
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap
open RiemannResearch.Probability.JointVoidGrid ContourWindowExclusion

def unfoldedConfiguration (T t : ℝ) : Measure ℝ :=
  Measure.sum fun j : ℤ => Measure.dirac (unfoldingScale T * (signedOrdinate j - t))

theorem measurable_unfoldedConfiguration (T : ℝ) : Measurable (unfoldedConfiguration T) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [unfoldedConfiguration, Measure.sum_apply _ hB]
  apply Measurable.ennreal_tsum
  intro j
  exact (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp
    (measurable_const.mul (measurable_const.sub measurable_id)))

def unfoldedLaw (T : ℝ) : Measure (Measure ℝ) := (heightMeasure T).map (unfoldedConfiguration T)

theorem unfoldedLaw_probability {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (unfoldedLaw T) := by
  letI := heightMeasure_probability hT
  exact Measure.isProbabilityMeasure_map (measurable_unfoldedConfiguration T).aemeasurable

theorem first_factorial_window (B : Set ℝ) (hB : MeasurableSet B) (T t : ℝ) :
    physicalTest (k := 0) (fun v => B.indicator (fun _ : ℝ => (1:ℝ)) (v 0)) T t =
      (unfoldedConfiguration T t).real B := by
  classical
  rw [first_factorial_rank_sum, measureReal_def, unfoldedConfiguration, Measure.sum_apply _ hB,
    ENNReal.tsum_toReal_eq (fun j => measure_ne_top (Measure.dirac _) B)]
  apply tsum_congr
  intro j
  by_cases h : scaledPosition T t j ∈ B <;>
    simp [Measure.dirac_apply' _ hB, Set.indicator_apply, scaledPosition] at h ⊢ <;>
    simp [h]

/-- The mean of the actual measure-valued law on every bounded Borel window
converges to its length, regardless of its boundary. -/
theorem unfoldedLaw_first_intensity (B K : Set ℝ) (hB : MeasurableSet B)
    (hK : IsCompact K) (hBK : B ⊆ K) :
    Tendsto (fun T => ∫ c, c.real B ∂unfoldedLaw T) atTop (𝓝 (volume.real B)) := by
  have hm : Measurable fun c : Measure ℝ => c.real B := (Measure.measurable_coe hB).ennreal_toReal
  apply (first_factorial_borel B K hB hK hBK).congr
  intro T
  rw [unfoldedLaw, integral_map (measurable_unfoldedConfiguration T).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun t => first_factorial_window B hB T t

/-- Exact count, including every tie, once the translated window is above height zero. -/
theorem unfoldedConfiguration_Ioc {T t a b : ℝ} (hs : 0 < unfoldingScale T)
    (ha : 0 ≤ t + a / unfoldingScale T) (hab : a ≤ b) :
    unfoldedConfiguration T t (Ioc a b) =
      (Ncount (t + a / unfoldingScale T) (t + b / unfoldingScale T) : ℝ≥0∞) := by
  classical
  let L := unfoldingScale T
  let u := t + a/L
  let v := t + b/L
  have huv : u ≤ v := by dsimp [u,v]; linarith [div_le_div_of_nonneg_right hab hs.le]
  let I := Finset.Ico (Ncount 0 u) (Ncount 0 v)
  let S := I.image Int.ofNat
  have hx (γ : ℝ) : L * (γ-t) ∈ Ioc a b ↔ u < γ ∧ γ ≤ v := by
    change (a < L * (γ-t) ∧ L * (γ-t) ≤ b) ↔ t + a/L < γ ∧ γ ≤ t + b/L
    rw [mul_comm L (γ-t), ← div_lt_iff₀ hs, ← le_div_iff₀ hs]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have hocc (j : ℕ) : L*(ordinate j-t) ∈ Ioc a b ↔ j ∈ I := by
    rw [hx, Finset.mem_Ico, ordinate_le_iff_count j v]
    have hlo : u < ordinate j ↔ Ncount 0 u ≤ j := by
      rw [← not_le, ordinate_le_iff_count j u, not_lt]
    rw [hlo]
  have hlabel (z : ℤ) : L*(signedOrdinate z-t) ∈ Ioc a b ↔ z ∈ S := by
    cases z with
    | ofNat j =>
      simpa [signedOrdinate, S, Finset.mem_image] using hocc j
    | negSucc j =>
      obtain ⟨U,hU,he⟩ := exists_cutoff_ordinate j
      have hp : 0 < ordinate j := by rw [he]; exact (cutoffOrdinate_bounds hU).1
      have hlo : ¬ u < -(ordinate j) := by change 0 ≤ u at ha; linarith
      rw [hx]
      simp [signedOrdinate, hlo, S]
  have hcount := Ncount_add (a := 0) (b := u) (c := v) ha huv
  have hc : I.card = Ncount u v := by
    change (Finset.Ico (Ncount 0 u) (Ncount 0 v)).card = _
    rw [Nat.card_Ico]
    omega
  calc
    _ = ∑' z : ℤ, if z ∈ S then (1 : ℝ≥0∞) else 0 := by
      rw [unfoldedConfiguration, Measure.sum_apply _ measurableSet_Ioc]
      apply tsum_congr
      intro z
      simp only [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply, Pi.one_apply]
      change (if L*(signedOrdinate z-t) ∈ Ioc a b then 1 else 0) = _
      simp only [hlabel z]
    _ = ∑ z ∈ S, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := S) (fun z hz => if_neg hz)]
      exact Finset.sum_congr rfl fun z hz => if_pos hz
    _ = _ := by simp [S, Finset.card_image_of_injective _ Int.ofNat_injective, hc, u, v, L]

/-- The real joint-hole probability is computed from the same height-sampled
process on arbitrary finite unions; disjointness of the cells is unnecessary. -/
theorem unfoldedLaw_joint_hole {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i) {T : ℝ} (hT : 1 < T)
    (ha : ∀ i ∈ s, 0 ≤ T + a i / unfoldingScale T) :
    (unfoldedLaw T).real {m | m (⋃ i ∈ s, Ioc (a i) (b i)) = 0} = dyadicJointHole T s a b := by
  classical
  let B := ⋃ i ∈ s, Ioc (a i) (b i)
  have hB : MeasurableSet B := s.measurableSet_biUnion fun _ _ => measurableSet_Ioc
  let E := {m : Measure ℝ | m B = 0}
  have hE : MeasurableSet E := (Measure.measurable_coe hB) (measurableSet_singleton 0)
  have hS : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hp : 0 < T := zero_lt_one.trans hT
  change (unfoldedLaw T).real E = _
  rw [unfoldedLaw,measureReal_def,Measure.map_apply (measurable_unfoldedConfiguration T) hE]
  change (heightMeasure T).real (unfoldedConfiguration T ⁻¹' E) = _
  rw [← integral_indicator_one ((measurable_unfoldedConfiguration T) hE)]
  rw [heightMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    smul_eq_mul, dyadicJointHole]
  congr 1
  rw [setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := T) (b := 2*T))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc T (2*T)))] with t ht
  have hc (i : ι) (hi : i ∈ s) := unfoldedConfiguration_Ioc (t := t) (a := a i) (b := b i) hS
    (show 0 ≤ t + a i/unfoldingScale T by linarith [ht.1, ha i hi]) (hab i hi)
  have heq : unfoldedConfiguration T t ∈ E ↔
      ∀ i ∈ s, Ncount (t+a i/unfoldingScale T) (t+b i/unfoldingScale T) = 0 := by
    change unfoldedConfiguration T t (⋃ i ∈ (s : Set ι), Ioc (a i) (b i)) = 0 ↔ _
    rw [measure_biUnion_null_iff s.countable_toSet]
    constructor
    · intro h i hi
      simpa only [hc i hi, Nat.cast_eq_zero] using h i hi
    · intro h i hi
      simp [hc i hi, h i hi]
  simp only [Function.comp_apply, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, heq, jointEmpty_eq_indicator]

/-- The arithmetic avoidance probability from the probability law equals
the exact signed contour product for every fixed finite family at cofinal heights. -/
theorem unfoldedLaw_joint_hole_signed {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    ∀ᶠ T : ℝ in atTop, (unfoldedLaw T).real {m | m (⋃ i ∈ s, Ioc (a i) (b i)) = 0} =
      T⁻¹ * ∫ t in Icc T (2*T), ∏ i ∈ s,
        (1 - test 0 (t+a i/unfoldingScale T) (t+b i/unfoldingScale T)) := by
  let R := ∑ i ∈ s, |a i|
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  filter_upwards [dyadic_joint_hole_signed s a b hab, eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop R, hs.eventually_ge_atTop 1] with T h hT hR hL
  rw [← h]
  apply unfoldedLaw_joint_hole s a b hab hT
  intro i hi
  have hpi := zero_lt_one.trans_le hL
  have hai : |a i| ≤ R := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) hi
  have hdiv : |a i/unfoldingScale T| ≤ |a i| := by
    rw [abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (abs_nonneg (a i))
  linarith [neg_abs_le (a i/unfoldingScale T)]

end RiemannResearch.Analysis.AriasRodgersHeight
