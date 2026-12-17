import RiemannResearch.Analysis.FordZaharescuVariation
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

/-!
# Total variation after subtracting a diffuse signed bias

Compact Orbit, Ford–Zaharescu section, total variation entry. We use the
full signed-measure norm, retaining multiplicities. Absolute integrability
of the bias suffices for the asymptotic assertion. No RH input.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Zeta23
open scoped Topology BigOperators NNReal ENNReal

namespace RiemannResearch.Analysis.CircleOccurrenceVariation

variable {ι : Type*} [Fintype ι]
variable (H : Measure UnitAddCircle) [NullSingletonClass H]

/-- The diffuse part can have either sign. The formula holds as measures. -/
theorem diffuse_variation (p : ι → UnitAddCircle) (w : ℝ≥0)
    {f : UnitAddCircle → ℝ} (hf : Measurable f) (hi : Integrable f H) :
    ((w • atoms p).toSignedMeasure - H.withDensityᵥ f).totalVariation =
      w • atoms p + H.withDensity (fun x => ENNReal.ofReal |f x|) := by
  let A := w • atoms p
  let B := H.withDensity (fun x => ENNReal.ofReal (f x))
  let D := H.withDensity (fun x => ENNReal.ofReal (-f x))
  have : IsFiniteMeasure A := by unfold A; infer_instance
  have : IsFiniteMeasure B := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure D := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hab : A.MutuallySingular B :=
    ((atoms_mutuallySingular H p).smul_nnreal w).mono_ac
      Measure.AbsolutelyContinuous.rfl (withDensity_absolutelyContinuous _ _)
  have hdb : D.MutuallySingular B := (withDensity_ofReal_mutuallySingular hf).symm
  let j : JordanDecomposition UnitAddCircle :=
    { posPart := A + D
      negPart := B
      mutuallySingular := hab.add_left hdb }
  have hadd : (A + D).toSignedMeasure = A.toSignedMeasure + D.toSignedMeasure := by
    ext i hi'
    rw [toSignedMeasure_apply_measurable hi', _root_.add_apply,
      toSignedMeasure_apply_measurable hi', toSignedMeasure_apply_measurable hi',
      measureReal_add_apply]
  have hj : (A.toSignedMeasure - H.withDensityᵥ f).toJordanDecomposition = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi]
    change A.toSignedMeasure - (B.toSignedMeasure - D.toSignedMeasure) =
      (A + D).toSignedMeasure - B.toSignedMeasure
    rw [hadd]
    abel
  have hd : D + B = H.withDensity (fun x => ENNReal.ofReal |f x|) := by
    unfold D B
    rw [← withDensity_add_right _ hf.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.add_apply]
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), zero_add]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, add_zero]
  rw [SignedMeasure.totalVariation, hj]
  change A + D + B = A + _
  rw [add_assoc, hd]

variable [IsProbabilityMeasure H]

theorem corrected_mass (p : ι → UnitAddCircle) (w : ℝ≥0)
    {b : UnitAddCircle → ℝ} (hb : Measurable b) (hi : Integrable b H) :
    (centeredMeasure H p w - H.withDensityᵥ b).totalVariation.real univ =
      (w : ℝ) * Fintype.card ι + ∫ x, |(w : ℝ) * Fintype.card ι + b x| ∂H := by
  let c : ℝ≥0 := w * Fintype.card ι
  let f := fun x => (c : ℝ) + b x
  have hf : Measurable f := measurable_const.add hb
  have hfi : Integrable f H := (integrable_const _).add hi
  have he : (c • H).toSignedMeasure = H.withDensityᵥ (fun _ => (c : ℝ)) := by
    ext s hs
    rw [toSignedMeasure_apply_measurable hs, withDensityᵥ_apply (integrable_const _) hs,
      setIntegral_const, measureReal_nnreal_smul_apply, smul_eq_mul, mul_comm]
  have ht : centeredMeasure H p w - H.withDensityᵥ b =
      (w • atoms p).toSignedMeasure - H.withDensityᵥ f := by
    unfold centeredMeasure
    rw [← sub_add_eq_sub_sub, he, withDensityᵥ_add' (integrable_const _) hi]
  have ha : (atoms p).real univ = Fintype.card ι := by
    simp [Measure.real, atoms, Measure.finsetSum_apply]
  have hm : (H.withDensity (fun x => ENNReal.ofReal |f x|)).real univ = ∫ x, |f x| ∂H := by
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (f x)) hfi.abs.aestronglyMeasurable).symm
  have := isFiniteMeasure_withDensity_ofReal hfi.abs.2
  rw [ht, diffuse_variation H p w hf hfi, measureReal_add_apply, hm,
    measureReal_nnreal_smul_apply, ha]
  simp only [f, c, NNReal.coe_mul, NNReal.coe_natCast]

end RiemannResearch.Analysis.CircleOccurrenceVariation

namespace RiemannResearch.Analysis.FordZaharescuVariation
open ActualZeroOrdinate CircleOccurrenceVariation

private instance : NullSingletonClass haar := by
  let : Nontrivial UnitAddCircle := (ZMod.toAddCircle_injective (N := 2)).nontrivial
  infer_instance

theorem corrected_variation (α : ℝ) {T : ℝ} (ht : 0 < T) {b : UnitAddCircle → ℝ}
    (hb : Measurable b) (hi : Integrable b haar) :
    (signed α T - haar.withDensityᵥ b).totalVariation.real univ =
      (Ncount 0 T : ℝ) / T + ∫ x, |(Ncount 0 T : ℝ) / T + b x| ∂haar := by
  rw [signed, corrected_mass haar _ _ hb hi, card_copies,
    Real.coe_toNNReal _ (inv_nonneg.mpr ht.le), inv_mul_eq_div]

/-- The exact excess is the integral of the negative tail, doubled. -/
theorem variation_excess (α : ℝ) {T : ℝ} (ht : 0 < T) {b : UnitAddCircle → ℝ}
    (hb : Measurable b) (hi : Integrable b haar) (hz : ∫ x, b x ∂haar = 0) :
    (signed α T - haar.withDensityᵥ b).totalVariation.real univ -
      2 * (Ncount 0 T : ℝ) / T =
      ∫ x, (|(Ncount 0 T : ℝ) / T + b x| - ((Ncount 0 T : ℝ) / T + b x)) ∂haar := by
  have hf : Integrable (fun x => (Ncount 0 T : ℝ) / T + b x) haar :=
    (integrable_const _).add hi
  rw [corrected_variation α ht hb hi, integral_sub hf.abs hf,
    integral_add (integrable_const _) hi, hz, integral_const, probReal_univ, one_smul]
  ring

theorem variation_at_floor (α : ℝ) {T : ℝ} (ht : 0 < T) {b : UnitAddCircle → ℝ}
    (hb : Measurable b) (hi : Integrable b haar) (hz : ∫ x, b x ∂haar = 0)
    (hfloor : ∀ᵐ x ∂haar, -((Ncount 0 T : ℝ) / T) ≤ b x) :
    (signed α T - haar.withDensityᵥ b).totalVariation.real univ = 2 * (Ncount 0 T : ℝ) / T := by
  apply sub_eq_zero.mp
  rw [variation_excess α ht hb hi hz]
  apply integral_eq_zero_of_ae
  filter_upwards [hfloor] with x hx
  exact sub_eq_zero.mpr (abs_of_nonneg (by linarith))

private theorem count_rate_top :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / T) atTop atTop := by
  have hc := (pairing_norm_div_log_tendsto 0).eventually_const_le
    (show 1 / Real.pi / 2 < 1 / Real.pi by linarith [show (0:ℝ) < 1 / Real.pi by positivity])
  apply tendsto_atTop_mono' _ _ (Real.tendsto_log_atTop.const_mul_atTop
    (show 0 < 1 / Real.pi / 4 by positivity))
  filter_upwards [hc, eventually_gt_atTop (1 : ℝ)] with T h ht
  rw [pairing_norm _ (zero_lt_one.trans ht), le_div_iff₀ (Real.log_pos ht)] at h
  rw [mul_div_assoc] at h
  linarith

/-- The absolute o(1) correction requires no lower bound on the density. -/
theorem integrable_variation_limit (α : ℝ) {b : UnitAddCircle → ℝ}
    (hb : Measurable b) (hi : Integrable b haar) (hz : ∫ x, b x ∂haar = 0) :
    Tendsto (fun T : ℝ => (signed α T - haar.withDensityᵥ b).totalVariation.real univ -
      2 * (Ncount 0 T : ℝ) / T) atTop (𝓝 0) := by
  let g := fun (T : ℝ) (x : UnitAddCircle) =>
    |(Ncount 0 T : ℝ) / T + b x| - ((Ncount 0 T : ℝ) / T + b x)
  have hlim : Tendsto (fun T => ∫ x, g T x ∂haar) atTop (𝓝 (∫ _x, (0 : ℝ) ∂haar)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * |b x|)
    · exact Eventually.of_forall fun T =>
        (((measurable_const.add hb).abs.sub (measurable_const.add hb)).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
      apply Eventually.of_forall
      intro x
      have hc : 0 ≤ (Ncount 0 T : ℝ) / T := by positivity
      unfold g
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
      linarith [abs_add_le ((Ncount 0 T : ℝ) / T) (b x), abs_of_nonneg hc, neg_le_abs (b x)]
    · exact hi.abs.const_mul 2
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [count_rate_top.eventually_ge_atTop (-b x)] with T ht
      unfold g
      rw [abs_of_nonneg (by change -b x ≤ (Ncount 0 T : ℝ) / T at ht; linarith), sub_self]
  rw [integral_zero] at hlim
  exact hlim.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact (variation_excess α ht hb hi hz).symm)

open Lean in
run_cmd do
  for decl in [``diffuse_variation,
               ``corrected_mass,
               ``corrected_variation,
               ``variation_at_floor,
               ``integrable_variation_limit] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.FordZaharescuVariation
