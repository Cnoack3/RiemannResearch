/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TaperedMiddleLargeValues
import RiemannResearch.Analysis.ActualSlopeTwoFiniteLargeValues
import RiemannResearch.Analysis.QuarticDetectorWeakTail
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import Mathlib.Tactic

/-!
# A logarithmic large-values test for the actual middle inverse

See `RH/DyadicInverseLogTransfer.md` for the half-plane argument. The new
comparison uses the full logarithm on the physical line. The Poisson and
rectangle steps are a separate hypothesis in the density implication.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace RiemannResearch.Analysis.InghamInverse

/-- The full cost retains logarithmic growth even past the test scale. -/
def middleLogCost (S : ℝ) (g : ℝ → ℂ) (V : ℝ) : ℝ :=
  ∫ t, Real.log (1 + (‖g t‖ / V) ^ 4) ∂detectorMeasure S

/-- Weak-square control through Z suffices for every retained logarithm
at every scale V. The truncation and the scale can be different. -/
theorem retained_middle_log {S A Z V : ℝ} (hS : 1 ≤ S) (hA : 0 ≤ A)
    {g : ℝ → ℂ} (hg : Continuous g) (hV : 0 < V)
    (hw : ∀ z ∈ Icc 1 Z, (detectorMeasure S).real {t | z < ‖g t‖} ≤ A * S / z ^ 2) :
    (∫ t in {t | ‖g t‖ ≤ Z}, Real.log (1 + (‖g t‖ / V) ^ 4) ∂detectorMeasure S) ≤
      Real.pi * ((A + 3) * S / V ^ 2) := by
  have hs := zero_lt_one.trans_le hS
  let μ := detectorMeasure S
  let E := {t | ‖g t‖ ≤ Z}
  have hE : MeasurableSet E := measurableSet_le hg.norm.measurable measurable_const
  have hμ : μ.real univ ≤ (A + 3) * S := by
    dsimp [μ, detectorMeasure]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith only [hs])]
    nlinarith only [mul_nonneg hA hs.le, hs]
  let F := fun t => g t / (V : ℂ)
  have hn (t : ℝ) : ‖F t‖ = ‖g t‖ / V := by
    simp [F, abs_of_pos hV]
  have htail (z : ℝ) (hz : 0 < z) :
      (μ.restrict E).real {t | z < ‖F t‖} ≤ (A + 3) * S / V ^ 2 / z ^ 2 := by
    have hp := mul_pos hz hV
    rw [measureReal_restrict_apply' hE, show (A + 3) * S / V ^ 2 / z ^ 2 =
      (A + 3) * S / (z * V) ^ 2 by field_simp]
    have hsub : {t | z < ‖F t‖} ∩ E ⊆ {t | z * V < ‖g t‖} := by
      intro t ht
      exact (lt_div_iff₀ hV).mp ((hn t) ▸ (show z < ‖F t‖ from ht.1))
    by_cases hsmall : z * V < 1
    · apply (measureReal_mono (subset_univ _)).trans (hμ.trans ?_)
      apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hsmall.le 2)
        (show 0 ≤ (A + 3) * S by positivity)
    by_cases htop : z * V ≤ Z
    · exact (measureReal_mono hsub).trans ((hw _ ⟨le_of_not_gt hsmall, htop⟩).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A ≤ A + 3)
          hs.le) (sq_nonneg _)))
    have hempty : {t | z < ‖F t‖} ∩ E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact htop ((show z * V < ‖g t‖ from hsub ht).le.trans ht.2)
    rw [hempty, measureReal_empty]
    positivity
  have h := integral_quartic_log_of_weak_square_tail (μ.restrict E)
    (F := F) (hg.measurable.div_const _).aemeasurable
    (A := (A + 3) * S / V ^ 2) (by positivity) (fun z hz => by
      calc
        _ = ENNReal.ofReal ((μ.restrict E).real {t | z < ‖F t‖}) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (htail z hz))
  simpa only [hn] using h

/-- A tangent-line bound pays for all values above the last mesh point. -/
theorem log_quartic_le_tangent {S V x : ℝ} (hS : 1 ≤ S) (hV : 1 ≤ V) (hx : 0 ≤ x) :
    Real.log (1 + (x / V) ^ 4) ≤ 4 * Real.log S + x ^ 4 / S ^ 4 := by
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (1 + (x / V) ^ 4) / S ^ 4 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, add_div] at h
  push_cast at h
  have h1 : 1 / S ^ 4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hS)
  have h2 := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hx hv.le) (div_le_self hx hV) 4) (pow_nonneg hs.le 4)
  linarith only [h, h1, h2]

/-- The fourth-moment term needs only polynomial growth. In particular,
the checked tapered bound S^3.01 fits this estimate. -/
theorem middleLogCost_le_of_mesh {S A B V Z : ℝ} (hS : 1 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g : ℝ → ℂ} (hg : Continuous g)
    (h4 : (∫ t, ‖g t‖ ^ 4 ∂detectorMeasure S) ≤ B * S ^ (301 / 100 : ℝ))
    (hw : ∀ z ∈ Icc 1 Z, (detectorMeasure S).real {t | z < ‖g t‖} ≤ A * S / z ^ 2)
    (hZ : 1 ≤ Z) (hV : 1 ≤ V) (hVS : V ^ 2 ≤ S) (hscale : V ^ 2 * Real.log S ≤ Z ^ 2) :
    middleLogCost S g V ≤ (Real.pi * (A + 3) + 4 * A + B) * (S / V ^ 2) := by
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV
  have hz := zero_lt_one.trans_le hZ
  have hl := Real.log_nonneg hS
  let μ := detectorMeasure S
  let E := {t | ‖g t‖ ≤ Z}
  let f := fun t => Real.log (1 + (‖g t‖ / V) ^ 4)
  let r := fun t => ‖g t‖ ^ 4 / S ^ 4
  have hE : MeasurableSet E := measurableSet_le hg.norm.measurable measurable_const
  have hf : Integrable f μ := by
    have hc : Continuous f := (continuous_const.add ((hg.norm.div_const V).pow 4)).log
      (fun t => by dsimp; positivity)
    exact hc.integrableOn_Icc
  have hr : Integrable r μ := (hg.norm.pow 4).integrableOn_Icc.div_const _
  have hmain := retained_middle_log hS hA hg hv hw
  have hm : μ.real Eᶜ ≤ A * S / Z ^ 2 := by
    have he : Eᶜ = {t | Z < ‖g t‖} := by ext; simp [E]
    rw [he]
    exact hw Z ⟨hZ, le_rfl⟩
  have hvol : μ.real Eᶜ * (4 * Real.log S) ≤ 4 * A * (S / V ^ 2) := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4 * Real.log S)).trans
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hz) (sq_pos_of_pos hv)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * A * S by positivity)]
  have hrem : (∫ t in Eᶜ, r t ∂μ) ≤ B * (S / V ^ 2) := by
    apply (setIntegral_le_integral hr (.of_forall fun t => by dsimp [r]; positivity)).trans
    dsimp [r]
    rw [integral_div]
    apply (div_le_div_of_nonneg_right h4 (pow_nonneg hs.le 4)).trans
    apply le_trans _ (le_mul_of_one_le_right hB ((one_le_div (sq_pos_of_pos hv)).mpr hVS))
    apply (div_le_iff₀ (by positivity : 0 < S ^ 4)).mpr
    apply mul_le_mul_of_nonneg_left _ hB
    rw [← Real.rpow_natCast S 4]
    exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
  have htail : (∫ t in Eᶜ, f t ∂μ) ≤ 4 * A * (S / V ^ 2) + B * (S / V ^ 2) := by
    apply (integral_mono hf.integrableOn
      ((integrable_const (4 * Real.log S)).integrableOn.add hr.integrableOn)
      (fun t => log_quartic_le_tangent hS hV (norm_nonneg (g t)))).trans
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hr.integrableOn, setIntegral_const, smul_eq_mul]
    exact add_le_add hvol hrem
  change (∫ t, f t ∂μ) ≤ _
  rw [← integral_add_compl hE hf]
  exact (add_le_add hmain htail).trans_eq (by ring)

/-- Only joint exceedances for which neither marginal pays the threshold
are charged. The exact exceptional set is generally smaller than the
rectangle 1 < X < sqrt z < Y < z. -/
def jointMiddleSet (X Y : ℝ → ℝ) (z : ℝ) : Set ℝ :=
  {t | z < X t * Y t ∧ X t ^ 4 + Y t ^ 2 < z ^ 2}

theorem jointMiddleSet_subset {X Y : ℝ → ℝ} {z t : ℝ} (hz : 0 < z)
    (hy : 0 ≤ Y t) (ht : t ∈ jointMiddleSet X Y z) :
    1 < X t ∧ X t < Real.sqrt z ∧ Real.sqrt z < Y t ∧ Y t < z := by
  obtain ⟨hp, he⟩ := ht
  have hyz : Y t < z := by nlinarith only [he, sq_nonneg (X t ^ 2), hz, hy]
  have hxz : X t ^ 2 < z := by nlinarith only [he, sq_nonneg (Y t), hz, sq_nonneg (X t)]
  have hs := Real.sq_sqrt hz.le
  have hxs : X t < Real.sqrt z := by nlinarith only [hs, hxz, Real.sqrt_nonneg z]
  refine ⟨?_, hxs, ?_, hyz⟩
  · by_contra! h
    nlinarith only [hp, hyz, mul_le_mul_of_nonneg_right h hy]
  · by_contra! h
    nlinarith only [hp, hs, mul_le_mul hxs.le h hy (Real.sqrt_nonneg _)]

/-- A single marginal integral and the restricted joint event suffice.
No sum over possible sizes of one of the factors occurs. -/
theorem middle_level_of_joint {S z A B : ℝ} (hz : 0 < z)
    {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hmarg : (∫ t, X t ^ 4 + Y t ^ 2 ∂detectorMeasure S) ≤ B * S)
    (hjoint : (detectorMeasure S).real (jointMiddleSet X Y z) ≤ A * S / z ^ 2) :
    (detectorMeasure S).real {t | z < X t * Y t} ≤ (A + B) * S / z ^ 2 := by
  let μ := detectorMeasure S
  let r := fun t => X t ^ 4 + Y t ^ 2
  let E := {t | z ^ 2 ≤ r t}
  have hr : Continuous r := (hX.pow 4).add (hY.pow 2)
  have hi : Integrable r μ := hr.integrableOn_Icc
  have hsub : {t | z < X t * Y t} ⊆ jointMiddleSet X Y z ∪ E := by
    intro t ht
    by_cases h : z ^ 2 ≤ r t
    · exact Or.inr h
    · exact Or.inl ⟨ht, lt_of_not_ge h⟩
  have hmass : μ.real E ≤ B * S / z ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
    rw [← smul_eq_mul, ← setIntegral_const]
    have hle : (∫ t in E, r t ∂μ) ≤ B * S :=
      (setIntegral_le_integral hi (.of_forall fun t => by dsimp [r]; positivity)).trans hmarg
    refine le_trans ?_ hle
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hr.measurable)] with t ht
    exact ht
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hjoint hmass).trans_eq (by ring)))

/-- Exact split of the strong moment into the part covered by the two
marginals and the nonnegative excess. -/
theorem middle_mixed_excess_identity (S : ℝ) {X Y : ℝ → ℝ}
    (hX : Continuous X) (hY : Continuous Y) :
    (∫ t, (X t * Y t) ^ 2 ∂detectorMeasure S) =
      (∫ t, min ((X t * Y t) ^ 2) (X t ^ 4 + Y t ^ 2) ∂detectorMeasure S) +
      ∫ t, max ((X t * Y t) ^ 2 - (X t ^ 4 + Y t ^ 2)) 0 ∂detectorMeasure S := by
  have hp := (hX.mul hY).pow 2
  have hm := (hX.pow 4).add (hY.pow 2)
  have hi : Integrable (fun t => min ((X t * Y t) ^ 2) (X t ^ 4 + Y t ^ 2))
      (detectorMeasure S) := (hp.min hm).integrableOn_Icc
  have hj : Integrable (fun t => max ((X t * Y t) ^ 2 - (X t ^ 4 + Y t ^ 2)) 0)
      (detectorMeasure S) := ((hp.sub hm).max continuous_const).integrableOn_Icc
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : (X t * Y t) ^ 2 ≤ X t ^ 4 + Y t ^ 2
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    ring

end RiemannResearch.Analysis.InghamInverse

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open InghamInverse

/-- The physical logarithm enters the regular-edge bound without a first
moment above V. See the accompanying note for the analytic argument. -/
def MiddleLogContourComparison (b : ℝ) (g : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
    2 < (σ - 1 / 2) * Real.log S →
    ∃ v ∈ Icc (1 / 2 : ℝ) σ, (σ - v) * Real.log S ∈ Icc (1 / 2 : ℝ) 1 ∧
      let V := S ^ (v - 1 / 2)
      rightLogExcessWindow S (2 * S) v ≤
        C * (S / V ^ 2 + middleLogCost S (g S) V + Real.log S)

/-- Once the logarithm is paid for, the old compact count lemma can be
applied with zero residual and an enlarged constant. -/
theorem compact_windows_of_middleLogCost {g : ℝ → ℝ → ℂ} {b A : ℝ}
    (hb : b < 1) (hA : 0 ≤ A) (hrect : MiddleLogContourComparison b g)
    (hcost : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ V ∈ Icc 1 (S ^ (b - 1 / 2)),
      middleLogCost S (g S) V ≤ A * (S / V ^ 2)) :
    SlopeTwoDyadicWindows b := by
  obtain ⟨C, hC, hc⟩ := hrect
  have hlarge : ∀ᶠ S : ℝ in detectorDyadicHeights, 1 ≤ S :=
    (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left
  have hzero (S V : ℝ) : middleQuarticCost S (fun _ => 0) V = 0 := by
    simp [middleQuarticCost]
  apply compact_dyadic_oneLog_of_middleQuarticCost (g := fun _ _ => 0) hb _
    (A := 0) le_rfl (Eventually.of_forall fun S V _ => by simp [hzero])
  refine ⟨C * (1 + A), by positivity, ?_⟩
  filter_upwards [hlarge, hc, hcost] with S hS he hd
  intro σ hσ hsep
  obtain ⟨v, hv, hgap, hbound⟩ := he σ hσ hsep
  refine ⟨v, hv, hgap, ?_⟩
  let V := S ^ (v - 1 / 2)
  have hV : V ∈ Icc 1 (S ^ (b - 1 / 2)) :=
    ⟨Real.one_le_rpow hS (sub_nonneg.mpr hv.1),
      Real.rpow_le_rpow_of_exponent_le hS (sub_le_sub_right (hv.2.trans hσ.2) _)⟩
  change rightLogExcessWindow S (2 * S) v ≤
    C * (1 + A) * (S / V ^ 2 + middleQuarticCost S (fun _ => 0) V + Real.log S)
  rw [hzero, mul_assoc C]
  apply hbound.trans
  apply mul_le_mul_of_nonneg_left _ hC
  change S / V ^ 2 + middleLogCost S (g S) V + Real.log S ≤ _
  nlinarith only [hd V hV, mul_nonneg hA (Real.log_nonneg hS)]

/-- Largest amplitude in the one-mesh test for the compact strip ending at b. -/
def middleLogCutoff (S b : ℝ) : ℝ :=
  S ^ (b - 1 / 2) * Real.sqrt (1 + Real.log S)

/-- The actual tapered polynomial. Only the mesh through
S^(b-1/2) sqrt(1+log S), the logarithmic contour comparison, and a far-strip
count are required beyond the taper shape. The growth bound is internal. -/
theorem uniformSelbergDensity_two_of_tapered_log_mesh
    (D : ℝ → ℕ) (w : ℝ → ℕ → ℂ) (hD : ∀ S, 1 ≤ D S) (h1 : ∀ S, w S 1 = 1)
    {b plateauExponent A : ℝ} (hb0 : 1 / 2 ≤ b) (hb : b < 1)
    (hPlateau : 0 < plateauExponent) (hA : 0 ≤ A)
    (htaper : ∀ᶠ S : ℝ in detectorDyadicHeights, (D S : ℝ) ≤ S ^ (1 / 1000 : ℝ) ∧
      ⌊S ^ plateauExponent⌋₊ ≤ D S ∧ (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w S n = 1) ∧ ∀ n, ‖w S n‖ ≤ 1)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ middleLogCutoff S b →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖taperedCriticalMiddle D w hD h1 S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hrect : MiddleLogContourComparison b (taperedCriticalMiddle D w hD h1))
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 := by
  obtain ⟨B, hB, hfour⟩ := tapered_middle_fourth_for_large_values hPlateau
  apply uniformSelbergDensity_two_of_compact_dyadic_far hb _ hfar
  apply compact_windows_of_middleLogCost hb
    (A := Real.pi * (4 * A + 3) + 4 * (4 * A) + B) (by positivity) hrect
  have hlarge : ∀ᶠ S : ℝ in detectorDyadicHeights, 1 ≤ S :=
    (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left
  filter_upwards [hlarge, htaper, hmesh] with S hS hshape hlevels
  intro V hV
  have hs := zero_lt_one.trans_le hS
  have hl := Real.log_nonneg hS
  have hK := Real.one_le_rpow hS (sub_nonneg.mpr hb0)
  have hz : 1 ≤ middleLogCutoff S b := by
    apply one_le_mul_of_one_le_of_one_le hK
    exact Real.one_le_sqrt.mpr (by linarith)
  have hsq := pow_le_pow_left₀ (zero_le_one.trans hV.1) hV.2 2
  have hv : V ^ 2 ≤ S := by
    apply hsq.trans
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    apply le_trans _ (Real.rpow_one S).le
    apply Real.rpow_le_rpow_of_exponent_le hS
    push_cast
    linarith
  have hscale : V ^ 2 * Real.log S ≤ middleLogCutoff S b ^ 2 := by
    rw [middleLogCutoff, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.log S)]
    exact mul_le_mul hsq (by linarith) hl (sq_nonneg _)
  have hall := finite_weak_square_of_dyadic_levels (detectorMeasure S)
    (fun t => ‖taperedCriticalMiddle D w hD h1 S t‖) (mul_nonneg hA hs.le) hlevels
  apply middleLogCost_le_of_mesh hS (A := 4 * A) (by positivity) hB
    (continuous_criticalInverseMiddle _ _ _ S)
    (hfour D w hD h1 S hS hshape.1 hshape.2.1 hshape.2.2.1 hshape.2.2.2) _ hz hV.1 hv hscale
  intro z hz'
  simpa only [mul_assoc] using hall z hz'

/-- Restricted joint version with the marginal moment and the pointwise
factorization supplied explicitly. -/
theorem uniformSelbergDensity_two_of_tapered_joint_mesh
    (D : ℝ → ℕ) (w : ℝ → ℕ → ℂ) (hD : ∀ S, 1 ≤ D S) (h1 : ∀ S, w S 1 = 1)
    {b plateauExponent A B : ℝ} (hb0 : 1 / 2 ≤ b) (hb : b < 1)
    (hPlateau : 0 < plateauExponent) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (X Y : ℝ → ℝ → ℝ)
    (hmarg : ∀ᶠ S : ℝ in detectorDyadicHeights, Continuous (X S) ∧ Continuous (Y S) ∧
      (∀ t, ‖taperedCriticalMiddle D w hD h1 S t‖ = X S t * Y S t) ∧
      (∫ t, X S t ^ 4 + Y S t ^ 2 ∂detectorMeasure S) ≤ B * S)
    (htaper : ∀ᶠ S : ℝ in detectorDyadicHeights, (D S : ℝ) ≤ S ^ (1 / 1000 : ℝ) ∧
      ⌊S ^ plateauExponent⌋₊ ≤ D S ∧ (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w S n = 1) ∧ ∀ n, ‖w S n‖ ≤ 1)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ middleLogCutoff S b →
      (detectorMeasure S).real (jointMiddleSet (X S) (Y S) ((2 : ℝ) ^ n)) ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hrect : MiddleLogContourComparison b (taperedCriticalMiddle D w hD h1))
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 := by
  apply uniformSelbergDensity_two_of_tapered_log_mesh D w hD h1 hb0 hb hPlateau
    (add_nonneg hA hB) htaper _ hrect hfar
  filter_upwards [hmarg, hmesh] with S hm htest
  intro n hn
  obtain ⟨hX, hY, hfac, hmom⟩ := hm
  simp only [hfac]
  exact middle_level_of_joint (by positivity) hX hY hmom (htest n hn)

end RiemannResearch.Analysis.ActualZeroOrdinate
