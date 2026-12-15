import RiemannResearch.Analysis.FZSampleCriterion
import RiemannResearch.Analysis.FZSquareTube
import RiemannResearch.Analysis.FZFlatSampleMean
import RiemannResearch.Analysis.FZPhaseSelberg
import Mathlib.Tactic

/-!
# Prescribed phase bounds from sampled critical-line values

The critical-line moment is a hypothesis. Every remaining estimate in
this implication applies to the actual zeta product, with any fixed α > 0.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- A sparse initial segment or any equally small exceptional set may be omitted. -/
def FlatSampling (α p : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
    ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
      ∃ (J : Finset ℤ) (X Y : ℤ → ℕ), J ⊆ nodes α T z ∧
        (((nodes α T z) \ J).card : ℝ) ≤ B * T * Real.exp (-ε * Real.log T) ∧
        FlatRange J (node α z) X Y T p H ∧ FlatAxis J (node α z) X Y H (B * T)

theorem mass_of_flatSampling {α c p : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hp : 2 * p ≤ 1) (hcp : c < 2 * p) (hs : FlatSampling α p) :
    ∃ A : ℝ, LocalMass α c A := by
  obtain ⟨a, hca, ha'⟩ := exists_between hcp
  obtain ⟨d, hcd, hd⟩ := exists_between hca
  have ha0 : 0 < a := by linarith
  have hd0 : 0 < d := by linarith
  let κ := 1 / d
  have hk : 1 ≤ κ := (le_div_iff₀ hd0).mpr (by linarith)
  have hck : c * κ < 1 := by unfold κ; rw [← mul_div_assoc, div_lt_iff₀ hd0]; linarith
  obtain ⟨R, v, H, hh⟩ := choose_faces ha0 (by linarith) ha'
  obtain ⟨B, ε, hB, hε, h⟩ := hs H hh.hH
  obtain ⟨D, hD, hthin⟩ := thin_tube hc (by linarith) hε
  obtain ⟨F, hF, hf⟩ := square_tube ha hc (by norm_num : (0 : ℝ) ≤ 24) hk hck
  let W := 1 / (2 * α)
  have hw0 : 0 ≤ W := by unfold W; positivity
  let K := B + 196 * (α + 3)
  have hk0 : 0 ≤ K := by unfold K; positivity
  let P := |levelFactor 24 (a / 4) d W|
  have hp0 : 0 ≤ P := abs_nonneg _
  apply (localMass_iff_ingham_core hc (by linarith)).mpr
  refine ⟨B * D + F * ((2 + Real.exp W) * (α + 3) + P * K), by positivity, ?_⟩
  filter_upwards [h, hthin, eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (H + 1),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 / α)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (256 * (W + 1))),
    (coreRadius_tendsto c).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 256)]
    with T hT hthinT ht hH hl hl' hδ
  have ht' : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht'
  have hL := Real.log_pos ht'
  have hq := (div_lt_iff₀ ha).mp hl
  have hw : halfWidth α T < 1 / 2 := by
    rw [halfWidth, div_lt_iff₀ (by positivity)]
    linarith
  intro z
  let u := Int.fract z
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have he : coreArc α T c (coreRadius c T) z = coreArc α T c (coreRadius c T) u := by
    simp only [u, coreArc, cell, offset_fract]
  change coreArc α T c (coreRadius c T) z ≤ _
  rw [he]
  obtain ⟨J, X, Y, hJ, hbad, hR, haxis⟩ := hT u hu
  have hj : (J.card : ℝ) ≤ (α + 3) * T :=
    (Nat.cast_le.mpr (Finset.card_le_card hJ)).trans (nodes_card ht' ha u)
  have hm : 196 * (J.card : ℝ) ≤ K * T := by
    unfold K
    linarith only [hj, mul_nonneg hB ht0.le]
  have hs' := flat_commonShift hR ht' hH hh hm (fun y hy =>
    (haxis y hy).trans (mul_le_mul_of_nonneg_right
      (show B ≤ K from le_add_of_nonneg_right (by positivity)) ht0.le))
  obtain ⟨A, hA, hsum⟩ := squared_levels (by norm_num) (by positivity) (by linarith)
    (by positivity) hw0 hd0.le (by linarith) hl' hs'
  refine (arc_le_lattice ha (by linarith) hw c _ hu).trans ?_
  rw [← Finset.sum_sdiff hJ, add_mul]
  apply add_le_add
  · refine le_trans (b := ∑ _j ∈ nodes α T u \ J, D * Real.exp (ε * Real.log T)) ?_ ?_
    · exact Finset.sum_le_sum fun j hj' => hthinT _ _
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj').1).2 hw
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hbad
      (by positivity : 0 ≤ D * Real.exp (ε * Real.log T))).trans_eq ?_
    rw [neg_mul, Real.exp_neg]
    field_simp
  · refine le_trans (b := ∑ j ∈ J, F * (A j + Real.exp W)) ?_ ?_
    · refine Finset.sum_le_sum fun j hj' => ?_
      have ha' := hA j hj'
      have hi : 1 / κ = d := by unfold κ; simp
      rw [← hi] at ha'
      exact hf ht (Finset.mem_filter.mp (hJ hj')).2 hw (by linarith)
        (flatSample_represents hL _ _ _) ha'
    rw [← Finset.mul_sum, mul_assoc F, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hF
    have hlc : levelFactor 24 (a / 4) d W ≤ P := le_abs_self _
    linarith only [hsum, hj, mul_le_mul_of_nonneg_right hlc (mul_nonneg hk0 ht0.le),
      mul_le_mul_of_nonneg_right hj (Real.exp_nonneg W)]

theorem phaseSelberg_of_flatSampling {α b p W : ℝ} (ha : 0 < α) (hw : 0 ≤ W)
    (hb : 0 ≤ b) (hp : 2 * p ≤ 1) (hbp : b < 2 * p) (hs : FlatSampling α p) :
    PhaseSelberg α W b := by
  obtain ⟨A, hm⟩ := mass_of_flatSampling ha hb hp hbp hs
  exact phaseSelberg_of_localMass hw hb hm

theorem annular_of_flatSampling {α c p : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hp : 2 * p ≤ 1) (hcp : c < 2 * p) (hs : FlatSampling α p) :
    AnnularComparison α c := by
  obtain ⟨A, hm⟩ := mass_of_flatSampling ha hc hp hcp hs
  exact annularComparison_of_localMass ha hc hm

theorem log_of_flatSampling {α p : ℝ} (ha : 0 < α) (hp : 0 < p) (hp' : 2 * p ≤ 1)
    (hs : FlatSampling α p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨A, hm⟩ := mass_of_flatSampling ha hp.le hp' (by linarith) hs
  exact log_of_localMass ha hp hm

#print axioms mass_of_flatSampling
#print axioms phaseSelberg_of_flatSampling
#print axioms annular_of_flatSampling
#print axioms log_of_flatSampling

end RiemannResearch.Analysis.FZInterval
