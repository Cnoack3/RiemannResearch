import RiemannResearch.RH.PrimeAiryMarks
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.RunResidualWindow
import RiemannResearch.RH.BurnolJensenHeight

/-!
# Prime barriers, finite certificates and eventual localization

Source: C. Noack, A Conditional Proof of the Riemann Hypothesis via the
Airy Sheet, Theorem 2 and Corollary 7. The finite center range uses the
repository's shifted-zero certificate. The geometric common-patch property
is a hypothesis. The required uniform suppression outside it is proved here.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

open RiemannResearch.Analysis RiemannResearch.Analysis.ActualZeroOrdinate

theorem certified_blocks {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ ρ : RightZero, H < |(ρ : ℂ).im|)
    {s d : ℕ} (hs : 3 ≤ s) (hu : (s : ℝ) ≤ 1 + H^2) (hd : 0 < d) :
    Blocks s (testRadius s) d := by
  rw [blocks_iff_jensen hs hd]
  have ht : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hp : 0 < (s : ℝ) := by linarith
  have hr : 0 < 1 - 1 / (s : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hp]
    linarith [show (3 : ℝ) ≤ s by exact_mod_cast hs]
  have hr' : cayleyRadius s < 1 := by
    unfold cayleyRadius
    exact (Real.sqrt_lt hr.le zero_le_one).mpr (by linarith [one_div_pos.mpr hp])
  refine jensenMean_zero_of_height (r := cayleyRadius s) hH (Real.sqrt_nonneg _) hr' ?_ hz
  rw [cayleyRadius, Real.sq_sqrt hr.le]
  have hc : 1 ≤ 1 / (s : ℝ) * (1+H^2) := by
    rw [one_div, inv_mul_eq_div]
    exact (one_le_div hp).mpr hu
  linarith only [hc]

theorem blocks_through_503 {s d : ℕ} (hs : 3 ≤ s) (hu : s ≤ 503) (hd : 0 < d) :
    Blocks s (testRadius s) d := by
  refine certified_blocks (H := 22423/1000) (by norm_num) ?_ hs ?_ hd
  · intro ρ
    by_contra! hh
    have hc := (PrimeRuns.simple_critical_through_22423_div_1000
      ⟨(ρ : ℂ), ρ.property.1⟩ hh).2
    exact (ne_of_gt ρ.property.2) hc
  · linarith [show (s : ℝ) ≤ 503 by exact_mod_cast hu]

theorem cdf_through_503 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) {a : ℝ} (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ a)
    {s : ℕ} (hs : 3 ≤ s) (hu : s ≤ 503) :
    Tendsto (fun n => cdf μ A s n a) atTop (𝓝 (μ.real {ω | A ω 0 ≤ a})) :=
  cdf_pinned μ A hm ha hc hs (by decide : 0 < 1)
    (blocks_through_503 hs hu (by decide))

theorem tail_localization {s : ℕ} (h : ∃ C : ℝ, ∀ j, signal s j ≤ C)
    {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, δ ≤ (j : ℝ)/n → height s j < -B * Real.sqrt n := by
  let A : ℝ → ℝ := fun x => x^2 + (B+1)*min 1 (x/δ)
  have hp := grid_pinned h (A := A) (by unfold A; fun_prop)
  have h0 : A 0 < 1 := by simp [A]
  filter_upwards [hp.eventually (gt_mem_nhds h0), eventually_gt_atTop 0] with n hn hn' j hj hx
  have hh := (le_grid s n A hj).trans_lt hn
  rw [score] at hh
  dsimp only [A] at hh
  rw [min_eq_left ((one_le_div hd).mpr hx)] at hh
  apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt n)).mp
  linarith only [hh]

theorem height_tail_iff_blocks {s : ℕ} (hs : 3 ≤ s) :
    (∀ᶠ j : ℕ in atTop, height s j ≤ 0) ↔ Blocks s (testRadius s) 1 := by
  constructor
  · intro ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    let M := max 0 (latticeMax N (height s))
    have hM : 0 ≤ M := le_max_left _ _
    have hu (j : ℕ) : height s j ≤ M := by
      by_cases h : N ≤ j
      · exact (hN j h).trans hM
      · exact (le_latticeMax (height s) (show j ≤ N by omega)).trans (le_max_right _ _)
    by_contra hb
    let A : ℝ → ℝ := fun x => x^2
    obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop 1).and
      ((grid_escapes hs hb (A := A) (by unfold A; fun_prop)).eventually_gt_atTop M)).exists
    apply (not_le.mpr hg)
    apply (grid_le_iff _ _ _ _).mpr
    intro j _
    have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hdiv : height s j / Real.sqrt n ≤ M :=
      (div_le_iff₀ (by linarith : 0 < Real.sqrt n)).mpr
        ((hu j).trans (le_mul_of_one_le_right hM hr))
    unfold A
    linarith only [hdiv]
  · intro hb
    filter_upwards [tail_localization (signal_upper hs (by decide) hb)
      (δ := 1) zero_lt_one 0, eventually_gt_atTop 0] with j hj hj'
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    have h := hj j le_rfl (by rw [div_self hj0])
    simpa using h.le

def QuietCenters : Prop :=
  ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∀ᶠ j : ℕ in atTop, height s j ≤ 0

theorem quiet_iff_RH : QuietCenters ↔ RiemannHypothesis := by
  rw [← productSq_eq_one_iff_rh, ← Volterra.NymanRange.capacity_eq_product,
    saturation_iff_blocks]
  constructor
  · intro h M
    obtain ⟨s,hM,hs,ht⟩ := h M
    exact ⟨s,hM,hs,1,by decide,(height_tail_iff_blocks hs).mp ht⟩
  · intro h M
    obtain ⟨s,hM,hs,d,hd,hb⟩ := h M
    refine ⟨s,hM,hs,?_⟩
    filter_upwards [tail_localization (signal_upper hs hd hb)
      (δ := 1) zero_lt_one 0, eventually_gt_atTop 0] with j hj hj'
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    have h := hj j le_rfl (by rw [div_self hj0])
    simpa using h.le

theorem localized_shift {s : ℕ} (h : ∃ C : ℝ, ∀ j, signal s j ≤ C)
    {δ : ℝ} (hd : 0 < δ) (B : ℝ) (S : ℕ → ℕ → ℝ → ℝ) (I : Set ℝ)
    (f : ℕ → ℕ → ℝ) (h0 : ∀ n, f n 0 = 0)
    (bound : ∀ n, ∀ y ∈ I, ∀ j ≤ n, S n j y - S n 0 y ≤ B * Real.sqrt n)
    (anchor : ∀ n, ∀ j ≤ n, f n j ≤ B * Real.sqrt n)
    (patch : ∀ n : ℕ, ∀ y ∈ I, ∀ j : ℕ, j ≤ n → (j : ℝ)/n < δ → S n j y - S n 0 y = f n j) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ I,
      latticeMax n (fun j => S n j y + height s j) - S n 0 y =
        latticeMax n (fun j => f n j + height s j) := by
  have hzero : height s 0 = 0 := by
    simp [height,signal,Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
  filter_upwards [tail_localization h hd B] with n hn y hy
  let F := fun j => S n j y + height s j
  let G := fun j => f n j + height s j
  have ha := le_latticeMax F (Nat.zero_le n)
  have hb := le_latticeMax G (Nat.zero_le n)
  dsimp only [F,G] at ha hb
  rw [hzero] at ha
  rw [hzero,h0] at hb
  apply le_antisymm
  · apply sub_le_iff_le_add.mpr
    apply latticeMax_le.mpr
    intro j hj
    by_cases hx : (j : ℝ)/n < δ
    · have hu := le_latticeMax G hj
      dsimp only [G] at hu
      linarith only [hu,patch n y hy j hj hx]
    · linarith only [hn j hj (le_of_not_gt hx),bound n y hy j hj,hb]
  · apply latticeMax_le.mpr
    intro j hj
    by_cases hx : (j : ℝ)/n < δ
    · have hu := le_latticeMax F hj
      dsimp only [F] at hu
      linarith only [hu,patch n y hy j hj hx]
    · linarith only [hn j hj (le_of_not_gt hx),anchor n j hj,ha]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.certified_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_blocks
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.blocks_through_503' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blocks_through_503
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_through_503' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_through_503
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.tail_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_localization
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.height_tail_iff_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height_tail_iff_blocks
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.quiet_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quiet_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.localized_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localized_shift

end RiemannResearch.RH.Burnol.PrimeAiryGrid
