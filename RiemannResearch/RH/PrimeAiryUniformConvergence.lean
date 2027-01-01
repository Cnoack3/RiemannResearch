import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAiryQuiet
import RiemannResearch.RH.PrimeAiryPinning
import RiemannResearch.RH.PrimeAiryMargin
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Prime Airy confinement and uniform convergence

Source: C. Noack, Prime phases and the Airy sheet, §§7,10,12, Corollary 7,
and the follow-up confinement note. The probability argument applies to any
continuous process at an atom-free origin threshold. The target is its actual
marginal CDF. No construction of the Airy process is used here.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.RH.Pareto.PrimePowerSchur

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- Local finite condition, including the origin. -/
def WindowMargin (s n : ℕ) : Prop :=
  ∀ j ≤ n, height s j ≤ -(1 / 5 : ℝ) * (j : ℝ) ^ (2 / 3 : ℝ)

theorem window_cube {s n : ℕ} (hs : 3 ≤ s) (hn : n ≤ s ^ 3) : WindowMargin s n :=
  fun _ hj => height_through_cube hs (hj.trans hn)

/-- A single reference grid controls all centers with the finite margin.
The coefficient 5 absorbs the loss in the margin, leaving 4 x² to spare. -/
theorem grid_comparison {s n : ℕ} (hm : WindowMargin s n) (A : ℝ → ℝ) :
    5 * grid s n A ≤ grid 3 n (fun x => 5 * A x) := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (score s n A)
  change grid s n A = score s n A j at he
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : 0 ≤ signal 3 j := by
    unfold signal
    split
    · exact le_rfl
    · exact Real.log_nonneg (le_add_of_nonneg_right (le_max_right _ _))
  have ht : 5 * height s j ≤ height 3 j := by
    change 5 * height s j ≤ signal 3 j - (j : ℝ) ^ (2/3 : ℝ)
    linarith only [hm j hj',hp]
  rw [he]
  refine le_trans ?_ (le_grid 3 n (fun x => 5 * A x) hj')
  simp only [score]
  have hd := div_le_div_of_nonneg_right ht (Real.sqrt_nonneg n)
  rw [mul_div_assoc] at hd
  linarith only [hd, sq_nonneg ((j : ℝ) / n)]

theorem uniform_grid_window {A : ℝ → ℝ} (ha : Continuous A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, WindowMargin s n → |grid s n A - A 0| < ε := by
  have h3 := signal_upper (s := 3) (by decide) (d := 1) (by decide)
    (blocks_through_481 (by decide) (by decide) (by decide))
  have ht := grid_pinned h3 (continuous_const.mul ha : Continuous (fun x => 5 * A x))
  filter_upwards [ht.eventually (gt_mem_nhds (show 5 * A 0 < 5 * (A 0 + ε) by linarith))]
    with n hn s hs
  change grid 3 n (fun x => 5 * A x) < 5 * (A 0 + ε) at hn
  rw [abs_of_nonneg (sub_nonneg.mpr (origin_le s n A))]
  linarith only [grid_comparison hs A,hn]

/-- Confinement (3) at a single center. -/
def Confined (s : ℕ) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, height s j ≤ C - (j : ℝ) ^ (2 / 3 : ℝ)

theorem confined_iff_blocks {s : ℕ} (hs : 3 ≤ s) :
    Confined s ↔ Blocks s (testRadius s) 1 := by
  unfold Confined height
  have heq (C : ℝ) (j : ℕ) :
      signal s j - (j : ℝ) ^ (2 / 3 : ℝ) ≤ C - (j : ℝ) ^ (2 / 3 : ℝ) ↔
      signal s j ≤ C := by constructor <;> intro hj <;> linarith
  simp only [heq]
  refine ⟨?_, signal_upper hs (by decide)⟩
  intro h
  by_contra hb
  have hA : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  obtain ⟨n,hn,hn'⟩ := (((grid_escapes hs hb hA).eventually_gt_atTop 1).and
    ((grid_pinned h hA).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  exact (not_lt.mpr hn.le) hn'

theorem confined_initial {s : ℕ} (hs : 3 ≤ s) (hu : s ≤ 503) : Confined s :=
  (confined_iff_blocks hs).mpr (blocks_through_503 hs hu (by decide))

/-- A bound on a cofinal sequence of individual centers suffices. -/
theorem capacity_of_cofinal_confinement
    (h : ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ Confined s) :
    (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  apply saturation_iff_blocks.mpr
  intro M
  obtain ⟨s,hM,hs,hc⟩ := h M
  exact ⟨s,hM,hs,1,by decide,(confined_iff_blocks hs).mp hc⟩

section Law
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (A : Ω → ℝ → ℝ)

theorem cdf_window_bounds {s n : ℕ} (h : WindowMargin s n) :
    cdf μ (fun ω x => 5 * A ω x) 3 n 0 ≤ cdf μ A s n 0 ∧
    cdf μ A s n 0 ≤ μ.real {ω | A ω 0 ≤ 0} := by
  constructor
  · refine measureReal_mono ?_
    intro ω hw
    change grid 3 n (fun x => 5 * A ω x) ≤ 0 at hw
    change grid s n (A ω) ≤ 0
    linarith only [grid_comparison h (A ω),hw]
  · exact measureReal_mono fun ω hw => (origin_le s n (A ω)).trans hw

theorem uniform_cdf_window (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, WindowMargin s n →
      |cdf μ A s n 0 - μ.real {ω | A ω 0 ≤ 0}| < ε := by
  let B := fun (ω : Ω) (x : ℝ) => 5 * A ω x
  have hm' : ∀ x, Measurable (fun ω => B ω x) :=
    fun x => measurable_const.mul (hm x)
  have ha' : ∀ᵐ ω ∂μ, Continuous (B ω) := by
    filter_upwards [ha] with ω hω
    exact continuous_const.mul hω
  have hc' : ∀ᵐ ω ∂μ, B ω 0 ≠ 0 := by
    filter_upwards [hc] with ω hω
    exact mul_ne_zero (by norm_num) hω
  have heq : {ω | B ω 0 ≤ 0} = {ω | A ω 0 ≤ 0} := by
    ext ω
    change 5 * A ω 0 ≤ 0 ↔ A ω 0 ≤ 0
    constructor <;> intro h <;> linarith
  have ht := cdf_pinned μ B hm' ha' hc' (s := 3) (by decide) (d := 1) (by decide)
    (blocks_through_481 (by decide) (by decide) (by decide))
  rw [heq] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn s hs
  rw [Real.dist_eq] at hn
  obtain ⟨hl,hu⟩ := cdf_window_bounds μ A hs
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have hh : cdf μ B 3 n 0 ≤ cdf μ A s n 0 := hl
  linarith only [hh,(abs_lt.mp hn).1]

/-- No zero-location premise. The center may change after n is specified. -/
theorem uniform_cdf_cube (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s → n ≤ s ^ 3 →
      |cdf μ A s n 0 - μ.real {ω | A ω 0 ≤ 0}| < ε := by
  filter_upwards [uniform_cdf_window μ A hm ha hc he] with n hn s hs hns
  exact hn s (window_cube hs hns)


/-- One n threshold covers both the certified initial centers and every
moving center with n ≤ s³. -/
theorem uniform_cdf_certified (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s → (s ≤ 503 ∨ n ≤ s ^ 3) →
      |cdf μ A s n 0 - μ.real {ω | A ω 0 ≤ 0}| < ε := by
  have hfin : ∀ᶠ n in atTop, ∀ s ∈ Finset.Icc 3 503,
      |cdf μ A s n 0 - μ.real {ω | A ω 0 ≤ 0}| < ε := by
    apply (Finset.eventually_all _).mpr
    intro s hs
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hs
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (cdf_through_503 μ A hm ha hc hl hu) ε he
  filter_upwards [hfin, uniform_cdf_cube μ A hm ha hc he] with n hf hg s hs h
  exact h.elim (fun hu => hf s (Finset.mem_Icc.mpr ⟨hs,hu⟩)) (hg s hs)

/-- A single index of convergence for all integer centers. -/
def UniformCDF : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
    |cdf μ A s n 0 - μ.real {ω | A ω 0 ≤ 0}| < ε

/-- The full uniform estimate requires control also when n > s³. -/
theorem uniform_of_confinement (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (h : ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ Confined s) : UniformCDF μ A := by
  have hp := polynomial_budget_RH
    (normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH.mp (capacity_of_cofinal_confinement h))
  intro ε he
  filter_upwards [uniform_cdf_window μ A hm ha hc he] with n hn s hs
  exact hn s (fun j _ => height_margin hp s hs j)

omit [IsProbabilityMeasure μ] in
theorem UniformCDF.fixed (h : UniformCDF μ A) {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun n => cdf μ A s n 0) atTop (𝓝 (μ.real {ω | A ω 0 ≤ 0})) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with n hn
  rw [Real.dist_eq]
  exact hn s hs

omit [IsProbabilityMeasure μ] in
/-- Stronger than (14) at each center. The cubic left tail is unnecessary. -/
theorem eventually_scaled_of_fixed {s : ℕ} (hs : 3 ≤ s)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0})
    (h : Tendsto (fun n => cdf μ A s n 0) atTop (𝓝 (μ.real {ω | A ω 0 ≤ 0})))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-((ε / (s : ℝ) ^ 3) * (Real.sqrt n) ^ 3)) <
      cdf μ A s n 0 := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hn
  have hlim : Tendsto (fun n : ℕ =>
      Real.exp (-((ε / (s : ℝ) ^ 3) * (Real.sqrt n) ^ 3))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hpow.const_mul_atTop (show 0 < ε / (s : ℝ) ^ 3 by positivity)))
  obtain ⟨δ,hδ,hd⟩ := exists_between hp
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), h.eventually (lt_mem_nhds hd)]
    with n hl hu
  exact lt_trans (show Real.exp (-((ε / (s : ℝ) ^ 3) * (Real.sqrt n) ^ 3)) < δ from hl) hu

/-- All three conclusions from the uniform probability assertion. -/
theorem corollary_seven_of_uniform (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) (h : UniformCDF μ A) :
    (∀ s : ℕ, 3 ≤ s → Tendsto (fun n => cdf μ A s n 0) atTop
      (𝓝 (μ.real {ω | A ω 0 ≤ 0}))) ∧ ScaledCost μ A ∧
    (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  refine ⟨fun _ hs => UniformCDF.fixed μ A h hs, ?_, ?_⟩
  · intro ε he M
    have hs : 3 ≤ M + 3 := by omega
    exact ⟨M+3, by omega, hs, (eventually_scaled_of_fixed μ A hs hp
      (UniformCDF.fixed μ A h hs) he).frequently⟩
  · apply (cdf_iff_saturation μ A hm ha hc hp).mp
    intro M
    obtain ⟨δ,hδ,hd⟩ := exists_between hp
    have hs : 3 ≤ M + 3 := by omega
    refine ⟨M+3,by omega,hs,δ,hδ,?_⟩
    exact ((UniformCDF.fixed μ A h hs).eventually
      (lt_mem_nhds hd)).frequently.mono fun _ ht => le_of_lt ht

theorem uniform_iff_capacity (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) :
    UniformCDF μ A ↔ (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  refine ⟨fun h => (corollary_seven_of_uniform μ A hm ha hc hp h).2.2, fun h => ?_⟩
  apply uniform_of_confinement μ A hm ha hc
  intro M
  obtain ⟨s,hM,hs,d,hd,hb⟩ := saturation_iff_blocks.mp h M
  obtain ⟨B,hB⟩ := signal_upper hs hd hb
  exact ⟨s,hM,hs,B,fun j => sub_le_sub (hB j) le_rfl⟩

/-- The all-center statement is equivalent to the two other clauses taken
separately. A cubic bound is used only for the converse from the scaled test. -/
theorem corollary_seven_equivalences (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) (ht : CubicLeft μ A) :
    (UniformCDF μ A ↔ ∀ s : ℕ, 3 ≤ s → Tendsto (fun n => cdf μ A s n 0)
      atTop (𝓝 (μ.real {ω | A ω 0 ≤ 0}))) ∧
    (UniformCDF μ A ↔ ScaledCost μ A) ∧
    (UniformCDF μ A ↔ (⨆ K, normalizedLegalTailMeanCapacity K) = 1) := by
  have hu := uniform_iff_capacity μ A hm ha hc hp
  refine ⟨⟨fun h _ hs => UniformCDF.fixed μ A h hs, ?_⟩,
    hu.trans (normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH.trans
      (scaledCost_iff_RH μ A hm ha hc hp ht).symm), hu⟩
  intro h
  apply hu.mpr
  apply (cdf_iff_saturation μ A hm ha hc hp).mp
  intro M
  obtain ⟨δ,hδ,hd⟩ := exists_between hp
  refine ⟨M+3,by omega,by omega,δ,hδ,?_⟩
  exact ((h (M+3) (by omega)).eventually (lt_mem_nhds hd)).frequently.mono
    fun _ hh => le_of_lt hh

end Law
#print axioms corollary_seven_equivalences
#print axioms uniform_cdf_certified

#print axioms uniform_cdf_cube
#print axioms uniform_iff_capacity
#print axioms corollary_seven_of_uniform

end RiemannResearch.RH.Burnol.PrimeAiryGrid
