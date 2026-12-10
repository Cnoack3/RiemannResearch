import RiemannResearch.Probability.JointVoidGrid
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative comparison of count transforms using joint holes

Source: DPP Atlas, “Quantitative finite grid proof”. Both occupancy
replacements have nonnegative error. Comparing their difference saves one
copy of the reference collision budget. All cell counts may have ties.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators

namespace RiemannResearch.Probability.JointVoidGrid

variable {ι Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def voidProbability (μ : Measure Ω) (X : Ω → ι → ℕ) (a : Finset ι) : ℝ :=
  ∫ ω, jointEmpty a (X ω) ∂μ

def gridTransform (μ : Measure Ω) (X : Ω → ι → ℕ) (s : Finset ι) (q : ι → ℝ) : ℝ :=
  ∫ ω, ∏ i ∈ s, q i ^ X ω i ∂μ

def occupiedTransform (μ : Measure Ω) (X : Ω → ι → ℕ) (s : Finset ι) (q : ι → ℝ) : ℝ :=
  ∫ ω, ∏ i ∈ s, occupiedFactor (q i) (X ω i) ∂μ

private theorem boundedProduct_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → ι → ℕ) (hX : ∀ i, Measurable (fun ω => X ω i))
    (s : Finset ι) (f : ι → ℕ → ℝ) (hf : ∀ i n, f i n ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω => ∏ i ∈ s, f i (X ω i)) μ := by
  have hm : Measurable (fun ω => ∏ i ∈ s, f i (X ω i)) :=
    s.measurable_fun_prod fun i _ => (measurable_of_countable (f i)).comp (hX i)
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro ω
  have h := product_mem_unitInterval s (fun i => f i (X ω i)) (fun i => hf i _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

private theorem emptyUnit (n : ℕ) : emptyCell n ∈ Icc (0 : ℝ) 1 := by
  by_cases h : n = 0 <;> simp [emptyCell, h]

private theorem occupiedUnit (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    occupiedFactor q n ∈ Icc (0 : ℝ) 1 := by
  by_cases h : n = 0
  · simp [occupiedFactor, h]
  · simpa [occupiedFactor, h] using hq

private theorem empty_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → ι → ℕ) (hX : ∀ i, Measurable (fun ω => X ω i)) (a : Finset ι) :
    Integrable (fun ω => jointEmpty a (X ω)) μ :=
  boundedProduct_integrable X hX a (fun _ => emptyCell) (fun _ => emptyUnit)

theorem mean_occupancy_expansion [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → ι → ℕ) (hX : ∀ i, Measurable (fun ω => X ω i)) (s : Finset ι) (q : ι → ℝ) :
    occupiedTransform μ X s q = ∑ a ∈ s.powerset, weight s a q * voidProbability μ X a := by
  unfold occupiedTransform
  simp_rw [occupancy_expansion]
  rw [integral_finsetSum _ (fun a _ => (empty_integrable X hX a).const_mul (weight s a q))]
  simp only [integral_const_mul, voidProbability]

private theorem hidden_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : ∀ i, Measurable (fun ω => X ω i))
    (hmean : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ) (i : ι) :
    Integrable (fun ω => hiddenCount (X ω i)) μ := by
  have he : Integrable (fun ω => emptyCell (X ω i)) μ := by
    simpa [jointEmpty] using empty_integrable (μ := μ) X hX ({i} : Finset ι)
  exact ((hmean i).sub (integrable_const 1)).add he

theorem mean_hidden {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℕ} (hX : ∀ i, Measurable (fun ω => X ω i))
    (hmean : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ) (i : ι) :
    (∫ ω, hiddenCount (X ω i) ∂μ) = (∫ ω, (X ω i : ℝ) ∂μ) - 1 + voidProbability μ X {i} := by
  have he : Integrable (fun ω => emptyCell (X ω i)) μ := by
    simpa [jointEmpty] using empty_integrable (μ := μ) X hX ({i} : Finset ι)
  simp only [hiddenCount, voidProbability, jointEmpty, Finset.prod_singleton]
  have hd : Integrable (fun ω => (X ω i : ℝ) - 1) μ := (hmean i).sub (integrable_const 1)
  rw [integral_add hd he, integral_sub (hmean i) (integrable_const 1)]
  simp

theorem mean_grid_loss {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : ∀ i, Measurable (fun ω => X ω i))
    (hmean : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ) (s : Finset ι)
    {q : ι → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    0 ≤ occupiedTransform μ X s q - gridTransform μ X s q ∧
    occupiedTransform μ X s q - gridTransform μ X s q ≤
      ∑ i ∈ s, q i * (1 - q i) * ∫ ω, hiddenCount (X ω i) ∂μ := by
  have hO := boundedProduct_integrable (μ := μ) X hX s
    (fun i n => occupiedFactor (q i) n) (fun i n => occupiedUnit _ (hq i) n)
  have hP := boundedProduct_integrable (μ := μ) X hX s
    (fun i n => q i ^ n) (fun i n => ⟨pow_nonneg (hq i).1 _, pow_le_one₀ (hq i).1 (hq i).2⟩)
  have hI (i : ι) : Integrable (fun ω => q i * (1-q i) * hiddenCount (X ω i)) μ :=
    (hidden_integrable hX hmean i).const_mul _
  unfold occupiedTransform gridTransform
  rw [← integral_sub hO hP]
  constructor
  · exact integral_nonneg fun ω => (grid_loss s q (X ω) hq).1
  · calc
      _ ≤ ∫ ω, ∑ i ∈ s, q i * (1-q i) * hiddenCount (X ω i) ∂μ :=
        integral_mono (hO.sub hP) (integrable_finsetSum _ (fun i _ => hI i))
          (fun ω => (grid_loss s q (X ω) hq).2)
      _ = _ := by rw [integral_finsetSum _ (fun i _ => hI i)]; simp only [integral_const_mul]

/-- Empty-subset terms cancel exactly. The factor in front of the common
joint-hole error is the probability that at least one cell is tested. -/
theorem occupancy_error {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {X : Ω → ι → ℕ} {Y : Ξ → ι → ℕ}
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hY : ∀ i, Measurable (fun ω => Y ω i))
    (s : Finset ι) {q : ι → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {ε : ℝ}
    (hv : ∀ a ∈ s.powerset, a ≠ ∅ → |voidProbability μ X a - voidProbability ν Y a| ≤ ε) :
    |occupiedTransform μ X s q - occupiedTransform ν Y s q| ≤ (1 - ∏ i ∈ s, q i) * ε := by
  classical
  let w : Finset ι → ℝ := fun a => weight s a q
  let d := fun a => voidProbability μ X a - voidProbability ν Y a
  have hem : d ∅ = 0 := by simp [d, voidProbability, jointEmpty]
  have hmem : ∅ ∈ s.powerset := by simp
  have hsum : ∑ a ∈ s.powerset.erase ∅, w a = 1 - ∏ i ∈ s, q i := by
    have h := Finset.sum_erase_add s.powerset w hmem
    have he : w ∅ = ∏ i ∈ s, q i := by simp [w, weight]
    rw [he, show ∑ a ∈ s.powerset, w a = 1 from weights_sum s q] at h
    linarith
  have heq : occupiedTransform μ X s q - occupiedTransform ν Y s q =
      ∑ a ∈ s.powerset.erase ∅, w a * d a := by
    rw [mean_occupancy_expansion X hX, mean_occupancy_expansion Y hY, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    simpa only [hem, mul_zero, add_zero] using
      (Finset.sum_erase_add s.powerset (fun a => w a * d a) hmem).symm
  rw [heq, ← hsum, Finset.sum_mul]
  calc
    _ ≤ ∑ a ∈ s.powerset.erase ∅, |w a * d a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun a ha => by
      rw [abs_mul, abs_of_nonneg (weight_nonneg s a q hq)]
      exact mul_le_mul_of_nonneg_left (hv a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1)
        (weight_nonneg s a q hq)

/-- Comparing signed losses uses a single reference collision budget. -/
theorem transform_error {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {X : Ω → ι → ℕ} {Y : Ξ → ι → ℕ}
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hY : ∀ i, Measurable (fun ω => Y ω i))
    (mx : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ)
    (my : ∀ i, Integrable (fun ω => (Y ω i : ℝ)) ν)
    (s : Finset ι) {q : ι → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {ε : ℝ} (he : 0 ≤ ε)
    (hv : ∀ a ∈ s.powerset, a ≠ ∅ → |voidProbability μ X a - voidProbability ν Y a| ≤ ε) :
    |gridTransform μ X s q - gridTransform ν Y s q| ≤
      (1 - ∏ i ∈ s, q i) * ε +
      ∑ i ∈ s, q i * (1 - q i) * ((∫ ω, hiddenCount (Y ω i) ∂ν) +
        |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν| + ε) := by
  classical
  have ho := abs_le.mp (occupancy_error hX hY s hq hv)
  have hx := mean_grid_loss hX mx s hq
  have hy := mean_grid_loss hY my s hq
  have hs (i : ι) (hi : i ∈ s) : (∫ ω, hiddenCount (X ω i) ∂μ) ≤
      (∫ ω, hiddenCount (Y ω i) ∂ν) +
        |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν| + ε := by
    rw [mean_hidden hX mx, mean_hidden hY my]
    have hv₁ := (abs_le.mp (hv {i} (by simpa using hi) (Finset.singleton_ne_empty i))).2
    linarith [le_abs_self ((∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν)]
  have hw (i : ι) : 0 ≤ q i * (1-q i) := mul_nonneg (hq i).1 (sub_nonneg.mpr (hq i).2)
  have ex := hx.2.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (hw i))
  have ey := hy.2.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (show (∫ ω, hiddenCount (Y ω i) ∂ν) ≤ (∫ ω, hiddenCount (Y ω i) ∂ν) +
      |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν| + ε by
      linarith [abs_nonneg ((∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν)]) (hw i))
  exact abs_le.mpr ⟨by linarith [ho.1, hy.1], by linarith [ho.2, hx.1]⟩

end RiemannResearch.Probability.JointVoidGrid
