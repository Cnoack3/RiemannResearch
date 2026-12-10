import RiemannResearch.Analysis.SineGridCollision
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Laplace tests from joint voids, first intensity and a spatial mesh

For a nonnegative spatial observable, the cost of sampling its values on
the grid is its oscillation times the expected number of points. The
collision budget keeps the fourth power of each individual cell width.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SineGridCollision
open RiemannResearch.Probability.JointVoidGrid

theorem exp_neg_distance {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u-v| := by
  have ordered (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Real.exp (-a) - Real.exp (-b) ≤ b-a := by
    have he : Real.exp (-b) = Real.exp (-a) * Real.exp (a-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    calc
      _ = Real.exp (-a) * (1-Real.exp (a-b)) := by ring
      _ ≤ Real.exp (-a) * (b-a) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a-b)]) (Real.exp_pos _).le
      _ ≤ 1 * (b-a) := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
        (sub_nonneg.mpr hab)
      _ = _ := one_mul _
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [ordered u v hu h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ordered v u hv h]

variable {ι Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def stepSum (s : Finset ι) (z : ι → ℝ) (x : ι → ℕ) : ℝ := ∑ i ∈ s, z i * x i

theorem exp_neg_stepSum (s : Finset ι) (z : ι → ℝ) (x : ι → ℕ) :
    Real.exp (-stepSum s z x) = ∏ i ∈ s, (Real.exp (-z i))^(x i) := by
  rw [stepSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.exp_nsmul, nsmul_eq_mul]
  congr 1
  ring

private theorem exp_neg_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → ℝ}
    (hu : Measurable U) (hp : ∀ᵐ ω ∂μ, 0 ≤ U ω) :
    Integrable (fun ω => Real.exp (-U ω)) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (Real.continuous_exp.measurable.comp hu.neg).aestronglyMeasurable
  filter_upwards [hp] with ω hw
  change ‖Real.exp (-(U ω))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)

/-- U is the full spatial integral, η bounds the within-cell variation of
its test, and X counts every occurrence. The pathwise approximation may
exclude null configurations. -/
theorem sampled_laplace_error {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hx : ∀ i, Measurable (fun ω => X ω i))
    (mx : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ) (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) {U : Ω → ℝ} (hu : Measurable U) (hp : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    {η : ℝ} (hd : ∀ᵐ ω ∂μ, |U ω - stepSum s z (X ω)| ≤ η * ∑ i ∈ s, (X ω i : ℝ)) :
    |(∫ ω, Real.exp (-U ω) ∂μ) - gridTransform μ X s (fun i => Real.exp (-z i))| ≤
      η * ∑ i ∈ s, ∫ ω, (X ω i : ℝ) ∂μ := by
  let Z := fun ω => stepSum s z (X ω)
  have zm : Measurable Z := s.measurable_fun_sum fun i _ =>
    measurable_const.mul ((measurable_of_countable ((↑) : ℕ → ℝ)).comp (hx i))
  have zp (ω : Ω) : 0 ≤ Z ω := Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (Nat.cast_nonneg _)
  have hsum : Integrable (fun ω => ∑ i ∈ s, (X ω i : ℝ)) μ := integrable_finsetSum _ (fun i _ => mx i)
  have hZ : gridTransform μ X s (fun i => Real.exp (-z i)) = ∫ ω, Real.exp (-Z ω) ∂μ := by
    unfold gridTransform
    simp only [Z, exp_neg_stepSum]
  rw [hZ, ← integral_sub (exp_neg_integrable hu hp) (exp_neg_integrable zm (ae_of_all _ zp)), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, η * ∑ i ∈ s, (X ω i : ℝ) ∂μ := by
      apply norm_integral_le_of_norm_le (hsum.const_mul η)
      filter_upwards [hp,hd] with ω hpos hosc
      rw [Real.norm_eq_abs]
      exact (exp_neg_distance hpos (zp ω)).trans hosc
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => mx i)]

/-- Full finite-mesh comparison. On a uniform mesh the final term is at
most π² ℓ h³/144. The sole void input concerns finite unions of active cells. -/
theorem sine_laplace_mesh_error [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ω → ι → ℕ} {Y : Ξ → ι → ℕ} (hx : ∀ i, Measurable (fun ω => X ω i))
    (hy : ∀ i, Measurable (fun ω => Y ω i))
    (mx : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ) (my : ∀ i, Integrable (fun ω => (Y ω i : ℝ)) ν)
    (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {U : Ω → ℝ} {V : Ξ → ℝ}
    (hu : Measurable U) (hup : ∀ᵐ ω ∂μ, 0 ≤ U ω) (hV : Measurable V) (hvp : ∀ᵐ ω ∂ν, 0 ≤ V ω)
    {η ε : ℝ} (hε : 0 ≤ ε)
    (dx : ∀ᵐ ω ∂μ, |U ω-stepSum s z (X ω)| ≤ η * ∑ i ∈ s, (X ω i : ℝ))
    (dy : ∀ᵐ ω ∂ν, |V ω-stepSum s z (Y ω)| ≤ η * ∑ i ∈ s, (Y ω i : ℝ))
    (hv : ∀ u ∈ s.powerset, u ≠ ∅ → |voidProbability μ X u - voidProbability ν Y u| ≤ ε)
    (hpair : ∀ i ∈ s, (∫ ω, hiddenCount (Y ω i) ∂ν) ≤ cellPairBudget (a i) (b i)) :
    |(∫ ω, Real.exp (-U ω) ∂μ) - ∫ ω, Real.exp (-V ω) ∂ν| ≤
      η * ((∑ i ∈ s, ∫ ω, (X ω i : ℝ) ∂μ) + ∑ i ∈ s, ∫ ω, (Y ω i : ℝ) ∂ν) +
      (1 - ∏ i ∈ s, Real.exp (-z i)) * ε +
      (1/4) * ((∑ i ∈ s, |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν|) + s.card * ε) +
      (Real.pi^2/144) * ∑ i ∈ s, (b i-a i)^4 := by
  let q := fun i => Real.exp (-z i)
  have hq (i : ι) : q i ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hz i))⟩
  have h₁ := abs_le.mp (sampled_laplace_error hx mx s hz hu hup dx)
  have h₂ := abs_le.mp (sampled_laplace_error hy my s hz hV hvp dy)
  have h₃ := abs_le.mp (sine_grid_transform_error hx hy mx my s a b hab hq hε hv hpair)
  dsimp only [q] at h₃
  rw [mul_add]
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2,h₃.1], by linarith [h₁.2,h₂.1,h₃.2]⟩

/-- Take the height limit on each fixed mesh before refining it. This
version also permits nonmonotone reference errors and arbitrary filters. -/
theorem laplace_tendsto_of_mesh {α : Type*} {l : Filter α} {A : α → ℝ} {v : ℝ}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in l, |A t - v| ≤ e n + δ) :
    Tendsto A l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by linarith
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hp).exists
  filter_upwards [h n (ε/2) hp] with t ht
  rw [Real.dist_eq]
  linarith

end RiemannResearch.Analysis.SineGridCollision
