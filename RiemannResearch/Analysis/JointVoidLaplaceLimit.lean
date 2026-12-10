import RiemannResearch.Analysis.SineGridLaplace

/-!
# Countable joint-void tests imply convergence of Laplace tests

Each mesh has finitely many cells and finitely many unions to test. The
height filter is arbitrary. Refinement occurs after the finite-grid height
limit. Arithmetic factorial moments of order two or higher are unnecessary.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SineGridCollision
open RiemannResearch.Probability.JointVoidGrid

private theorem finite_abs_error {α ι : Type*} {l : Filter α} {F : α → ι → ℝ}
    {v : ι → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (fun t => F t i) l (𝓝 (v i))) :
    Tendsto (fun t => ∑ i ∈ s, |F t i-v i|) l (𝓝 0) := by
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum s (fun i hi => ((hf i hi).sub (tendsto_const_nhds (x := v i))).abs)

/-- For shrinking meshes on a fixed total reference mass, first intensity
and avoidance probabilities on all finite cell unions suffice. The
reference supplies the sine second-factorial bound inside each cell. -/
theorem laplace_limit_of_joint_voids {α Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [DecidableEq ι] {l : Filter α} {μ : α → Measure Ω} [∀ t, IsProbabilityMeasure (μ t)]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {U : Ω → ℝ} {V : Ξ → ℝ}
    (hu : Measurable U) (hup : ∀ t, ∀ᵐ ω ∂μ t, 0 ≤ U ω)
    (hV : Measurable V) (hvp : ∀ᵐ ω ∂ν, 0 ≤ V ω)
    (s : ℕ → Finset ι) (a b z : ℕ → ι → ℝ) (hab : ∀ n i, i ∈ s n → a n i ≤ b n i)
    (hz : ∀ n i, 0 ≤ z n i)
    (X : ℕ → Ω → ι → ℕ) (Y : ℕ → Ξ → ι → ℕ)
    (hx : ∀ n i, Measurable (fun ω => X n ω i)) (hy : ∀ n i, Measurable (fun ω => Y n ω i))
    (mx : ∀ n t i, Integrable (fun ω => (X n ω i : ℝ)) (μ t))
    (my : ∀ n i, Integrable (fun ω => (Y n ω i : ℝ)) ν)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hwidth : Tendsto (fun n => ∑ i ∈ s n, (b n i - a n i)^4) atTop (𝓝 0))
    (dx : ∀ n t, ∀ᵐ ω ∂μ t, |U ω-stepSum (s n) (z n) (X n ω)| ≤ η n * ∑ i ∈ s n, (X n ω i : ℝ))
    (dy : ∀ n, ∀ᵐ ω ∂ν, |V ω-stepSum (s n) (z n) (Y n ω)| ≤ η n * ∑ i ∈ s n, (Y n ω i : ℝ))
    {L : ℝ} (hL : ∀ n, ∑ i ∈ s n, (∫ ω, (Y n ω i : ℝ) ∂ν) = L)
    (hm : ∀ n i, i ∈ s n → Tendsto (fun t => ∫ ω, (X n ω i : ℝ) ∂μ t) l
      (𝓝 (∫ ω, (Y n ω i : ℝ) ∂ν)))
    (hv : ∀ n u, u ∈ (s n).powerset → Tendsto (fun t => voidProbability (μ t) (X n) u) l
      (𝓝 (voidProbability ν (Y n) u)))
    (hpair : ∀ n i, i ∈ s n → (∫ ω, hiddenCount (Y n ω i) ∂ν) ≤ cellPairBudget (a n i) (b n i)) :
    Tendsto (fun t => ∫ ω, Real.exp (-U ω) ∂μ t) l (𝓝 (∫ ω, Real.exp (-V ω) ∂ν)) := by
  let W := fun n => ∑ i ∈ s n, (b n i-a n i)^4
  let e := fun n => η n * (L+L) + (Real.pi^2/144) * W n
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, zero_mul, mul_zero, add_zero] using
      (hη.mul_const (L+L)).add (hwidth.const_mul (Real.pi^2/144))
  apply laplace_tendsto_of_mesh he
  intro n δ hδ
  let E := fun t => ∑ u ∈ (s n).powerset, |voidProbability (μ t) (X n) u - voidProbability ν (Y n) u|
  let D := fun t => ∑ i ∈ s n, |(∫ ω, (X n ω i : ℝ) ∂μ t) - ∫ ω, (Y n ω i : ℝ) ∂ν|
  let M := fun t => ∑ i ∈ s n, ∫ ω, (X n ω i : ℝ) ∂μ t
  let P := 1 - ∏ i ∈ s n, Real.exp (-z n i)
  have ev : Tendsto E l (𝓝 0) := finite_abs_error (s n).powerset (hv n)
  have ed : Tendsto D l (𝓝 0) := finite_abs_error (s n) (hm n)
  have em : Tendsto M l (𝓝 L) := by
    simpa only [hL n] using tendsto_finsetSum (s n) (hm n)
  let F := fun t => η n * (M t + L) + P * E t + (1/4) * (D t + (s n).card * E t) +
    (Real.pi^2/144) * W n
  have ef : Tendsto F l (𝓝 (e n)) := by
    simpa only [F, e, mul_zero, add_zero] using
      ((((em.add_const L).const_mul (η n)).add (ev.const_mul P)).add
        ((ed.add (ev.const_mul ((s n).card : ℝ))).const_mul (1/4:ℝ))).add_const ((Real.pi^2/144)*W n)
  filter_upwards [ef.eventually_lt_const (show e n < e n+δ by linarith)] with t ht
  apply le_trans _ ht.le
  have hE : 0 ≤ E t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb := sine_laplace_mesh_error (hx n) (hy n) (mx n t) (my n) (s n) (a n) (b n)
    (hab n) (hz n) hu (hup t) hV hvp hE (dx n t) (dy n)
    (fun u hu _ => Finset.single_le_sum (fun j _ => abs_nonneg
       (voidProbability (μ t) (X n) j - voidProbability ν (Y n) j)) hu) (hpair n)
  simpa only [F, M, P, D, W, hL n] using hb

end RiemannResearch.Analysis.SineGridCollision
