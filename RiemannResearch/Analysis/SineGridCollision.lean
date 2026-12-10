import RiemannResearch.Analysis.SineGaussianMoment
import RiemannResearch.Probability.JointVoidLaplace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The sine collision budget for a joint-void grid

Source: the DPP Atlas, “Quantitative finite grid proof”. The fourth-power
sum retains the actual width of every cell. The final comparison uses a
single copy of the sine collision budget.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace RiemannResearch.Analysis.SineGridCollision
open RiemannResearch.Probability.JointVoidGrid

def cellPairBudget (a b : ℝ) : ℝ :=
  (∫ x in a..b, ∫ y in a..b, 1 - Real.sinc (Real.pi * (x-y))^2) / 2

theorem quadratic_cell_integral (a b : ℝ) :
    (∫ x in a..b, ∫ y in a..b, (x-y)^2) = (b-a)^4 / 6 := by
  have inner (x : ℝ) : (∫ y in a..b, (x-y)^2) = (x-a)^3/3 - (x-b)^3/3 := by
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => -(x-t)^3/3) ((x-y)^2) y := by
      apply ((((hasDerivAt_const y x).sub (hasDerivAt_id y)).fun_pow 3).neg.div_const (3:ℝ)).congr_deriv
      norm_num [id, Pi.sub_apply] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((by fun_prop : Continuous (fun y : ℝ => (x-y)^2)).intervalIntegrable _ _)]
    ring
  simp_rw [inner]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t-a)^4/12 - (t-b)^4/12)
      ((x-a)^3/3 - (x-b)^3/3) x := by
    apply (((((hasDerivAt_id x).sub_const a).fun_pow 4).div_const (12:ℝ)).sub
      ((((hasDerivAt_id x).sub_const b).fun_pow 4).div_const (12:ℝ))).congr_deriv
    norm_num [id, Pi.sub_apply] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => (x-a)^3/3 - (x-b)^3/3)).intervalIntegrable _ _)]
  ring

theorem cellPairBudget_le {a b : ℝ} (hab : a ≤ b) :
    cellPairBudget a b ≤ Real.pi^2 * (b-a)^4 / 36 := by
  let F := fun x y : ℝ => 1 - Real.sinc (Real.pi*(x-y))^2
  let G := fun x y : ℝ => (Real.pi^2 / 3) * (x-y)^2
  have hF : Continuous F.uncurry := by
    dsimp [F, Function.uncurry]
    exact continuous_const.sub ((Real.continuous_sinc.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2)
  have hG : Continuous G.uncurry := by dsimp [G, Function.uncurry]; fun_prop
  have hm (x y : ℝ) : F x y ≤ G x y := by
    calc
      _ ≤ (Real.pi*(x-y))^2/3 := GaussianGapTests.one_sub_sinc_sq_le _
      _ = _ := by dsimp [G]; ring
  have hi (x : ℝ) : (∫ y in a..b, F x y) ≤ ∫ y in a..b, G x y := by
    apply intervalIntegral.integral_mono_on hab
    · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact fun y _ => hm x y
  have hh : (∫ x in a..b, ∫ y in a..b, F x y) ≤ ∫ x in a..b, ∫ y in a..b, G x y :=
    intervalIntegral.integral_mono_on (μ := volume) hab
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF a b).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG a b).intervalIntegrable _ _)
    (fun x _ => hi x)
  have hg : (∫ x in a..b, ∫ y in a..b, G x y) = (Real.pi^2/3) * ((b-a)^4 / 6) := by
    simp only [G, intervalIntegral.integral_const_mul, quadratic_cell_integral]
  rw [hg] at hh
  change (∫ x in a..b, ∫ y in a..b, F x y) / 2 ≤ _
  linarith

theorem hiddenCount_le_factorial (n : ℕ) : hiddenCount n ≤ (n : ℝ) * (n-1) / 2 := by
  cases n with
  | zero => simp [hiddenCount, emptyCell]
  | succ n =>
    cases n with
    | zero => norm_num [hiddenCount, emptyCell]
    | succ n =>
      simp only [hiddenCount, emptyCell, Nat.succ_ne_zero, if_false, Nat.cast_succ]
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

/-- The reference process supplies its exact second factorial cell moment.
No factorial-moment hypothesis is used on the comparison process. -/
theorem mean_hidden_le_sine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℕ} {a b : ℝ} (hab : a ≤ b)
    (hH : Integrable (fun ω => hiddenCount (Y ω)) μ)
    (hF : Integrable (fun ω => (Y ω : ℝ) * ((Y ω : ℝ) - 1) / 2) μ)
    (hm : (∫ ω, (Y ω : ℝ) * ((Y ω : ℝ) - 1) / 2 ∂μ) = cellPairBudget a b) :
    (∫ ω, hiddenCount (Y ω) ∂μ) ≤ Real.pi^2 * (b-a)^4 / 36 := by
  calc
    _ ≤ _ := integral_mono hH hF fun ω => hiddenCount_le_factorial (Y ω)
    _ = _ := hm
    _ ≤ _ := cellPairBudget_le hab

/-- Sharp signed comparison on an irregular finite mesh. The factor in
front of the fourth-power sum is half the two-sided triangle estimate. -/
theorem sine_grid_transform_error {ι Ω Ξ : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {X : Ω → ι → ℕ} {Y : Ξ → ι → ℕ}
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hY : ∀ i, Measurable (fun ω => Y ω i))
    (mx : ∀ i, Integrable (fun ω => (X ω i : ℝ)) μ)
    (my : ∀ i, Integrable (fun ω => (Y ω i : ℝ)) ν)
    (s : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ s, a i ≤ b i) {q : ι → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {ε : ℝ} (he : 0 ≤ ε)
    (hv : ∀ u ∈ s.powerset, u ≠ ∅ → |voidProbability μ X u - voidProbability ν Y u| ≤ ε)
    (hpair : ∀ i ∈ s, (∫ ω, hiddenCount (Y ω i) ∂ν) ≤ cellPairBudget (a i) (b i)) :
    |gridTransform μ X s q - gridTransform ν Y s q| ≤ (1 - ∏ i ∈ s, q i) * ε +
      (1/4) * ((∑ i ∈ s, |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν|) + s.card * ε) +
      (Real.pi^2/144) * ∑ i ∈ s, (b i-a i)^4 := by
  let d := fun i => |(∫ ω, (X ω i : ℝ) ∂μ) - ∫ ω, (Y ω i : ℝ) ∂ν|
  have hb := transform_error hX hY mx my s hq he hv
  calc
    _ ≤ _ := hb
    _ ≤ (1 - ∏ i ∈ s, q i) * ε +
        ∑ i ∈ s, ((1/4) * d i + (1/4)*ε + (Real.pi^2/144) * (b i-a i)^4) := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := (hpair i hi).trans (cellPairBudget_le (hab i hi))
      have hn : 0 ≤ (∫ ω, hiddenCount (Y ω i) ∂ν) + d i + ε :=
        add_nonneg (add_nonneg (integral_nonneg fun ω => hiddenCount_nonneg _) (abs_nonneg _)) he
      calc
        _ ≤ (1/4) * ((∫ ω, hiddenCount (Y ω i) ∂ν) + d i + ε) :=
          mul_le_mul_of_nonneg_right (cell_thinning_le_quarter _) hn
        _ ≤ _ := by linarith
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, d]
      ring

theorem mesh_fourth_sum_le {ι : Type*} (s : Finset ι) (width : ι → ℝ) {h : ℝ}
    (hw : ∀ i ∈ s, width i ∈ Icc (0 : ℝ) h) :
    (∑ i ∈ s, (width i)^4) ≤ h^3 * ∑ i ∈ s, width i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw i hi).1 (hw i hi).2 3) (hw i hi).1

end RiemannResearch.Analysis.SineGridCollision
