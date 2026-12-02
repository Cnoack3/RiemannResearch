import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Weak-law comparisons for uniformly sampled occurrence labels

These lemmas retain the finite boundary when shifting the label or using a
shorter valid prefix. They apply to observations depending on the cutoff. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.UniformLabels
open ThreePrimeFirstGap

/-- Sample precisely `M` labels at a nonempty cutoff; use label zero when `M=0`. -/
def law {E : Type*} [MeasurableSpace E] (M : ℕ) (x : ℕ → E) : ProbabilityMeasure E :=
  labelLaw (M-1) x

theorem map_law {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (M : ℕ) (x : ℕ → E) {f : E → D} (hf : Measurable f) :
    (law M x).map hf.aemeasurable = law M (fun j => f (x j)) := labelLaw_map _ x f hf

theorem integral_law {E : Type*} [MeasurableSpace E] (M : ℕ) (hM : 0 < M)
    (x : ℕ → E) (f : E → ℝ) (hf : Measurable f) :
    ∫ v, f v ∂law M x = (∑ j ∈ Finset.range M, f (x j)) / (M:ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let g := fun j : Fin (n+1) => x j.val
  have hg : Measurable g := Measurable.of_discrete
  have hμ : (law (n+1) x : Measure E) =
      Measure.map g (PMF.uniformOfFintype (Fin (n+1))).toMeasure := by
    change ((PMF.uniformOfFintype (Fin (n+1))).map g).toMeasure = _
    exact (PMF.toMeasure_map g _ hg).symm
  rw [hμ,integral_map hg.aemeasurable hf.aestronglyMeasurable,PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,g,← Finset.mul_sum,div_eq_inv_mul]
  rw [← Fin.sum_univ_eq_sum_range]

variable {I E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter I} [l.IsCountablyGenerated]

/-- Replacing each observation on the same uniform sample by one close in mean
preserves its whole weak limit. -/
theorem transfer {M : I → ℕ} (x y : I → ℕ → E) {a : ProbabilityMeasure E}
    (hm : ∀ᶠ i in l, 0 < M i)
    (hmean : Tendsto (fun i => (∑ j ∈ Finset.range (M i), dist (x i j) (y i j)) / (M i:ℝ)) l (𝓝 0))
    (hy : Tendsto (fun i => law (M i) (y i)) l (𝓝 a)) :
    Tendsto (fun i => law (M i) (x i)) l (𝓝 a) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hyf := tendsto_iff_forall_lipschitz_integral_tendsto.mp hy f hb hl
  obtain ⟨L,hL⟩ := hl
  have hd : Tendsto (fun i => (∫ z, f z ∂law (M i) (x i)) - ∫ z, f z ∂law (M i) (y i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hmean.const_mul (L:ℝ))
    filter_upwards [hm] with i hi
    rw [integral_law _ hi _ _ hL.continuous.measurable,integral_law _ hi _ _ hL.continuous.measurable,
      ← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M i)),
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => by simpa only [← Real.dist_eq] using hL.dist_le_mul (x i j) (y i j)
  simpa using hd.add hyf

/-- A fixed change of origin preserves and reflects the weak limit of a
uniform label sample. Only the two boundary blocks enter the test averages. -/
theorem shift_iff {M : I → ℕ} (x : I → ℕ → E) (r : ℕ) {a : ProbabilityMeasure E}
    (hm : Tendsto M l atTop) :
    Tendsto (fun i => law (M i) (fun j => x i (j+r))) l (𝓝 a) ↔
      Tendsto (fun i => law (M i) (x i)) l (𝓝 a) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto, tendsto_iff_forall_lipschitz_integral_tendsto]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hb
  apply forall_congr'
  intro hl
  obtain ⟨C,hC⟩ := hb
  obtain ⟨L,hL⟩ := hl
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hd : Tendsto (fun i => (∫ z, f z ∂law (M i) (fun j => x i (j+r))) -
      ∫ z, f z ∂law (M i) (x i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hi :
      Tendsto (fun i => (r:ℝ)*C / (M i:ℝ)) l (𝓝 0))
    filter_upwards [hm.eventually_gt_atTop 0] with i hp
    rw [integral_law _ hp _ _ hL.continuous.measurable, integral_law _ hp _ _ hL.continuous.measurable,
      ← sub_div, ← Finset.sum_sub_distrib, OrdinateLagPhase.lag_gap_sum_identity (fun j => f (x i j)) (M i) r,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M i))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [Real.dist_eq] using Finset.sum_le_sum (s := Finset.range r)
      (fun j _ => hC (x i (M i + j)) (x i j))
  constructor
  · intro h
    simpa using h.sub hd
  · intro h
    simpa using hd.add h

/-- Moving the label to its successor preserves the weak limit. -/
theorem next {M : I → ℕ} (x : I → ℕ → E) {a : ProbabilityMeasure E}
    (hm : Tendsto M l atTop) (hx : Tendsto (fun i => law (M i) (x i)) l (𝓝 a)) :
    Tendsto (fun i => law (M i) (fun j => x i (j+1))) l (𝓝 a) :=
  (shift_iff x 1 hm).2 hx

/-- Dropping a vanishing fraction from the upper end preserves every weak limit,
even when the observations vary with the cutoff. -/
theorem trim [Nonempty E] {N M : I → ℕ} (x : I → ℕ → E) {a : ProbabilityMeasure E}
    (hm : ∀ᶠ i in l, 0 < M i ∧ M i ≤ N i)
    (hfrac : Tendsto (fun i => (M i:ℝ)/(N i:ℝ)) l (𝓝 1))
    (hx : Tendsto (fun i => law (N i) (x i)) l (𝓝 a)) :
    Tendsto (fun i => law (M i) (x i)) l (𝓝 a) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hx' := tendsto_iff_forall_lipschitz_integral_tendsto.mp hx f hb hl
  obtain ⟨C,hC⟩ := hb
  obtain ⟨L,hL⟩ := hl
  have hd : Tendsto (fun i => (∫ z, f z ∂law (N i) (x i)) -
       (M i:ℝ)/(N i:ℝ)*(∫ z, f z ∂law (M i) (x i))) l (𝓝 0) := by
    classical
    let e : E := Classical.choice inferInstance
    let B := C + |f e|
    have hbound (z : E) : |f z| ≤ B := by
      calc
        _ ≤ |f z-f e| + |f e| := by simpa using abs_add_le (f z-f e) (f e)
        _ ≤ _ := by dsimp [B]; linarith [show |f z-f e| ≤ C from hC z e]
    apply squeeze_zero_norm' _ (by simpa using ((show Tendsto (fun _ : I => (1:ℝ)) l (𝓝 1) from tendsto_const_nhds).sub hfrac).mul_const B)
    filter_upwards [hm] with i hi
    have hn : 0 < N i := hi.1.trans_le hi.2
    have hmr : (M i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.1.ne'
    have hnr : (N i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [integral_law _ hn _ _ hL.continuous.measurable,integral_law _ hi.1 _ _ hL.continuous.measurable]
    have hs := Finset.sum_range_add (fun j => f (x i j)) (M i) (N i-M i)
    rw [Nat.add_sub_of_le hi.2] at hs
    rw [hs]
    have hcan (u v : ℝ) : (u+v)/(N i:ℝ) - (M i:ℝ)/(N i:ℝ)*(u/(M i:ℝ)) = v/(N i:ℝ) := by
      field_simp <;> ring
    rw [hcan, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N i))]
    calc
      _ ≤ ((N i-M i:ℕ):ℝ)*B/(N i:ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        simpa using Finset.sum_le_sum (s := Finset.range (N i-M i)) (fun j _ => hbound (x i (M i+j)))
      _ = _ := by rw [Nat.cast_sub hi.2]; field_simp <;> ring
  have hm' : Tendsto (fun i => (M i:ℝ)/(N i:ℝ) * (∫ z, f z ∂law (M i) (x i))) l
      (𝓝 (∫ z, f z ∂a)) := by simpa using hx'.sub hd
  apply (show Tendsto _ l (𝓝 (∫ z, f z ∂a)) from by simpa using hm'.div hfrac one_ne_zero).congr'
  filter_upwards [hm] with i hi
  have hp : (M i:ℝ)/(N i:ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hi.1.ne')
    (Nat.cast_ne_zero.mpr (hi.1.trans_le hi.2).ne')
  change ((M i:ℝ)/(N i:ℝ) * _) / ((M i:ℝ)/(N i:ℝ)) = _
  exact mul_div_cancel_left₀ _ hp

end RiemannResearch.Analysis.UniformLabels
