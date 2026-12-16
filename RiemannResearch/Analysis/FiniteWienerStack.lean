import RiemannResearch.Analysis.FinitePassageConcatenation
import RiemannResearch.Probability.Wiener.BrownianMotion.Gaussian.BrownianMotion
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A common probability space for successive Brownian passages

The law is a countable product of the continuous modification of the Gaussian
coordinate process. The same array supplies the first block, its continuation
and the entire passage. A deterministic row offset and a positive affine clock
preserve the law of the normalized array. No random matrix identities are used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

abbrev Row := C(ℝ≥0, ℝ)
abbrev Stack := ℕ → Row

private def path (ω : ℝ≥0 → ℝ) : Row :=
  ⟨fun t => brownian t ω, continuous_brownian ω⟩

private theorem path_meas : Measurable path :=
  (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).2 measurable_brownian

def rowLaw : Measure Row := gaussianLimit.map path

instance : IsProbabilityMeasure rowLaw :=
  Measure.isProbabilityMeasure_map path_meas.aemeasurable

def clock (a c : ℝ≥0) (w : Row) : Row :=
  ⟨fun t => (Real.sqrt (c : ℝ))⁻¹ * (w (a+c*t) - w a), by fun_prop⟩

theorem clock_meas (a c : ℝ≥0) : Measurable (clock a c) :=
  (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).2 fun _ =>
    measurable_const.mul ((continuous_eval_const _).measurable.sub
      (continuous_eval_const _).measurable)

private def ev (w : Row) : ℝ≥0 → ℝ := fun t => w t

private theorem ev_meas : Measurable ev :=
  measurable_pi_lambda _ fun _ => (continuous_eval_const _).measurable

private theorem row_ext {μ ν : Measure Row} (h : μ.map ev = ν.map ev) : μ = ν := by
  have he : MeasurableSpace.comap ev (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace Row) := by
    change MeasurableSpace.comap ev
      (⨆ t : ℝ≥0, (inferInstance : MeasurableSpace ℝ).comap fun f : ℝ≥0 → ℝ => f t) = _
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, ev]
    exact ProbabilityTheory.ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap ev inferInstance] s := by rw [he]; exact hs
  obtain ⟨u, hu, rfl⟩ := hs'
  rw [← Measure.map_apply ev_meas hu, h, Measure.map_apply ev_meas hu]

theorem clock_law (a c : ℝ≥0) (hc : c ≠ 0) : rowLaw.map (clock a c) = rowLaw := by
  apply row_ext
  rw [Measure.map_map ev_meas (clock_meas a c), rowLaw, Measure.map_map
    (ev_meas.comp (clock_meas a c)) path_meas, Measure.map_map ev_meas path_meas]
  have hh := (isBrownianReal_brownian.shift a).smul hc
  exact (hh.hasLaw_gaussianLimit
    ((ev_meas.comp (clock_meas a c)).comp path_meas).aemeasurable).map_eq.trans
      hasLaw_brownian.map_eq.symm

def law : Measure Stack := Measure.infinitePi (fun _ : ℕ => rowLaw)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem iid_rows : iIndepFun (fun (i : ℕ) (ω : Stack) => ω i) law :=
  iIndepFun_infinitePi (Ω := fun _ : ℕ => Row) (P := fun _ => rowLaw)
    (𝓧 := fun _ => Row) (X := fun _ => id) (fun _ => measurable_id)

theorem eval_law (i : ℕ) : law.map (fun ω => ω i) = rowLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ => rowLaw) i

theorem brownian_row (i : ℕ) :
    IsBrownianReal (fun t (ω : Stack) => ω i t) law := by
  constructor
  · have h : HasLaw (fun (ω : Stack) (t : ℝ≥0) => ω i t) gaussianLimit law := by
      refine ⟨(ev_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
      change law.map (ev ∘ (fun ω => ω i)) = _
      rw [← Measure.map_map ev_meas (measurable_pi_apply i), eval_law, rowLaw,
        Measure.map_map ev_meas path_meas]
      exact hasLaw_brownian.map_eq
    exact h.IsPreBrownianReal
  · exact Filter.Eventually.of_forall fun ω => (ω i).continuous

def normalize (i : ℕ) (a c : ℝ≥0) (ω : Stack) : Stack := fun j => clock a c (ω (i+j))

theorem normalize_meas (i : ℕ) (a c : ℝ≥0) : Measurable (normalize i a c) :=
  measurable_pi_lambda _ fun j => (clock_meas a c).comp (measurable_pi_apply (i+j))

theorem normalize_law (i : ℕ) (a c : ℝ≥0) (hc : c ≠ 0) :
    law.map (normalize i a c) = law := by
  let f : Stack → Stack := fun ω j => ω (i+j)
  let g : Stack → Stack := fun ω j => clock a c (ω j)
  have hf : Measurable f := measurable_pi_lambda _ fun j => measurable_pi_apply (i+j)
  have hg : Measurable g := measurable_pi_lambda _ fun j =>
    (clock_meas a c).comp (measurable_pi_apply j)
  have h : law.map f = law := Measure.map_infinitePi_infinitePi_of_inj
    (Ω := fun _ : ℕ => Row) (P := fun _ => rowLaw) (f := fun j : ℕ => i+j)
    (by intro j k hj; exact Nat.add_left_cancel hj)
  change law.map (g ∘ f) = _
  rw [← Measure.map_map hg hf, h]
  unfold law g
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => rowLaw) (Y := fun _ => Row)
    (f := fun _ => clock a c) (fun _ => clock_meas _ _)]
  simp only [clock_law a c hc]

def rows (ω : Stack) (i : ℕ) (t : ℝ) := ω i t.toNNReal

theorem rows_cont (ω : Stack) (i : ℕ) : Continuous (rows ω i) := by unfold rows; fun_prop

def block (i n : ℕ) (a b : ℝ) (ω : Stack) := segment (afterRows (rows ω) i) n a b

theorem block_meas (i n : ℕ) (a b : ℝ) : Measurable (block i n a b) := by
  apply Continuous.measurable
  apply continuous_passage (fun ω : Stack => fun j : Fin n => rows ω (i+j.val)) _
    (fun _ => a) (fun _ => b) continuous_const continuous_const
  intro j
  exact continuous_eval.comp
    (((continuous_apply (i+j.val)).comp continuous_fst).prodMk
      (show Continuous (fun p : Stack × ℝ => p.2.toNNReal) by fun_prop))

theorem block_composition (ω : Stack) (i : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a c : ℝ} (hac : a ≤ c) :
    IsGreatest ((fun b => block i n a b ω + block (i+n) m b c ω) '' Icc a c)
      (block i (n+m) a c ω) := by
  have he : afterRows (afterRows (rows ω) i) n = afterRows (rows ω) (i+n) := by
    funext j
    simp only [afterRows, Nat.add_assoc]
  simpa only [block, he] using
    segment_composition (afterRows (rows ω) i) (fun j => rows_cont ω (i+j)) hn hm hac

/-- Clock scaling holds pathwise after normalization, for every positive row count. -/
theorem block_scaling (i : ℕ) {n : ℕ} (hn : 0 < n) (a c : ℝ≥0) (ω : Stack) :
    block i n a ((a : ℝ)+c) ω =
      Real.sqrt c * block 0 n 0 1 (normalize i a c ω) := by
  let w := fun j : Fin n => rows ω (i+j.val)
  let v := fun j : Fin n => rows (normalize i a c ω) (0+j.val)
  have hh (j : Fin n) (x : unitInterval) :
      v j (cutTime 0 1 x) =
        (Real.sqrt c)⁻¹ * (w j (cutTime a ((a : ℝ)+c) x) - ω (i+j.val) a) := by
    have et : a + c * (cutTime 0 1 x).toNNReal =
        (cutTime a ((a : ℝ)+c) x).toNNReal := by
      apply NNReal.eq
      simp [cutTime, max_eq_left x.2.1]
      <;> exact add_nonneg a.2 (mul_nonneg c.2 x.2.1)
    simp only [v, w, rows, normalize, clock, ContinuousMap.coe_mk, zero_add, et]
  have eq (s : Fin (n+1) → unitInterval) :
      score w a ((a : ℝ)+c) s = Real.sqrt c * score v 0 1 s := by
    unfold score
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hc : (c : ℝ) = 0
    · simp [cutTime, hc]
    have hu : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne c.2 (Ne.symm hc))).ne'
    rw [hh, hh, ← mul_sub, ← mul_assoc]
    simp only [mul_inv_cancel₀ hu, one_mul, sub_sub_sub_cancel_right]
  obtain ⟨s,hs,es,ms⟩ := exists_max_score hn w (fun j => rows_cont ω _) a ((a : ℝ)+c)
  obtain ⟨t,ht,et,mt⟩ := exists_max_score hn v (fun j => rows_cont _ _) 0 1
  change passage w _ _ = _ * passage v _ _
  rw [es,et]
  apply le_antisymm
  · rw [eq]
    exact mul_le_mul_of_nonneg_left (mt s hs) (Real.sqrt_nonneg _)
  · rw [← eq]
    exact ms t ht

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.iid_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iid_rows
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.brownian_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms brownian_row
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.clock_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clock_law
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.normalize_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalize_law
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.block_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_meas
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.block_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_composition
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.block_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_scaling
end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
