import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.List.OfFn

/-! # Insertion operators on finite unordered real tuples

An insertion integrates one new point against a finite measure. Fubini makes
insertions commute. Their operator exponentials implement the absolutely
convergent factorial series used in finite-volume Janossy inversion.
-/

noncomputable section
open Function MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Probability.JanossyInsertion

/-- Finite unordered tuples, including multiplicities. The topology below
tests continuity on each finite Cartesian power. -/
abbrev Bag := Multiset ℝ

def pack {n : ℕ} (x : Fin n → ℝ) : Bag := (List.ofFn x : Multiset ℝ)

instance : TopologicalSpace Bag :=
  TopologicalSpace.coinduced (fun p : Σ n : ℕ, Fin n → ℝ => pack p.2) inferInstance

theorem continuous_pack (n : ℕ) : Continuous (@pack n) :=
  (show Continuous (fun p : Σ n : ℕ, Fin n → ℝ => pack p.2) from continuous_coinduced_rng).comp (continuous_sigmaMk (σ := fun n : ℕ => Fin n → ℝ) (i := n))

theorem continuous_on_bags {Y : Type*} [TopologicalSpace Y] {f : Bag → Y}
    (h : ∀ n, Continuous (fun x : Fin n → ℝ => f (pack x))) : Continuous f :=
  continuous_coinduced_dom.2 (continuous_sigma_iff.2 h)

theorem exists_pack (s : Bag) : ∃ n, ∃ x : Fin n → ℝ, pack x = s := by
  change ∃ n, ∃ x : Fin n → ℝ, (List.ofFn x : Multiset ℝ) = s
  induction (s : Multiset ℝ) using Quotient.inductionOn with
  | _ l => exact ⟨l.length, l.get, by simp⟩

def insert (y : ℝ) (s : Bag) : Bag := y ::ₘ (s : Multiset ℝ)

theorem insert_pack {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    insert y (pack x) = pack (Fin.cons y x) := by
  change _ = (List.ofFn (Fin.cons y x) : Multiset ℝ)
  simp [insert, pack, List.ofFn_succ]

private theorem cont_cons {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {a : Z → ℝ} {b : Z → Fin n → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => (Fin.cons (a z) (b z) : Fin (n+1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa [Function.comp_def] using (continuous_apply j).comp hb

theorem continuous_insert_point (s : Bag) : Continuous (fun y => insert y s) := by
  obtain ⟨n,x,rfl⟩ := exists_pack s
  simp_rw [insert_pack]
  exact (continuous_pack _).comp (cont_cons continuous_id continuous_const)

private theorem cont_two (s : Bag) :
    Continuous (fun p : ℝ × ℝ => insert p.2 (insert p.1 s)) := by
  obtain ⟨n,x,rfl⟩ := exists_pack s
  simp_rw [insert_pack]
  exact (continuous_pack _).comp (cont_cons continuous_snd (cont_cons continuous_fst continuous_const))

abbrev Tests := Bag →ᵇ ℝ

private theorem integrable_insert (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Tests) (s : Bag) :
    Integrable (fun y => f (insert y s)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.comp (continuous_insert_point s)).aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

private theorem bound_insert (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Tests) (s : Bag) :
    ‖∫ y, f (insert y s) ∂μ‖ ≤ μ.real univ * ‖f‖ := by
  calc
    _ ≤ ∫ _, ‖f‖ ∂μ := norm_integral_le_of_norm_le (integrable_const _)
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    _ = _ := by simp [smul_eq_mul]

private def average (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Tests) : Tests :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => ∫ y, f (insert y s) ∂μ) (by
    apply continuous_on_bags
    intro n
    apply continuous_iff_continuousAt.2
    intro x
    apply tendsto_integral_filter_of_norm_le_const
    · exact Filter.Eventually.of_forall fun z => (f.continuous.comp (continuous_insert_point (pack z))).aestronglyMeasurable
    · exact ⟨‖f‖, Filter.Eventually.of_forall fun z => ae_of_all _ fun y => f.norm_coe_le_norm _⟩
    · apply ae_of_all
      intro y
      simp_rw [insert_pack]
      exact (f.continuous.comp ((continuous_pack _).comp (cont_cons continuous_const continuous_id))).continuousAt)
    (μ.real univ * ‖f‖) (bound_insert μ f)

/-- Integrate over an additional, unlabelled point. -/
def op (μ : Measure ℝ) [IsFiniteMeasure μ] : Tests →L[ℝ] Tests :=
  LinearMap.mkContinuous
    { toFun := average μ
      map_add' := fun f g => by
        ext s
        exact integral_add (integrable_insert μ f s) (integrable_insert μ g s)
      map_smul' := fun c f => by
        ext s
        exact integral_const_mul c _ }
    (μ.real univ) fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 (bound_insert μ f)

theorem op_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Tests) (s : Bag) :
    op μ f s = ∫ y, f (insert y s) ∂μ := rfl

theorem op_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    op (μ + ν) = op μ + op ν := by
  ext f s
  exact integral_add_measure (integrable_insert μ f s) (integrable_insert ν f s)

theorem op_commute (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Commute (op μ) (op ν) := by
  change op μ * op ν = op ν * op μ
  ext f s
  change (∫ x, ∫ y, f (insert y (insert x s)) ∂ν ∂μ) = ∫ y, ∫ x, f (insert x (insert y s)) ∂μ ∂ν
  rw [integral_integral_swap]
  · exact integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x =>
      congrArg f (Multiset.cons_swap ..)))
  · exact (integrable_const ‖f‖).mono' (f.continuous.comp (cont_two s)).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)

/-- Cancellation of all exterior insertions in the exponential series. -/
theorem exp_restrict (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    NormedSpace.exp (op ν) * NormedSpace.exp (-op (μ + ν)) = NormedSpace.exp (-op μ) := by
  rw [op_add, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
  · congr 1
    abel
  · exact ((op_commute ν μ).add_right (Commute.refl _)).neg_right
  all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _


/-- Add an entire tuple at once. -/
def insertTuple {n : ℕ} (s : Bag) (x : Fin n → ℝ) : Bag :=
  (pack x : Multiset ℝ) + (s : Multiset ℝ)

theorem extend_cons {n : ℕ} (s : Bag) (a : ℝ) (x : Fin n → ℝ) :
    insertTuple s (Fin.cons a x) = insertTuple (insert a s) x := by
  change (pack (Fin.cons a x) : Multiset ℝ) + s = (pack x : Multiset ℝ) + (a ::ₘ s)
  rw [← insert_pack]
  simp [insert]

theorem continuous_extend {n : ℕ} (s : Bag) :
    Continuous (fun x : Fin n → ℝ => insertTuple s x) := by
  obtain ⟨m,y,rfl⟩ := exists_pack s
  have he (x : Fin n → ℝ) : insertTuple (pack y) x = pack (Fin.append x y) := by
    simp [insertTuple, pack, List.ofFn_fin_append]
  simp_rw [he]
  apply (continuous_pack _).comp
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using (continuous_apply j : Continuous (fun x : Fin n → ℝ => x j))
  · simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => y j))

theorem op_pow_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (f : Tests) (s : Bag) :
    (op μ ^ n) f s = ∫ x : Fin n → ℝ, f (insertTuple s x) ∂Measure.pi (fun _ => μ) := by
  induction n generalizing s with
  | zero =>
    rw [Measure.pi_of_empty _ (fun i : Fin 0 => i.elim0)]
    simp [insertTuple,pack]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let M := Measure.pi (fun _ : Fin n => μ)
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).integral_comp
      e.measurableEmbedding (fun p : ℝ × (Fin n → ℝ) => f (insertTuple (insert p.1 s) p.2))
    have he (x : Fin (n+1) → ℝ) : insertTuple (insert (e x).1 s) (e x).2 = insertTuple s x := by
      have h0 : (e x).2 = Fin.tail x := by funext i; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      rw [h0]
      change insertTuple (insert (x 0) s) (Fin.tail x) = _
      rw [← extend_cons, Fin.cons_self_tail]
    change (∫ x, f (insertTuple (insert (e x).1 s) (e x).2) ∂_) = _ at h
    simp_rw [he] at h
    rw [h, integral_prod]
    · rw [pow_succ', mul_apply_eq_comp, op_apply]
      exact integral_congr_ae (ae_of_all _ fun a => ih (insert a s))
    · have hc : Continuous (fun p : ℝ × (Fin n → ℝ) => f (insertTuple (insert p.1 s) p.2)) := by
        simp_rw [← extend_cons]
        exact f.continuous.comp ((continuous_extend s).comp (cont_cons continuous_fst continuous_snd))
      exact (integrable_const ‖f‖).mono' hc.aestronglyMeasurable
        (ae_of_all _ fun p => f.norm_coe_le_norm _)

/-- The operator exponential evaluated as the factorial series of genuine
finite product integrals, for either sign of the scalar. -/
theorem exp_op_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) (f : Tests) (s : Bag) :
    NormedSpace.exp (t • op μ) f s =
    ∑' n : ℕ, (t^n / n.factorial) *
      ∫ x : Fin n → ℝ, f (insertTuple s x) ∂Measure.pi (fun _ => μ) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • op μ)
  let L : (Tests →L[ℝ] Tests) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ s).comp (ContinuousLinearMap.apply ℝ Tests f)
  have hh := L.hasSum h
  change L (NormedSpace.exp (t • op μ)) = _
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro n
  rw [← op_pow_apply]
  simp [L, smul_pow, div_eq_inv_mul, mul_assoc]


end RiemannResearch.Probability.JanossyInsertion
