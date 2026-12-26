/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FourPrimeWeakAiry
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact transfer from native endpoint meshes

Source: user-provided KA-01 argument, extending the convex estimate in
FourPrimeWeakAiry (cb055232). X is the display compactum, K the compactum
containing all the vertices. The map e puts X in K. A finite mark space
carries the maximum metric, including when the two marks are dependent.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh
open SharedArray.SparseCells

variable {J V K X : Type*} [Fintype J] [Fintype V] [MetricSpace K] [CompactSpace K]
  [MetricSpace X] [CompactSpace X]

/-- Zero padding allows the active stencil to vary with the mark and endpoint.
Only vertices of positive weight need be nearby. -/
structure Mesh (J V : Type*) [Fintype V] (e : C(X, K)) (h : ℝ) where
  vertex : J → V → K
  w : J → V → C(X, ℝ)
  nonneg : ∀ j i x, 0 ≤ w j i x
  mass : ∀ j x, ∑ i, w j i x = 1
  localize : ∀ j i x, 0 < w j i x → dist (vertex j i) (e x) ≤ h

variable {e : C(X, K)} {h : ℝ}

/-- Restrict all marks simultaneously, possibly from a larger compact domain. -/
def restrict (e : C(X, K)) (A : J → C(K, ℝ)) (j : J) : C(X, ℝ) :=
  (A j).comp e

def Mesh.sample (M : Mesh J V e h) (B : J → C(K, ℝ)) (j : J) (i : V) :=
  B j (M.vertex j i)

def Mesh.interp (M : Mesh J V e h) (F : J → V → ℝ) (j : J) : C(X, ℝ) :=
  ⟨fun x => ∑ i, M.w j i x * F j i, by fun_prop⟩

omit [Fintype J] [CompactSpace X] [CompactSpace K] in
/-- The signed interpolation remainder, before taking any norm. -/
theorem Mesh.error_eq (M : Mesh J V e h) (F : J → V → ℝ) (B A : J → C(K, ℝ))
    (j : J) (x : X) :
    M.interp F j x - A j (e x) =
      ∑ i, M.w j i x * ((F j i - M.sample B j i) +
        (M.sample B j i - M.sample A j i) + (M.sample A j i - A j (e x))) := by
  simp only [sub_add_sub_cancel, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    M.mass, one_mul, Mesh.interp, ContinuousMap.coe_mk]

/-- A local stencil also works without continuous weights if only a pointwise
bound is needed. Zero weights place no restriction on the sampled values. -/
theorem active_average {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (c r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, 0 < w i → |f i - c| ≤ r) :
    |(∑ i ∈ s, w i * f i) - c| ≤ r := by
  let g := fun i => if 0 < w i then f i else c
  have he : ∑ i ∈ s, w i * f i = ∑ i ∈ s, w i * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : 0 < w i
    · simp [g, hp]
    · rw [le_antisymm (not_lt.mp hp) (hw i hi), zero_mul, zero_mul]
  rw [he]
  apply abs_weighted_average_sub_le s w g c r hw hs
  intro i hi
  by_cases hp : 0 < w i
  · simpa [g, hp] using hf i hi hp
  · simpa [g, hp] using hr

private def values (A : J → C(K, ℝ)) (h : ℝ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (j : J) (u v : K), dist u v ≤ h ∧ r = dist (A j u) (A j v)}

/-- The exact maximum modulus, zero also on an empty compactum. -/
def modulus (A : J → C(K, ℝ)) (h : ℝ) : ℝ := sSup (values A h)

private theorem eval_le (A B : J → C(K, ℝ)) (j : J) (u : K) :
    dist (A j u) (B j u) ≤ dist A B :=
  (ContinuousMap.dist_apply_le_dist u).trans
    ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist A B)) j)

omit [Fintype J] in
private theorem values_bdd [Finite J] (A : J → C(K, ℝ)) (h : ℝ) : BddAbove (values A h) := by
  let := Fintype.ofFinite J
  refine ⟨dist A 0 + dist A 0, ?_⟩
  rintro r (rfl | ⟨j, u, v, _, rfl⟩)
  · exact add_nonneg dist_nonneg dist_nonneg
  · apply (dist_triangle _ 0 _).trans
    rw [dist_comm 0]
    exact add_le_add (eval_le A 0 j u) (eval_le A 0 j v)

omit [Fintype J] in
theorem modulus_nonneg [Finite J] (A : J → C(K, ℝ)) (h : ℝ) : 0 ≤ modulus A h :=
  le_csSup (values_bdd A h) (Or.inl rfl)

omit [Fintype J] in
theorem le_modulus [Finite J] (A : J → C(K, ℝ)) (j : J) {u v : K} (huv : dist u v ≤ h) :
    dist (A j u) (A j v) ≤ modulus A h :=
  le_csSup (values_bdd A h) (Or.inr ⟨j, u, v, huv, rfl⟩)

omit [Fintype J] [CompactSpace K] in
theorem modulus_le (A : J → C(K, ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ (j : J) (u v : K), dist u v ≤ h → dist (A j u) (A j v) ≤ r) :
    modulus A h ≤ r := by
  apply csSup_le (show (values A h).Nonempty from ⟨0, Or.inl rfl⟩)
  rintro t (rfl | ⟨j, u, v, huv, rfl⟩)
  · exact hr
  · exact hb j u v huv

omit [Fintype J] in
theorem modulus_mono [Finite J] (A : J → C(K, ℝ)) {r : ℝ} (hle : h ≤ r) :
    modulus A h ≤ modulus A r :=
  modulus_le A (modulus_nonneg A r) fun j _ _ huv => le_modulus A j (huv.trans hle)

theorem modulus_lipschitz (h : ℝ) :
    LipschitzWith 2 (fun A : J → C(K, ℝ) => modulus A h) := by
  have hb (A B : J → C(K, ℝ)) : modulus A h ≤ modulus B h + 2 * dist A B := by
    apply modulus_le A (add_nonneg (modulus_nonneg B h) (by positivity))
    intro j u v huv
    have h₁ := dist_triangle (A j u) (B j u) (A j v)
    have h₂ := dist_triangle (B j u) (B j v) (A j v)
    rw [dist_comm (B j v) (A j v)] at h₂
    linarith only [h₁, h₂, eval_le A B j u, eval_le A B j v, le_modulus B j huv]
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [Real.dist_eq, abs_le]
  have h' := hb B A
  rw [dist_comm] at h'
  norm_num
  constructor <;> linarith only [hb A B, h']

omit [Fintype J] in
theorem modulus_tendsto [Finite J] {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (A : J → C(K, ℝ)) :
    Tendsto (fun n => modulus A (r n)) l (𝓝 0) := by
  let := Fintype.ofFinite J
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun u : K => fun j => A j u) := continuous_pi fun j => (A j).continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulus_nonneg _ _)]
  refine lt_of_le_of_lt (modulus_le A (half_pos hε).le ?_) (half_lt_self hε)
  intro j u v huv
  exact (dist_pi_le_iff (half_pos hε).le).mp (hd (huv.trans_lt hn)).le j

omit [CompactSpace X] in
theorem Mesh.sample_le (M : Mesh J V e h) (A B : J → C(K, ℝ)) :
    dist (M.sample A) (M.sample B) ≤ dist A B := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j => (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  exact eval_le A B j (M.vertex j i)

omit [CompactSpace K] in
theorem Mesh.interp_le (M : Mesh J V e h) (F G : J → V → ℝ) :
    dist (M.interp F) (M.interp G) ≤ dist F G := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j => (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq]
  change |(∑ i, M.w j i x * F j i) - ∑ i, M.w j i x * G j i| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, M.w j i x * dist F G := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (M.nonneg j i x), ← Real.dist_eq]
      apply mul_le_mul_of_nonneg_left _ (M.nonneg j i x)
      exact (dist_pi_le_iff dist_nonneg).mp
        ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist F G)) j) i
    _ = _ := by rw [← Finset.sum_mul, M.mass, one_mul]

omit [Fintype J] [CompactSpace K] in
theorem Mesh.continuous_interp [Finite J] (M : Mesh J V e h) : Continuous M.interp := by
  let := Fintype.ofFinite J
  exact (show LipschitzWith 1 M.interp from LipschitzWith.of_dist_le_mul fun F G => by
    simpa using M.interp_le F G).continuous

theorem Mesh.approx_le (M : Mesh J V e h) (A : J → C(K, ℝ)) :
    dist (M.interp (M.sample A)) (restrict e A) ≤ modulus A h := by
  refine (dist_pi_le_iff (modulus_nonneg A h)).2 fun j =>
    (ContinuousMap.dist_le (modulus_nonneg A h)).2 fun x => ?_
  rw [Real.dist_eq]
  apply active_average Finset.univ (fun i => M.w j i x) (M.sample A j) (A j (e x))
    _ (fun i _ => M.nonneg j i x) (M.mass j x) (modulus_nonneg A h)
  intro i _ hi
  rw [← Real.dist_eq]
  exact le_modulus A j (M.localize j i x hi)

/-- The grid discrepancy is measured in normalized units at the actual
vertices. The only spatial modulus belongs to the limiting field. -/
theorem Mesh.to_sheet (M : Mesh J V e h) (F : J → V → ℝ) (B A : J → C(K, ℝ)) :
    dist (M.interp F) (restrict e A) ≤
      dist F (M.sample B) + dist B A + modulus A h := by
  apply (dist_triangle _ (M.interp (M.sample A)) _).trans
  refine add_le_add ((M.interp_le _ _).trans ?_) (M.approx_le A)
  exact (dist_triangle _ (M.sample B) _).trans (add_le_add le_rfl (M.sample_le B A))

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace (J → C(K, ℝ))] [BorelSpace (J → C(K, ℝ))]
  {W : ℕ → Type*} [∀ n, Fintype (W n)] {r : ℕ → ℝ}
  (M : ∀ n, Mesh J (W n) e (r n)) (F : ∀ n, Ω → J → W n → ℝ)
  (B : ℕ → Ω → J → C(K, ℝ)) (A : Ω → J → C(K, ℝ))

/-- Convergence in probability on one space. The native grid size may change
at every index. The errors use the joint maximum over all the marks. -/
theorem in_probability (hr : Tendsto r atTop (𝓝 0)) (ha : AEMeasurable A μ)
    (hg : TendstoInMeasure μ (fun n ω => dist (F n ω) ((M n).sample (B n ω))) atTop 0)
    (hb : TendstoInMeasure μ B atTop A) :
    TendstoInMeasure μ (fun n ω => (M n).interp (F n ω)) atTop (fun ω => restrict e (A ω)) := by
  have hm : TendstoInMeasure μ (fun n ω => modulus (A ω) (r n)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      have hc := (modulus_lipschitz (J := J) (K := K) (r n)).continuous
      exact (hc.measurable.comp_aemeasurable ha).aestronglyMeasurable
    · exact ae_of_all _ fun ω => modulus_tendsto hr (A ω)
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have hsum := ((tendstoInMeasure_iff_dist.mp hg _ hδ).add
    (tendstoInMeasure_iff_dist.mp hb _ hδ)).add (tendstoInMeasure_iff_dist.mp hm _ hδ)
  simp only [zero_add, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
    abs_of_nonneg (modulus_nonneg _ _)] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ENNReal))) hsum (fun _ => zero_le) ?_
  intro n
  let G := {ω | ε / 3 ≤ dist (F n ω) ((M n).sample (B n ω))}
  let D := {ω | ε / 3 ≤ dist (B n ω) (A ω)}
  let U := {ω | ε / 3 ≤ modulus (A ω) (r n)}
  refine (measure_mono ?_).trans
    ((measure_union_le (G ∪ D) U).trans (add_le_add (measure_union_le G D) le_rfl))
  intro ω hω
  change ε ≤ dist ((M n).interp (F n ω)) (restrict e (A ω)) at hω
  by_contra hn
  simp only [G, D, U, mem_union, mem_ofPred_eq, not_or, not_le] at hn
  linarith only [hn.1.1, hn.1.2, hn.2, hω, (M n).to_sheet (F n ω) (B n ω) (A ω)]

/-- The weak conclusion uses measurability of the native vectors. -/
theorem in_distribution [MeasurableSpace (J → C(X, ℝ))] [BorelSpace (J → C(X, ℝ))]
    (hr : Tendsto r atTop (𝓝 0)) (ha : AEMeasurable A μ)
    (hf : ∀ n, AEMeasurable (F n) μ)
    (hg : TendstoInMeasure μ (fun n ω => dist (F n ω) ((M n).sample (B n ω))) atTop 0)
    (hb : TendstoInMeasure μ B atTop A) :
    TendstoInDistribution (fun n ω => (M n).interp (F n ω)) atTop
      (fun ω => restrict e (A ω)) (fun _ => μ) μ :=
  (in_probability M F B A hr ha hg hb).tendstoInDistribution fun n =>
    (M n).continuous_interp.measurable.comp_aemeasurable (hf n)

end Probability

/-- The observation map obtained by sampling a continuous field and then
interpolating its vertices. -/
def Mesh.observe (M : Mesh J V e h) (A : J → C(K, ℝ)) := M.interp (M.sample A)

omit [Fintype J] in
theorem Mesh.continuous_observe [Finite J] (M : Mesh J V e h) : Continuous M.observe := by
  let := Fintype.ofFinite J
  have hc : LipschitzWith 1 M.observe := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    rw [NNReal.coe_one, one_mul]
    exact (M.interp_le (M.sample A) (M.sample B)).trans (M.sample_le A B)
  exact hc.continuous

omit [Fintype J] in
theorem continuous_restrict [Finite J] (e : C(X, K)) : Continuous (restrict (J := J) e) := by
  let := Fintype.ofFinite J
  have hc : LipschitzWith 1 (restrict (J := J) e) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun j =>
      (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
    exact eval_le A B j (e x)
  exact hc.continuous

section Laws

variable {E ι : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (J → C(X, ℝ))] [BorelSpace (J → C(X, ℝ))]
  {l : Filter ι} [l.IsCountablyGenerated] {W : ι → Type*} [∀ i, Fintype (W i)]
  {r : ι → ℝ}

omit [Fintype J] in
/-- A law-only version for continuous fields, including couplings that
change with the row count. q selects all the desired marks together.
The law of the fields before endpoint resampling need only converge weakly. -/
theorem weak_of_weak [Finite J] (M : ∀ i, Mesh J (W i) e (r i)) (hr : Tendsto r l (𝓝 0))
    (q : E → J → C(K, ℝ)) (hq : Continuous q)
    {P : ι → ProbabilityMeasure E} {S : ProbabilityMeasure E}
    (hp : Tendsto P l (𝓝 S)) :
    Tendsto (fun i => (P i).map ((M i).continuous_observe.comp hq).measurable.aemeasurable)
      l (𝓝 (S.map ((continuous_restrict e).comp hq).measurable.aemeasurable)) := by
  let := Fintype.ofFinite J
  let a := restrict e ∘ q
  let b := fun i => (M i).observe ∘ q
  have ha : Continuous a := (continuous_restrict e).comp hq
  have hb (i) : Continuous (b i) := (M i).continuous_observe.comp hq
  have hp' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp ha
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D, hD⟩ ⟨L, hL⟩
  have h0 : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  have hm := tendsto_iff_forall_lipschitz_integral_tendsto.mp hp' f ⟨D, hD⟩ ⟨L, hL⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let g (δ : ℝ) (y : E) := min D ((L : ℝ) * modulus (q y) δ)
  have gc (δ) : Continuous (g δ) := continuous_const.min
    (continuous_const.mul ((modulus_lipschitz δ).continuous.comp hq))
  have g0 (δ y) : 0 ≤ g δ y :=
    le_min h0 (mul_nonneg L.coe_nonneg (modulus_nonneg _ _))
  have gb (δ y) : ‖g δ y‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 δ y)]
    exact min_le_left _ _
  let G (δ) := BoundedContinuousFunction.mkOfBound (⟨g δ, gc δ⟩ : C(E, ℝ)) (D + D)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (gb δ x) (gb δ y)))
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Tendsto (fun n => ∫ y, g (δ n) y ∂(S : Measure E)) atTop (𝓝 0) := by
    have hc := tendsto_integral_of_dominated_convergence (μ := (S : Measure E))
      (F := fun n => g (δ n)) (f := fun _ => (0 : ℝ)) (fun _ => D)
      (fun n => (gc _).aestronglyMeasurable) (integrable_const D)
      (fun _ => ae_of_all _ (gb _)) (ae_of_all _ (fun y => by
        have hh := (tendsto_const_nhds (x := D)).min
          ((modulus_tendsto ht (q y)).const_mul (L : ℝ))
        simpa only [mul_zero, min_eq_right h0] using hh))
    simpa only [integral_zero] using hc
  obtain ⟨n, hn⟩ := (hi.eventually_lt_const (half_pos hε)).exists
  have hpδ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp (G (δ n))
  have hδ : 0 < δ n := by unfold δ; positivity
  filter_upwards [hr.eventually_lt_const hδ, hpδ.eventually_lt_const hn,
    (Metric.tendsto_nhds.mp hm _ (half_pos hε))] with i hi hi' hi''
  apply lt_of_le_of_lt (dist_triangle _ (∫ z, f z ∂((P i).map ha.aemeasurable : Measure _)) _)
  refine lt_of_lt_of_le (add_lt_add (lt_of_le_of_lt ?_ hi') hi'') (add_halves ε).le
  have hf (c : E → J → C(X, ℝ)) (hc : Continuous c) :
      Integrable (fun y => f (c y)) (P i : Measure E) :=
    (BoundedContinuousFunction.mkOfBound (⟨f ∘ c, hL.continuous.comp hc⟩ : C(E, ℝ)) D
      (fun x y => hD (c x) (c y))).integrable _
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (hb i).aemeasurable hL.continuous.aestronglyMeasurable,
    integral_map ha.aemeasurable hL.continuous.aestronglyMeasurable,
    dist_eq_norm, ← integral_sub (hf _ (hb i)) (hf _ ha)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((hf _ (hb i)).sub (hf _ ha)).norm ((G (δ n)).integrable _)
  intro y
  change ‖f (b i y) - f (a y)‖ ≤ g (δ n) y
  rw [← dist_eq_norm]
  exact le_min (hD _ _) ((hL.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (((M i).approx_le (q y)).trans (modulus_mono _ hi.le))
      L.coe_nonneg))

/-- Weak convergence from native vertex data with a separate coupling at each
index. The Brownian field need only converge in law on the larger compactum.
The grid error is a tail probability on the current coupling. -/
theorem weak_of_grid [MeasurableSpace (J → C(K, ℝ))] [BorelSpace (J → C(K, ℝ))]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, ProbabilityMeasure (Ω i))
    (M : ∀ i, Mesh J (W i) e (r i)) (hr : Tendsto r l (𝓝 0))
    (F : ∀ i, Ω i → J → W i → ℝ) (B : ∀ i, Ω i → J → C(K, ℝ))
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i, Measurable (B i))
    {S : ProbabilityMeasure (J → C(K, ℝ))}
    (hB : Tendsto (fun i => (P i).map (hb i).aemeasurable) l (𝓝 S))
    (hg : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (P i : Measure (Ω i)).real
      {ω | δ ≤ dist (F i ω) ((M i).sample (B i ω))}) l (𝓝 0)) :
    Tendsto (fun i => (P i).map ((M i).continuous_interp.measurable.comp
      (hf i)).aemeasurable) l (𝓝 (S.map (continuous_restrict e).measurable.aemeasurable)) := by
  have hlim := weak_of_weak M hr id continuous_id hB
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D, hD⟩ ⟨L, hL⟩
  have h0 : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  have hw := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim f ⟨D, hD⟩ ⟨L, hL⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * ((L : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : (L : ℝ) * δ < ε / 4 := by
    have h : 4 * ((L : ℝ) + 1) * δ = ε := by unfold δ; field_simp
    linarith only [hδ, h]
  have ht : Tendsto (fun i => (P i : Measure (Ω i)).real
      {ω | δ ≤ dist (F i ω) ((M i).sample (B i ω))} * D) l (𝓝 0) := by
    simpa only [zero_mul] using (hg δ hδ).mul_const D
  filter_upwards [ht.eventually_lt_const (by positivity : 0 < ε / 4),
    Metric.tendsto_nhds.mp hw _ (half_pos hε)] with i hi hi'
  let μ : Measure (Ω i) := P i
  let u := (M i).interp ∘ F i
  let v := (M i).observe ∘ B i
  let bad := {ω | δ ≤ dist (F i ω) ((M i).sample (B i ω))}
  have hs : Continuous (M i).sample :=
    (show LipschitzWith 1 (M i).sample from LipschitzWith.of_dist_le_mul fun A C => by
      rw [NNReal.coe_one, one_mul]
      exact (M i).sample_le A C).continuous
  have hm : MeasurableSet bad :=
    measurableSet_le measurable_const ((hf i).dist (hs.measurable.comp (hb i)))
  have hu := (M i).continuous_interp.measurable.comp (hf i)
  have hv := (M i).continuous_observe.measurable.comp (hb i)
  have hfi (a : Ω i → J → C(X, ℝ)) (ha : Measurable a) :
      Integrable (fun ω => f (a ω)) μ := by
    apply (integrable_const (D + ‖f 0‖)).mono'
      (hL.continuous.measurable.comp ha).aestronglyMeasurable
    filter_upwards with ω
    exact (norm_le_norm_sub_add (f (a ω)) (f 0)).trans
      (add_le_add (by rw [← dist_eq_norm]; exact hD _ _) le_rfl)
  have hg' : dist (∫ ω, f (u ω) ∂μ) (∫ ω, f (v ω) ∂μ) < ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hfi u hu) (hfi v hv)]
    have hind : Integrable (bad.indicator fun _ => D) μ := (integrable_const _).indicator hm
    apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
    refine lt_of_le_of_lt (integral_mono ((hfi u hu).sub (hfi v hv)).norm
      ((integrable_const ((L : ℝ) * δ)).add hind) ?_) ?_
    · intro ω
      change ‖f (u ω) - f (v ω)‖ ≤ _ + bad.indicator (fun _ => D) ω
      rw [← dist_eq_norm]
      by_cases h : ω ∈ bad
      · rw [Set.indicator_of_mem h]
        exact (hD _ _).trans (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg hδ.le))
      · rw [Set.indicator_of_notMem h, add_zero]
        have he : dist (F i ω) ((M i).sample (B i ω)) ≤ δ := le_of_not_ge h
        exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (((M i).interp_le (F i ω) ((M i).sample (B i ω))).trans he) L.coe_nonneg)
    · change (∫ ω, (L : ℝ) * δ + bad.indicator (fun _ => D) ω ∂μ) < ε / 2
      rw [integral_add (integrable_const ((L : ℝ) * δ)) hind, integral_indicator hm,
        setIntegral_const, integral_const]
      change μ.real bad * D < ε / 4 at hi
      have hlt : (L : ℝ) * δ + μ.real bad * D < ε / 2 := by linarith only [hi, hsmall]
      simpa [smul_eq_mul] using hlt
  rw [ProbabilityMeasure.toMeasure_map, integral_map hu.aemeasurable
    hL.continuous.aestronglyMeasurable]
  have he : (∫ x, f x ∂(((P i).map (hb i).aemeasurable).map
      ((M i).continuous_observe.comp continuous_id).measurable.aemeasurable : Measure _)) =
      ∫ ω, f (v ω) ∂μ := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map ((M i).continuous_observe.comp continuous_id).measurable (hb i)]
    exact integral_map hv.aemeasurable hL.continuous.aestronglyMeasurable
  rw [he] at hi'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hg' hi').trans_le (add_halves ε).le)

end Laws

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.Mesh.to_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.to_sheet

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.in_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms in_probability

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.in_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms in_distribution

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.weak_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_of_weak

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.weak_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_of_grid

end RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh
