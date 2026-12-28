import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.XiOverlapKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# From joint Laplace observations to ordinary void probabilities

Source: user-provided argument on the joint Laplace criterion. This version
uses positive probes at arbitrary widths. No first moment bound on the
approximating processes is needed. The small multiple of the anchor is
itself one of the probes, so its expectation transfers by the same limit.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.PoissonWindow
open XiOverlap

/-- Positions may coincide. Each label has mass at least one. -/
structure Cloud (Ω ι : Type) [MeasurableSpace Ω] where
  x : Ω → ι → ℝ
  mass : ι → ℝ
  one_le : ∀ i, 1 ≤ mass i
  measurable : ∀ i, Measurable (fun u => x u i)

namespace Cloud
variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (X : Cloud Ω ι)

def hole (B : Set ℝ) := {u | ∀ i, X.x u i ∉ B}

theorem measurable_hole {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (X.hole B) := by
  rw [hole, ofPred_forall]
  exact MeasurableSet.iInter fun i => (X.measurable i hB).compl

def value (p : Probe) (u : Ω) := ∑' i, X.mass i * p.test (X.x u i)
def finite (μ : Measure Ω) := ∀ p : Probe, ∀ᵐ u ∂μ, Summable (fun i => X.mass i * p.test (X.x u i))
def laplace (μ : Measure Ω) (p : Probe) := ∫ u, Real.exp (-X.value p u) ∂μ

omit [Countable ι] in
theorem value_nonneg (p : Probe) (u : Ω) : 0 ≤ X.value p u :=
  tsum_nonneg fun i => mul_nonneg (zero_le_one.trans (X.one_le i)) (p.nonneg _)

theorem measurable_value (p : Probe) : Measurable (X.value p) :=
  Measurable.tsum fun i => measurable_const.mul (p.continuous.measurable.comp (X.measurable i))

theorem integrable_exp (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Probe) :
    Integrable (fun u => Real.exp (-X.value p u)) μ := by
  refine (integrable_const (1:ℝ)).mono' (X.measurable_value p).neg.exp.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (X.value_nonneg _ _))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A point anywhere in the inner set forces the exponential test to be small. -/
theorem upper (hf : X.finite μ) {p : Probe} {B : Set ℝ} (hB : MeasurableSet B)
    {M : ℝ} (h : ∀ y ∈ B, M ≤ p.test y) :
    X.laplace μ p ≤ μ.real (X.hole B) + Real.exp (-M) := by
  have hm := X.measurable_hole hB
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have he : X.laplace μ p ≤ ∫ u, (X.hole B).indicator (fun _ => (1:ℝ)) u + Real.exp (-M) ∂μ := by
    apply integral_mono_ae (X.integrable_exp μ p) (hi.add (integrable_const _))
    filter_upwards [hf p] with u hu
    simp only [Pi.add_apply]
    by_cases hh : u ∈ X.hole B
    · rw [indicator_of_mem hh]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (X.value_nonneg p u))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [indicator_of_notMem hh, zero_add, Real.exp_le_exp, neg_le_neg_iff]
    simp only [hole,mem_setOf_eq,not_forall,not_not] at hh
    obtain ⟨i,hi⟩ := hh
    exact (h _ hi).trans ((le_mul_of_one_le_left (p.nonneg _) (X.one_le i)).trans
      (hu.le_tsum i fun j _ => mul_nonneg (zero_le_one.trans (X.one_le j)) (p.nonneg _)))
  rw [integral_add hi (integrable_const _), integral_indicator_const (1:ℝ) hm, smul_eq_mul, mul_one,
    integral_const,
    probReal_univ, one_smul] at he
  exact he

/-- On the outer void only the anchor error remains. -/
theorem lower (hf : X.finite μ) {p q : Probe} {C : Set ℝ} (hC : MeasurableSet C)
    (h : ∀ y ∉ C, p.test y ≤ q.test y) :
    μ.real (X.hole C) + X.laplace μ q ≤ X.laplace μ p + 1 := by
  have hm := X.measurable_hole hC
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have he : (∫ u, (X.hole C).indicator (fun _ => (1:ℝ)) u + Real.exp (-X.value q u) ∂μ) ≤
      ∫ u, Real.exp (-X.value p u) + 1 ∂μ := by
    apply integral_mono_ae (hi.add (X.integrable_exp μ q))
      ((X.integrable_exp μ p).add (integrable_const _))
    filter_upwards [hf p, hf q] with u hp hq
    simp only [Pi.add_apply]
    by_cases hh : u ∈ X.hole C
    · rw [indicator_of_mem hh, add_comm]
      refine add_le_add ?_ le_rfl
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact hp.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h _ (hh i))
        (zero_le_one.trans (X.one_le i))) hq
    rw [indicator_of_notMem hh, zero_add]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (X.value_nonneg q u))).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [integral_add hi (X.integrable_exp μ q),
    integral_add (X.integrable_exp μ p) (integrable_const _),
    integral_indicator_const (1:ℝ) hm, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at he
  exact he

theorem anchor_limit (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => X.laplace μ (anchor ((n:ℝ)+1)⁻¹ (by positivity))) atTop (𝓝 1) := by
  let p (n : ℕ) := anchor ((n:ℝ)+1)⁻¹ (by positivity)
  have h : Tendsto (fun n => X.laplace μ (p n)) atTop (𝓝 (∫ _ : Ω, (1:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => (X.integrable_exp μ (p n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with u
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (X.value_nonneg _ _))
    · filter_upwards with u
      have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have heq (n : ℕ) : X.value (p n) u = ((n:ℝ)+1)⁻¹ * X.value (anchor 1 zero_le_one) u := by
        rw [value, value, ← tsum_mul_left]
        apply tsum_congr
        intro i
        simp only [p, anchor, Probe.test, one_mul]
        ring
      simp_rw [heq]
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
        (ht.mul_const (X.value (anchor 1 zero_le_one) u)).neg
  simpa [p] using h

end Cloud

variable {Ω ι Ξ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable ι] [Countable κ]
  {X : ℝ → Cloud Ω ι} {μ : ℝ → Measure Ω} {Y : Cloud Ξ κ} {ν : Measure Ξ}
  [IsProbabilityMeasure ν]

/-- Both directions of the comparison use just two fixed joint transforms. -/
theorem compare_holes (hx : ∀ᶠ T in atTop, IsProbabilityMeasure (μ T) ∧ (X T).finite (μ T))
    (hy : Y.finite ν)
    (hl : ∀ p, Tendsto (fun T => (X T).laplace (μ T) p) atTop (𝓝 (Y.laplace ν p)))
    {B C : Set ℝ} (hb : MeasurableSet B) (hc : MeasurableSet C) (hs : Separates B C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ν.real (Y.hole C) - ε < (μ T).real ((X T).hole B) ∧
      (μ T).real ((X T).hole C) < ν.real (Y.hole B) + ε := by
  obtain ⟨n, hn⟩ := ((Y.anchor_limit ν).eventually_const_lt
    (show 1 - ε/4 < 1 by linarith)).exists
  obtain ⟨M,hm,hexp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  change Real.exp (-M) < ε/4 at hexp
  let q := anchor ((n:ℝ)+1)⁻¹ (by positivity)
  change 1 - ε/4 < Y.laplace ν q at hn
  obtain ⟨p,hp,hpq⟩ := hs M ((n:ℝ)+1)⁻¹ hm (by positivity)
  have hq : ∀ y ∉ C, p.test y ≤ q.test y := hpq
  filter_upwards [hx,
    (hl p).eventually_const_lt (show Y.laplace ν p - ε/4 < Y.laplace ν p by linarith),
    (hl p).eventually_lt_const (show Y.laplace ν p < Y.laplace ν p + ε/4 by linarith),
    (hl q).eventually_const_lt hn] with T ht hl₁ hl₂ hl₃
  let _ := ht.1
  constructor
  · linarith [(X T).upper ht.2 hb hp, Y.lower hy hc hq]
  · linarith [(X T).lower ht.2 hc hq, Y.upper hy hb hp]

/-- Inner and outer sets with a small difference in target void probabilities. -/
def Regular (Y : Cloud Ξ κ) (ν : Measure Ξ) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ ε : ℝ, 0 < ε → ∃ A C : Set ℝ,
    MeasurableSet A ∧ MeasurableSet C ∧ A ⊆ B ∧ B ⊆ C ∧ Separates A B ∧ Separates B C ∧
    ν.real (Y.hole A) - ν.real (Y.hole C) < ε

omit [Countable κ] in
theorem Cloud.hole_anti {A B : Set ℝ} (h : A ⊆ B) : Y.hole B ⊆ Y.hole A :=
  fun _ hu i hi => hu i (h hi)

omit [Countable κ] [IsProbabilityMeasure ν] in
theorem regular_empty : Regular Y ν ∅ := by
  refine ⟨MeasurableSet.empty, fun ε he => ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,
    Subset.rfl,Subset.rfl,separates_empty,separates_empty,?_⟩⟩
  simpa using he

theorem Regular.union {B E : Set ℝ} (h : Regular Y ν B) (g : Regular Y ν E) :
    Regular Y ν (B ∪ E) := by
  refine ⟨h.1.union g.1, fun ε he => ?_⟩
  obtain ⟨A,C,ha,hc,hab,hbc,hs,ht,hε⟩ := h.2 _ (half_pos he)
  obtain ⟨D,F,hd,hf,hde,hef,hu,hv,hδ⟩ := g.2 _ (half_pos he)
  refine ⟨A ∪ D,C ∪ F,ha.union hd,hc.union hf,union_subset_union hab hde,
    union_subset_union hbc hef,hs.union hu,ht.union hv,?_⟩
  have hac := hab.trans hbc
  have hdf := hde.trans hef
  have hsub : Y.hole (A ∪ D) \ Y.hole (C ∪ F) ⊆
      (Y.hole A \ Y.hole C) ∪ (Y.hole D \ Y.hole F) := by
    rintro u ⟨h₁,h₂⟩
    by_cases hh : u ∈ Y.hole C
    · refine .inr ⟨Cloud.hole_anti subset_union_right h₁,fun h₃ => h₂ ?_⟩
      rintro i (hi|hi)
      · exact hh i hi
      · exact h₃ i hi
    · exact .inl ⟨Cloud.hole_anti subset_union_left h₁,hh⟩
  have hx := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff
      (Cloud.hole_anti (union_subset_union hac hdf)) (Y.measurable_hole (hc.union hf)),
    measureReal_sdiff (Cloud.hole_anti hac) (Y.measurable_hole hc),
    measureReal_sdiff (Cloud.hole_anti hdf) (Y.measurable_hole hf)] at hx
  linarith

omit [Countable κ] [IsProbabilityMeasure ν] in
theorem regular_Ioc {V : ℝ → ℝ} (hv : ∀ s, 0 < s → ContinuousAt V s)
    (law : ∀ a b : ℝ, a < b → ν.real (Y.hole (Ioc a b)) = V (b-a)) (a b : ℝ) :
    Regular Y ν (Ioc a b) := by
  by_cases hab : a < b
  · refine ⟨measurableSet_Ioc,fun ε he => ?_⟩
    have hp := sub_pos.mpr hab
    have ht : Tendsto (fun d : ℝ => V ((b-d)-(a+d)) - V ((b+d)-(a-d))) (𝓝 0) (𝓝 0) := by
      have h₁ : Tendsto (fun d : ℝ => (b-d)-(a+d)) (𝓝 0) (𝓝 (b-a)) := by
        simpa using (show ContinuousAt (fun d : ℝ => (b-d)-(a+d)) 0 by fun_prop).tendsto
      have h₂ : Tendsto (fun d : ℝ => (b+d)-(a-d)) (𝓝 0) (𝓝 (b-a)) := by
        simpa using (show ContinuousAt (fun d : ℝ => (b+d)-(a-d)) 0 by fun_prop).tendsto
      simpa using (((hv _ hp).tendsto.comp h₁).sub ((hv _ hp).tendsto.comp h₂))
    have hw : ∀ᶠ d : ℝ in 𝓝[>] 0, d < (b-a)/2 ∧
        V ((b-d)-(a+d)) - V ((b+d)-(a-d)) < ε :=
      ((gt_mem_nhds (half_pos hp) : ∀ᶠ d : ℝ in 𝓝 0, d < (b-a)/2).and
        (ht.eventually_lt_const he)).filter_mono nhdsWithin_le_nhds
    obtain ⟨d,⟨hd',hε⟩,hd⟩ :=
      (hw.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)).exists
    change 0 < d at hd
    have h₁ : a+d < b-d := by linarith
    have h₂ : a-d < b+d := by linarith
    refine ⟨Ioc (a+d) (b-d),Ioc (a-d) (b+d),measurableSet_Ioc,measurableSet_Ioc,
      Ioc_subset_Ioc (by linarith) (by linarith), Ioc_subset_Ioc (by linarith) (by linarith),
      ?_,separates_Ioc hab hd,?_⟩
    · simpa using separates_Ioc h₁ hd
    · rw [law _ _ h₁,law _ _ h₂]
      exact hε
  · rw [Ioc_eq_empty hab]
    exact regular_empty

theorem hole_limit (hx : ∀ᶠ T in atTop, IsProbabilityMeasure (μ T) ∧ (X T).finite (μ T))
    (hy : Y.finite ν)
    (hl : ∀ p, Tendsto (fun T => (X T).laplace (μ T) p) atTop (𝓝 (Y.laplace ν p)))
    {B : Set ℝ} (hb : Regular Y ν B) :
    Tendsto (fun T => (μ T).real ((X T).hole B)) atTop (𝓝 (ν.real (Y.hole B))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨A,C,ha,hc,hab,hbc,hs,ht,hm⟩ := hb.2 _ (half_pos he)
  filter_upwards [compare_holes hx hy hl ha hb.1 hs (half_pos he),
    compare_holes hx hy hl hb.1 hc ht (half_pos he)] with T h₁ h₂
  rw [Real.dist_eq, abs_lt]
  have hu := measureReal_mono (μ := ν) (Cloud.hole_anti (Y := Y) hab)
  have hv := measureReal_mono (μ := ν) (Cloud.hole_anti (Y := Y) hbc)
  constructor <;> linarith [h₁.2,h₂.1]

end RiemannResearch.Analysis.PoissonWindow
