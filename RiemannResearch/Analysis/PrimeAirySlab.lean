import RiemannResearch.Analysis.PrimeAiryCut
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace RiemannResearch.Analysis.PrimeAirySlab
open RiemannResearch.Analysis.PrimeAiryCut RiemannResearch.Analysis.PrimeAiryCorrection

/-!
# Independent short increments without a rate for the long kernel

A resampling proof of the fixed-slab step in KPZ_Simultaneous_Scaling,
p. 5. In the independent lattice model, replace the initial time layers
by independent copies when forming a second long kernel. The two copies
eventually agree on each rational evaluation strictly to one side of
zero. The landscape composition rule identifies a whole good kernel
from those evaluations. This is also a criterion for other environments.
For the underlying lattice kernel limit see Theorem 1.1 of the AI-generated
lattice manuscript prompted by Kołodziejek, Sorensen and Zeng,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models
(revision 73720f85). Its library is not imported.
-/

variable {E : Type*} [MetricSpace E]

def tube (K : Set E) (n : ℕ) :=
  ⋃ x ∈ K, Metric.ball x ((n : ℝ) + 1)⁻¹

theorem tube_open (K : Set E) (n : ℕ) : IsOpen (tube K n) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem in_tube (K : Set E) (n : ℕ) : K ⊆ tube K n := by
  intro x hx
  exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩

theorem along_tube {x y : ℕ → E} {φ : ℕ → ℕ} {z : E} (hφ : StrictMono φ)
    (hy : Tendsto (fun n => y (φ n)) atTop (𝓝 z))
    (hx : ∀ n, x n ∈ Metric.ball (y n) ((n : ℝ) + 1)⁻¹) :
    Tendsto (fun n => x (φ n)) atTop (𝓝 z) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hy _ h,
    (hr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds h)] with i hi ht
  have h1 := Metric.mem_ball.mp (hx (φ i))
  exact lt_of_le_of_lt (dist_triangle _ (y (φ i)) _) (by
    change ((↑(φ i) : ℝ) + 1)⁻¹ < ε / 2 at ht
    linarith)

/-- Finite side observations suffice near a compact core of good
landscapes. No reconstruction continuity on the ambient space is assumed. -/
theorem finite_sides (obs : ℕ → E → ℝ) (ho : ∀ i, Continuous (obs i))
    {K : Set E} (hk : IsCompact K)
    (sep : ∀ x ∈ K, ∀ y ∈ K, (∀ i, obs i x = obs i y) → x = y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ x ∈ tube K n, ∀ y ∈ tube K n,
      (∀ i ≤ n, obs i x = obs i y) → dist x y < ε := by
  by_contra! bad
  choose x hx y hy agree far using bad
  choose u hu hux using fun n => mem_iUnion₂.mp (hx n)
  choose v hv hvy using fun n => mem_iUnion₂.mp (hy n)
  obtain ⟨⟨a,b⟩, hab, φ, hφ, ht⟩ :=
    (hk.prod hk).tendsto_subseq (x := fun n => (u n, v n)) (fun n => ⟨hu n, hv n⟩)
  have h1 := along_tube (x := x) (y := u) (z := a) hφ
    ((continuous_fst.tendsto (a, b)).comp ht) hux
  have h2 := along_tube (x := y) (y := v) (z := b) hφ
    ((continuous_snd.tendsto (a, b)).comp ht) hvy
  have h3 : a = b := by
    refine sep a hab.1 b hab.2 fun i => ?_
    refine tendsto_nhds_unique (((ho i).tendsto a).comp h1) ?_
    refine (((ho i).tendsto b).comp h2).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
    exact (agree (φ j) i hj).symm
  have h4 : ε ≤ dist a b := ge_of_tendsto (h1.dist h2) (Eventually.of_forall fun j => far (φ j))
  rw [h3, dist_self] at h4
  exact (not_le.mpr he) h4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [BorelSpace E]

theorem closed_cost {P : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 p)) {F : Set E} (hF : IsClosed F) {d : ℝ}
    (hd : (p : Measure E).real F < d) :
    ∀ᶠ n in atTop, (P n : Measure E).real F < d := by
  have h1 : (p : Measure E) F < ENNReal.ofReal d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hd
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h2 h1)] with n hn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn

theorem compact_core {p : ProbabilityMeasure E}
    [(p : Measure E).InnerRegularCompactLTTop] {G : Set E}
    (hG : MeasurableSet G) (full : (p : Measure E) Gᶜ = 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K ⊆ G, IsCompact K ∧ (p : Measure E).real Kᶜ < δ := by
  obtain ⟨K, hKG, hK, hm⟩ := hG.exists_isCompact_sdiff_lt
    (measure_ne_top (p : Measure E) G) (ENNReal.ofReal_ne_zero_iff.mpr hd)
  have hsub : Kᶜ ⊆ (G \ K) ∪ Gᶜ := by
    intro x hx
    by_cases h : x ∈ G
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr h
  refine ⟨K, hKG, hK, ?_⟩
  apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) ?_
  simpa [full] using hm

/-- Under one marginal kernel limit and exact agreement eventually
at each fixed side evaluation, replacing short layers is negligible. -/
theorem resample {X Y : ℕ → Ω → E} (hx : ∀ n, Measurable (X n))
    (hy : ∀ n, Measurable (Y n)) {p : ProbabilityMeasure E}
    [(p : Measure E).InnerRegularCompactLTTop]
    (lim : Tendsto (fun n => lawOf μ (hx n)) atTop (𝓝 p))
    (copy : ∀ n, μ.map (Y n) = μ.map (X n))
    (obs : ℕ → E → ℝ) (ho : ∀ i, Continuous (obs i))
    {G : Set E} (hG : MeasurableSet G) (full : (p : Measure E) Gᶜ = 0)
    (sep : ∀ x ∈ G, ∀ y ∈ G, (∀ i, obs i x = obs i y) → x = y)
    (agree : ∀ i, ∀ᶠ n in atTop, ∀ ω, obs i (X n ω) = obs i (Y n ω))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ D : Set Ω, MeasurableSet D ∧ μ.real D ≤ ε ∧
      ∀ ω ∉ D, dist (X n ω) (Y n ω) < ε := by
  obtain ⟨K,hkg,hk,hsmall⟩ := compact_core hG full (show 0 < ε/2 by positivity)
  obtain ⟨j,hj⟩ := finite_sides obs ho hk
    (fun x ax y ay => sep x (hkg ax) y (hkg ay)) he
  let F := (tube K j)ᶜ
  have hf : IsClosed F := (tube_open K j).isClosed_compl
  have fp : (p : Measure E).real F < ε/2 :=
    lt_of_le_of_lt (measureReal_mono (compl_subset_compl.mpr (in_tube K j))) hsmall
  have ev : ∀ᶠ n in atTop, ∀ i ≤ j, ∀ ω, obs i (X n ω) = obs i (Y n ω) :=
    (eventually_all_finite (finite_Iic j)).mpr (fun i _ => agree i)
  filter_upwards [closed_cost lim hf fp, ev] with n hn hn'
  change (μ.map (X n)).real F < ε/2 at hn
  refine ⟨X n ⁻¹' F ∪ Y n ⁻¹' F, ((hx n) hf.measurableSet).union ((hy n) hf.measurableSet), ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [← map_measureReal_apply (hx n) hf.measurableSet,
        ← map_measureReal_apply (hy n) hf.measurableSet, copy]
    linarith
  · intro ω hω
    have hh := not_or.mp hω
    exact hj _ (not_not.mp hh.1) _ (not_not.mp hh.2) (fun i hi => hn' i hi ω)

/-- A concrete push-forward always provides the test-function coupling
used by the cut theorem. -/
theorem realizes_law {X : Ω → E} (hX : Measurable X) :
    realizes μ X (lawOf μ hX) := by
  intro f
  have hi : Integrable (fun ω => f (X ω)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hX).aestronglyMeasurable
      (ae_of_all μ fun ω => f.norm_coe_le_norm _)
  exact ⟨hi, integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable⟩

theorem replace_close [SecondCountableTopology E]
    {U V : ℕ → Ω → E} {P Q : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (hU : ∀ n, realizes μ (U n) (P n)) (hV : ∀ n, realizes μ (V n) (Q n))
    (hQ : Tendsto Q atTop (𝓝 p))
    (close : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ D : Set Ω, MeasurableSet D ∧ μ.real D ≤ δ ∧
      ∀ ω ∉ D, dist (U n ω) (V n ω) ≤ δ) :
    Tendsto P atTop (𝓝 p) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f ho hl
  obtain ⟨C,hC⟩ := ho
  obtain ⟨K,hK⟩ := hl
  let F : E →ᵇ ℝ := { toFun := f, continuous_toFun := hK.continuous, map_bounded' := ⟨C,hC⟩ }
  let T := fun q : ProbabilityMeasure E => ∫ x, f x ∂(q : Measure E)
  have h : Tendsto (fun n => T (Q n)) atTop (𝓝 (T p)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ F
  change Tendsto (fun n => T (P n)) atTop (𝓝 (T p))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := (ε/2) / ((K : ℝ) + |C| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : ((K : ℝ) + |C| + 1) * δ = ε/2 := by
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [close δ hd, Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with n hcl hn
  obtain ⟨D, hD, hm, hp⟩ := hcl
  have h1 : dist (T (P n)) (T (Q n)) ≤ ε/2 := by
    rw [Real.dist_eq]
    change |(∫ y, F y ∂(P n : Measure E)) - (∫ y, F y ∂(Q n : Measure E))| ≤ ε / 2
    rw [(hU n F).2, (hV n F).2]
    refine (mean_error (f := f) (U := U n) (V := V n) (hU n F).1 (hV n F).1
      (fun x y => (hC x y).trans (le_abs_self C)) hK.dist_le_mul (by positivity)
      hd.le D hD hp).trans ?_
    linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg C)]
  exact lt_of_le_of_lt (dist_triangle _ (T (Q n)) _) (by linarith)

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology E] [SecondCountableTopology F]

theorem prod_law {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {X : Ω → E} {Y : Ω → F}
    (hx : Measurable X) (hy : Measurable Y)
    (ind : IndepFun X Y μ) :
    lawOf μ (hx.prodMk hy) = (lawOf μ hx).prod (lawOf μ hy) :=
  Subtype.ext (ind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable)

/-- The fixed short slab and the original, unmodified long kernel.
Only marginal weak limits, finite-layer resampling and deterministic
reconstruction are needed. -/
theorem joint_slab {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → E} {Z : ℕ → Ω → F} {L : Ξ → E} {B : Ξ → F}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hz : ∀ n, Measurable (Z n)) (hl : Measurable L) (hb : Measurable B)
    [(lawOf ν hl : Measure E).InnerRegularCompactLTTop]
    (long : Tendsto (fun n => lawOf μ (hx n)) atTop (𝓝 (lawOf ν hl)))
    (short : Tendsto (fun n => lawOf μ (hz n)) atTop (𝓝 (lawOf ν hb)))
    (copy : ∀ n, μ.map (Y n) = μ.map (X n))
    (fresh : ∀ n, IndepFun (Y n) (Z n) μ) (product : IndepFun L B ν)
    (obs : ℕ → E → ℝ) (ho : ∀ i, Continuous (obs i))
    {G : Set E} (hG : MeasurableSet G) (full : (ν.map L) Gᶜ = 0)
    (sep : ∀ x ∈ G, ∀ y ∈ G, (∀ i, obs i x = obs i y) → x = y)
    (agree : ∀ i, ∀ᶠ n in atTop, ∀ ω, obs i (X n ω) = obs i (Y n ω)) :
    Tendsto (fun n => lawOf μ ((hx n).prodMk (hz n))) atTop
      (𝓝 (lawOf ν (hl.prodMk hb))) := by
  have hprod : Tendsto (fun n => lawOf μ ((hy n).prodMk (hz n))) atTop
      (𝓝 (lawOf ν (hl.prodMk hb))) := by
    have e (n) : lawOf μ (hy n) = lawOf μ (hx n) := Subtype.ext (copy n)
    simp_rw [fun n => prod_law (hy n) (hz n) (fresh n), e, prod_law hl hb product]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (long.prodMk_nhds short)
  refine replace_close (fun n => realizes_law ((hx n).prodMk (hz n)))
    (fun n => realizes_law ((hy n).prodMk (hz n))) hprod ?_
  intro δ hd
  filter_upwards [resample hx hy long copy obs ho hG full sep agree hd] with n hn
  obtain ⟨D,hm,hp,hx'⟩ := hn
  refine ⟨D,hm,hp,fun ω hω => ?_⟩
  rw [Prod.dist_eq,dist_self]
  exact max_le (hx' ω hω).le hd.le

/-- A coordinate observable reconstructed from the two sides of time
zero. Closure under sequential limits handles endpoints at zero.
Suprema of sums handle rational metric composition. -/
inductive FromSides (G : Set E) (obs : ℕ → E → ℝ) : (E → ℝ) → Prop
  | side (i : ℕ) : FromSides G obs (obs i)
  | limit (f : E → ℝ) (g : ℕ → E → ℝ) (built : ∀ i, FromSides G obs (g i))
      (lim : ∀ x ∈ G, Tendsto (fun i => g i x) atTop (𝓝 (f x))) : FromSides G obs f
  | compose (f : E → ℝ) (u v : ℕ → E → ℝ)
      (left : ∀ i, FromSides G obs (u i)) (right : ∀ i, FromSides G obs (v i))
      (rule : ∀ x ∈ G, f x = ⨆ i, u i x + v i x) : FromSides G obs f

theorem FromSides.unique {obs : ℕ → E → ℝ} {G : Set E} {f : E → ℝ}
    (h : FromSides G obs f) {x y : E} (hx : x ∈ G) (hy : y ∈ G)
    (e : ∀ i, obs i x = obs i y) : f x = f y := by
  induction h with
  | side i => exact e i
  | limit f g _ lim ih =>
    exact tendsto_nhds_unique (lim x hx)
      ((lim y hy).congr' (Eventually.of_forall fun i => (ih i).symm))
  | compose f u v _ _ rule ih jh =>
    rw [rule x hx, rule y hy]
    exact iSup_congr fun i => congrArg₂ (· + ·) (ih i) (jh i)

structure Sides (p : ProbabilityMeasure E) where
  obs : ℕ → E → ℝ
  cont : ∀ i, Continuous (obs i)
  G : Set E
  measurable : MeasurableSet G
  full : (p : Measure E) Gᶜ = 0
  /-- Every coordinate needed for extensionality has been reconstructed. -/
  ext : ∀ x ∈ G, ∀ y ∈ G, (∀ f, FromSides G obs f → f x = f y) → x = y

theorem Sides.separate {p : ProbabilityMeasure E} (S : Sides p) :
    ∀ x ∈ S.G, ∀ y ∈ S.G, (∀ i, S.obs i x = S.obs i y) → x = y :=
  fun x hx y hy he => S.ext x hx y hy fun _ h => h.unique hx hy he

variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  {ρ : Measure A} {η : Measure D} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]

/-- On ((exterior, independent copy), original block), the exterior
paired with the original block has the required product law. -/
theorem pair_copy :
    ((ρ.prod η).prod η).map (fun z => (z.1.1, z.2)) = ρ.prod η := by
  have h := (indepFun_prod (μ := ρ.prod η) (ν := η)
    (measurable_fst : Measurable (@Prod.fst A D)) (measurable_id : Measurable (@id D)))
  have h' := h.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  have e : ((ρ.prod η).prod η).map (fun z => z.1.1) = ρ := by
    rw [show (fun z : (A × D) × D => z.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  simpa only [id_eq, e, Measure.map_snd_prod, measure_univ, one_smul] using h'

/-- Product coordinates can depend on the scale through the functions
X and Z. They encode exterior noise and short-block noise, respectively.
The independence used below is proved on an enlarged product space. -/
theorem slab {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : ℕ → A × D → E} {Z : ℕ → D → F} {L : Ξ → E} {B : Ξ → F}
    (hx : ∀ n, Measurable (X n)) (hz : ∀ n, Measurable (Z n))
    (hl : Measurable L) (hb : Measurable B) [(lawOf ν hl : Measure E).InnerRegularCompactLTTop]
    (long : Tendsto (fun n => lawOf (ρ.prod η) (hx n)) atTop (𝓝 (lawOf ν hl)))
    (short : Tendsto (fun n => lawOf η (hz n)) atTop (𝓝 (lawOf ν hb)))
    (product : IndepFun L B ν) (S : Sides (lawOf ν hl))
    (side : ∀ i, ∀ᶠ n in atTop, ∀ a u v, S.obs i (X n (a,u)) = S.obs i (X n (a,v))) :
    Tendsto (fun n => lawOf (ρ.prod η) ((hx n).prodMk ((hz n).comp measurable_snd))) atTop
      (𝓝 (lawOf ν (hl.prodMk hb))) := by
  let m := (ρ.prod η).prod η
  let π : (A × D) × D → A × D := fun z => (z.1.1,z.2)
  have hπ : Measurable π := by unfold π; fun_prop
  have pe : m.map π = ρ.prod η := pair_copy
  have fe : m.map Prod.fst = ρ.prod η := by
    simp only [m, Measure.map_fst_prod, measure_univ, one_smul]
  have se : m.map Prod.snd = η := by
    simp only [m, Measure.map_snd_prod, measure_univ, one_smul]
  have hlong : Tendsto (fun n => lawOf m ((hx n).comp hπ)) atTop (𝓝 (lawOf ν hl)) := by
    refine long.congr' (Eventually.of_forall fun n => Subtype.ext ?_)
    change (ρ.prod η).map (X n) = m.map (X n ∘ π)
    rw [← Measure.map_map (hx n) hπ, pe]
  have hshort : Tendsto (fun n => lawOf m ((hz n).comp measurable_snd)) atTop
      (𝓝 (lawOf ν hb)) := by
    refine short.congr' (Eventually.of_forall fun n => Subtype.ext ?_)
    change η.map (Z n) = m.map (Z n ∘ Prod.snd)
    rw [← Measure.map_map (hz n) measurable_snd, se]
  have copy (n : ℕ) : m.map (X n ∘ Prod.fst) = m.map (X n ∘ π) := by
    rw [← Measure.map_map (hx n) measurable_fst, ← Measure.map_map (hx n) hπ, fe, pe]
  have h := joint_slab (fun n => (hx n).comp hπ) (fun n => (hx n).comp measurable_fst)
    (fun n => (hz n).comp measurable_snd) hl hb hlong hshort copy
    (fun n => indepFun_prod (hx n) (hz n)) product S.obs S.cont S.measurable S.full S.separate
    (fun i => (side i).mono fun n hn z => hn z.1.1 z.2 z.1.2)
  refine h.congr' (Eventually.of_forall fun n => Subtype.ext ?_)
  let f : A × D → E × F := fun x => (X n x,Z n x.2)
  have hf : Measurable f := (hx n).prodMk ((hz n).comp measurable_snd)
  change m.map (f ∘ π) = (ρ.prod η).map f
  rw [← Measure.map_map hf hπ, pe]


end RiemannResearch.Analysis.PrimeAirySlab
