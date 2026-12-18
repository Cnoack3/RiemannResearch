import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set Topology
open scoped Real
noncomputable section

open scoped BoundedContinuousFunction
open ProbabilityTheory

/-!
# Common Airy correction for the prime-phase two-source experiment

C. Noack, Prime Phases and the Airy Sheet, Theorem 2 (common correction),
and KPZ Lattice Paths, p. 3. Reference inputs suggested by the Airy
difference profile theorem of Ganguly–Hegde (arXiv:2103.12029) and the
Brownian absolute continuity of Corwin–Hammond (arXiv:1108.2291).
The marginal Gaussian and independent-increment properties of the reference
law are explicit. We do not assume independence from the whole landscape.
-/

namespace RiemannResearch.Analysis.PrimeAiryCorrection

/-- Index n encodes m = n+1 to keep the first mesh point in the unit interval. -/
def scale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)
def clip (a x : ℝ) := max 0 (x - a)

def common (I : Type*) [TopologicalSpace I] (a x : ℝ) : C(I, ℝ) :=
  ContinuousMap.const I (clip a x)

theorem continuous_common (I : Type*) [TopologicalSpace I] (a : ℝ) :
    Continuous (common I a) := by
  unfold common clip
  fun_prop

theorem flatten {I : Type*} [TopologicalSpace I] {a w b ℓ u : ℝ}
    {d H : C(I, ℝ)} (h : ∀ t, ℓ ≤ d t ∧ d t ≤ u)
    (hb : ℓ ≤ b ∧ b ≤ u) (flat : u = ℓ)
    (hc : ∀ t, H t = clip a (w * d t)) : H = common I a (w * b) := by
  ext t
  have eq : d t = b := by linarith [h t]
  rw [hc, eq]
  rfl

/-- A reference process. On variance-two Wiener space take Z to be
sqrt(m) W(1/m), and erase the first 1/m by subtracting W(t ∧ 1/m)
from W(t). Only independent increments under W enter this definition. -/
structure Reference {X : Type*} [MetricSpace X] [MeasurableSpace X] (W : Measure X) where
  Z : ℕ → X → ℝ
  erase : ℕ → X → X
  mz : ∀ n, Measurable (Z n)
  me : ∀ n, Measurable (erase n)
  back : ∀ᵐ x ∂W, Tendsto (fun n => erase n x) atTop (𝓝 x)
  indep : ∀ n, IndepFun (Z n) (erase n) W
  normal : ∀ n, W.map (Z n) = gaussianReal 0 2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Measure X} [IsProbabilityMeasure W]

omit [IsProbabilityMeasure W] in
theorem Reference.split (R : Reference W) (n : ℕ) (g : X →ᵇ ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫ x in R.Z n ⁻¹' B, g (R.erase n x) ∂W) =
    (gaussianReal 0 2).real B * ∫ x, g (R.erase n x) ∂W := by
  let u := B.indicator (fun _ => (1 : ℝ))
  have hu : Measurable u := measurable_const.indicator hB
  have hd := (R.indep n).integral_fun_comp_mul_comp
    (R.mz n).aemeasurable (R.me n).aemeasurable
    hu.aestronglyMeasurable g.continuous.measurable.aestronglyMeasurable
  have hz : (∫ x, u (R.Z n x) ∂W) = (gaussianReal 0 2).real B := by
    rw [← integral_map (R.mz n).aemeasurable hu.aestronglyMeasurable, R.normal]
    simp [u, integral_indicator hB]
  rw [hz] at hd
  rw [← hd, ← integral_indicator ((R.mz n) hB)]
  apply integral_congr_ae
  exact ae_of_all W fun x => by
    by_cases h : R.Z n x ∈ B <;> simp [u, h]

omit [MetricSpace X] [BorelSpace X] [IsProbabilityMeasure W] in
theorem set_error {f g : X → ℝ} (hf : Integrable f W) (hg : Integrable g W) (s : Set X) :
    |(∫ x in s, f x ∂W) - ∫ x in s, g x ∂W| ≤ ∫ x, ‖f x - g x‖ ∂W := by
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure Measure.restrict_le_self
      (ae_of_all W fun _ => norm_nonneg _) (hf.sub hg).norm)

/-- The Gaussian germ is asymptotically invisible to every integrable
change of density. This also works for densities of restricted laws, which
is what gives independence from the *entire* macroscopic environment. -/
theorem Reference.mix (R : Reference W) [W.WeaklyRegular] {ν : Measure X}
    [IsFiniteMeasure ν] (ac : ν ≪ W) {B : Set ℝ} (hB : MeasurableSet B) :
    Tendsto (fun n => ν.real (R.Z n ⁻¹' B)) atTop
      (𝓝 ((gaussianReal 0 2).real B * ν.real univ)) := by
  let f := fun x => (ν.rnDeriv W x).toReal
  have hf : Integrable f W := by
    rw [← integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν univ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hfg, _⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 4 by positivity)
  let u := fun n x => g (R.erase n x)
  have hu (n) : Measurable (u n) := g.continuous.measurable.comp (R.me n)
  have hi (n) : Integrable (u n) W :=
    (integrable_const ‖g‖).mono' (hu n).aestronglyMeasurable
      (ae_of_all W fun x => g.norm_coe_le_norm _)
  have ht : Tendsto (fun n => ∫ x, ‖f x - u n x‖ ∂W) atTop
      (𝓝 (∫ x, ‖f x - g x‖ ∂W)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ + ‖g‖)
      (fun n => (hf.sub (hi n)).norm.aestronglyMeasurable)
      (hf.norm.add (integrable_const _)) (fun n => ae_of_all W fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_right (g.norm_coe_le_norm _) _)
    · filter_upwards [R.back] with x hx
      exact (tendsto_const_nhds.sub ((g.continuous.tendsto x).comp hx)).norm
  have he := ht.eventually (gt_mem_nhds
    (show (∫ x, ‖f x - g x‖ ∂W) < ε / 3 by linarith))
  filter_upwards [he] with n hn
  let p := (gaussianReal 0 2).real B
  have hp : |p| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ p from measureReal_nonneg)]
    exact measureReal_le_one
  have h1 := set_error hf (hi n) (R.Z n ⁻¹' B)
  have h2 := set_error hf (hi n) univ
  rw [setIntegral_univ, setIntegral_univ] at h2
  have ht1 : (∫ x in R.Z n ⁻¹' B, f x ∂W) = ν.real (R.Z n ⁻¹' B) :=
    Measure.setIntegral_toReal_rnDeriv ac _
  have ht2 : (∫ x, f x ∂W) = ν.real univ := Measure.integral_toReal_rnDeriv ac
  have h3 : (∫ x in R.Z n ⁻¹' B, u n x ∂W) = p * ∫ x, u n x ∂W := R.split n g hB
  rw [ht1, h3] at h1
  rw [ht2] at h2
  rw [Real.dist_eq]
  refine (abs_sub_le _ (p * ∫ x, u n x ∂W) _).trans_lt ?_
  change |ν.real _ - p * _| + |p * _ - p * ν.real univ| < ε
  rw [← mul_sub, abs_mul, abs_sub_comm (∫ x, u n x ∂W)]
  have h4 := mul_le_of_le_one_left (abs_nonneg (ν.real univ - ∫ x, u n x ∂W)) hp
  linarith

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace E] [TopologicalSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace F] [TopologicalSpace F] [SecondCountableTopology F] [BorelSpace F]

theorem rectangles {p : ℕ → ProbabilityMeasure (E × F)} {q : ProbabilityMeasure (E × F)}
    (h : ∀ (A : Set E) (B : Set F), IsOpen A → IsOpen B →
      Tendsto (fun n => (p n : Measure (E × F)).real (A ×ˢ B))
        atTop (𝓝 ((q : Measure (E × F)).real (A ×ˢ B)))) :
    Tendsto p atTop (𝓝 q) := by
  have he : IsPiSystem {A : Set E | IsOpen A} := fun _ h _ k _ => IsOpen.inter h k
  have hf : IsPiSystem {B : Set F | IsOpen B} := fun _ h _ k _ => IsOpen.inter h k
  apply (he.prod hf).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact (show IsOpen A from hA).measurableSet.prod (show IsOpen B from hB).measurableSet
  · rintro U hU ⟨x, y⟩ hx
    obtain ⟨A, B, hA, hx', hB, hy, hsub⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hx)
    exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, (hA.prod hB).mem_nhds ⟨hx', hy⟩, hsub⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    simpa using h A B hA hB

/-- Eventual equality can start at a random index. -/
theorem replace_event {s t : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n))
    (ht : ∀ n, MeasurableSet (t n))
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (ω ∈ s n ↔ ω ∈ t n))
    {b : ℝ} (h : Tendsto (fun n => μ.real (t n)) atTop (𝓝 b)) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 b) := by
  let u := fun n => (s n).indicator (1 : Ω → ℝ)
  let v := fun n => (t n).indicator (1 : Ω → ℝ)
  have hu (n) : Integrable (u n) μ := (integrable_const (1 : ℝ)).indicator (hs n)
  have hv (n) : Integrable (v n) μ := (integrable_const (1 : ℝ)).indicator (ht n)
  have tr : Tendsto (fun n => ∫ ω, (u n - v n) ω ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun n => ((hu n).sub (hv n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all μ fun ω => ?_) ?_
    · by_cases a : ω ∈ s n <;> by_cases c : ω ∈ t n <;> norm_num [u, v, a, c]
    · filter_upwards [he] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      by_cases a : ω ∈ t n <;> simp [u, v, hn, a]
  simp only [integral_zero] at tr
  have tg := tr.add h
  rw [zero_add] at tg
  refine tg.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.sub_apply, integral_sub (hu n) (hv n)]
  simp [u, v, integral_indicator_one (hs n), integral_indicator_one (ht n)]

def lawOf {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (m : Measure U) [IsProbabilityMeasure m] {f : U → V} (hf : Measurable f) :
    ProbabilityMeasure V := ⟨m.map f, Measure.isProbabilityMeasure_map hf.aemeasurable⟩

def independent (m : Measure Ω) [IsProbabilityMeasure m] {L : Ω → E} {ψ : ℝ → F}
    (hL : Measurable L) (hψ : Measurable ψ) : ProbabilityMeasure (E × F) :=
  ⟨((lawOf m hL : Measure E).prod (lawOf (gaussianReal 0 2) hψ : Measure F)),
    by infer_instance⟩

/-- Joint weak convergence to the product law. L may contain much more
information than the ray and need not be independent of it. -/
theorem Reference.joint (R : Reference W) [W.WeaklyRegular]
    {L : Ω → E} {ray : Ω → X} {ψ : ℝ → F} {H : ℕ → Ω → F}
    (hL : Measurable L) (hr : Measurable ray) (hψ : Measurable ψ)
    (hH : ∀ n, Measurable (H n)) (ac : μ.map ray ≪ W)
    (agree : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, H n ω = ψ (R.Z n (ray ω))) :
    Tendsto (fun n => lawOf μ (hL.prodMk (hH n))) atTop
      (𝓝 (independent μ hL hψ)) := by
  apply rectangles
  intro A B hA hB
  let s := L ⁻¹' A
  let T := ψ ⁻¹' B
  have hs : MeasurableSet s := hL hA.measurableSet
  have ht : MeasurableSet T := hψ hB.measurableSet
  have ac' : (μ.restrict s).map ray ≪ W :=
    (Measure.absolutelyContinuous_of_le
      (Measure.map_mono Measure.restrict_le_self hr)).trans ac
  have q := R.mix ac' ht
  simp only [map_measureReal_apply hr ((R.mz _) ht),
    map_measureReal_apply hr MeasurableSet.univ, preimage_univ,
    measureReal_restrict_apply_univ, measureReal_restrict_apply (hr ((R.mz _) ht))] at q
  change Tendsto (fun n => (μ.map (fun ω => (L ω, H n ω))).real (A ×ˢ B)) atTop
    (𝓝 (((μ.map L).prod ((gaussianReal 0 2).map ψ)).real (A ×ˢ B)))
  rw [measureReal_prod_prod, map_measureReal_apply hL hA.measurableSet,
    map_measureReal_apply hψ hB.measurableSet, mul_comm]
  have hprod := hA.measurableSet.prod hB.measurableSet
  simp_rw [fun n => map_measureReal_apply (μ := μ) (hL.prodMk (hH n)) hprod]
  refine replace_event (fun n => (hL.prodMk (hH n)) hprod)
    (fun n => (hr ((R.mz n) ht)).inter hs) ?_ q
  filter_upwards [agree] with ω hω
  filter_upwards [hω] with n hn
  simp only [mem_preimage, mem_prod, mem_inter_iff, s, T, hn, and_comm]

variable {I : Type*} [TopologicalSpace I]
    [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)] [SecondCountableTopology C(I, ℝ)]

/-- The two extremal endpoint increments bracket every increment on I and
the reference increment b. Local constancy of the extremal difference
profile gives the eventual equality at the last line of the hypotheses. -/
theorem common_correction (R : Reference W) [W.WeaklyRegular] (a : ℝ)
    {L : Ω → E} {ray : Ω → X} {H : ℕ → Ω → C(I, ℝ)}
    (hL : Measurable L) (hr : Measurable ray) (hH : ∀ n, Measurable (H n))
    (ac : μ.map ray ≪ W)
    (profile : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ (d : C(I, ℝ)) (ℓ u b : ℝ),
      (∀ t, H n ω t = clip a (scale n * d t)) ∧
      R.Z n (ray ω) = scale n * b ∧
      (∀ t, ℓ ≤ d t ∧ d t ≤ u) ∧ (ℓ ≤ b ∧ b ≤ u) ∧ u = ℓ) :
    Tendsto (fun n => lawOf μ (hL.prodMk (hH n))) atTop
      (𝓝 (independent μ hL (continuous_common I a).measurable)) := by
  refine R.joint hL hr _ hH ac ?_
  filter_upwards [profile] with ω hω
  filter_upwards [hω] with n hn
  obtain ⟨d, ℓ, u, b, hc, hb, hd, hb', he⟩ := hn
  rw [hb]
  exact flatten hd hb' he hc

/-- Actual sheet formulation. The quadrangle inequality enters as
monotonicity of source increments. Local constancy is only needed for the
two outer targets. The observation map can parametrize any compact interval. -/
theorem sheet_limit (R : Reference W) [W.WeaklyRegular] (a : ℝ)
    {L : Ω → E} {ray : Ω → X} {H : ℕ → Ω → C(I, ℝ)}
    (hL : Measurable L) (hr : Measurable ray) (hH : ∀ n, Measurable (H n))
    (ac : μ.map ray ≪ W) (S : Ω → ℝ → ℝ → ℝ)
    (y : I → ℝ) {k : ℝ} (hk : 0 < k) (hy : ∀ i, y i ∈ Icc (-k) k)
    (hs : ∀ᵐ ω ∂μ,
      (∀ x : ℝ, 0 < x → Monotone (fun v => S ω x v - S ω 0 v)) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), S ω x k - S ω x (-k) = S ω 0 k - S ω 0 (-k)) ∧
      ∀ n : ℕ, let x := ((n : ℝ) + 1)⁻¹
           R.Z n (ray ω) = scale n * (S ω x 0 - S ω 0 0) ∧
           ∀ i, H n ω i = clip a (scale n * (S ω x (y i) - S ω 0 (y i)))) :
    Tendsto (fun n => lawOf μ (hL.prodMk (hH n))) atTop
      (𝓝 (independent μ hL (continuous_common I a).measurable)) := by
  refine R.joint hL hr _ hH ac ?_
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  filter_upwards [hs] with ω hω
  filter_upwards [ht.eventually hω.2.1] with n hn
  let x := ((n : ℝ) + 1)⁻¹
  have hmon := hω.1 x (by dsimp [x]; positivity)
  have hz := hmon (show -k ≤ 0 by linarith)
  have hz' := hmon hk.le
  have hf : S ω x k - S ω x (-k) = S ω 0 k - S ω 0 (-k) := hn
  ext i
  have h1 := hmon (hy i).1
  have h2 := hmon (hy i).2
  have he : S ω x (y i) - S ω 0 (y i) = S ω x 0 - S ω 0 0 := by
    change S ω x (-k) - S ω 0 (-k) ≤ S ω x 0 - S ω 0 0 at hz
    change S ω x 0 - S ω 0 0 ≤ S ω x k - S ω 0 k at hz'
    change S ω x (-k) - S ω 0 (-k) ≤ S ω x (y i) - S ω 0 (y i) at h1
    change S ω x (y i) - S ω 0 (y i) ≤ S ω x k - S ω 0 k at h2
    linarith
  have hh := hω.2.2 n
  change R.Z n (ray ω) = scale n * (S ω x 0 - S ω 0 0) ∧
    ∀ j, H n ω j = clip a (scale n * (S ω x (y j) - S ω 0 (y j))) at hh
  rw [hh.2 i, he, hh.1]
  rfl

/-- A uniform simultaneous conclusion from iterated convergence alone.
Every diverging choice below the same cutoff works, including nonmonotone
choices. The cutoff is existential and gives no power rate. -/
theorem slow_window {Y : Type*} [TopologicalSpace Y] {z : Y} [(𝓝 z).IsCountablyGenerated]
    {u : ℕ → ℕ → Y} {v : ℕ → Y}
    (fixed : ∀ m, Tendsto (fun n => u n m) atTop (𝓝 (v m)))
    (outer : Tendsto v atTop (𝓝 z)) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ᶠ n in atTop, m n ≤ R n) →
      Tendsto (fun n => u n (m n)) atTop (𝓝 z) := by
  classical
  obtain ⟨b, hb⟩ := (𝓝 z).exists_antitone_basis
  have ht : ∀ m j : ℕ, ∃ N : ℕ, ∀ n ≥ N, v m ∈ interior (b j) → u n m ∈ b j := by
    intro m j
    by_cases h : v m ∈ interior (b j)
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((fixed m).eventually (mem_interior_iff_mem_nhds.mp h))
      exact ⟨N, fun n hn _ => hN n hn⟩
    exact ⟨0, fun _ _ h' => (h h').elim⟩
  choose T hT using ht
  let gate := fun m => (Finset.range (m + 1)).sup (T m)
  let P := fun n M : ℕ => ∀ m ≤ M, gate m ≤ n
  let R := fun n => Nat.findGreatest (P n) n
  have hg : ∀ M, ∀ᶠ n in atTop, P n M := by
    intro M
    filter_upwards [eventually_ge_atTop ((Finset.range (M + 1)).sup gate)] with n hn
    intro m hm
    exact (Finset.le_sup (f := gate) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans hn
  refine ⟨R, tendsto_atTop.2 ?_, ?_⟩
  · intro M
    filter_upwards [eventually_ge_atTop M, hg M] with n hn hp
    exact Nat.le_findGreatest hn hp
  intro m hm hw
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨j, hj⟩ := hb.mem_iff.mp hU
  have hi : ∀ᶠ n in atTop, v (m n) ∈ interior (b j) :=
    (outer.comp hm).eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (hb.mem j)))
  filter_upwards [hm.eventually (eventually_ge_atTop j), hw, hi, hg 0] with n hn hw' hi' hz
  have hg' : gate (m n) ≤ n := Nat.findGreatest_spec (Nat.zero_le n) hz _ hw'
  apply hj
  apply hT _ _ _ _ hi'
  exact (Finset.le_sup (f := T (m n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans hg'

/-- Source profiles are paired in the same environment. -/
def difference (m : ℕ) (p : E × C(I, ℝ) × C(I, ℝ)) : E × C(I, ℝ) :=
  (p.1, scale m • (p.2.1 - p.2.2))

theorem difference_cont (m : ℕ) :
    Continuous (difference (E := E) (I := I) m) := by
  unfold difference
  fun_prop

theorem two_source_formula (m : ℕ) (a x y : ℝ) :
    scale m * (max x (y - a / scale m) - x) = clip a (scale m * (y - x)) := by
  have h : 0 < scale m := Real.sqrt_pos.mpr (by positivity)
  unfold clip
  have h1 : scale m * (y - a / scale m - x) = scale m * (y - x) - a := by
    field_simp
    <;> ring
  rcases le_total x (y - a / scale m) with hy|hy
  · rw [max_eq_right hy, h1, max_eq_right (by nlinarith : 0 ≤ scale m * (y - x) - a)]
  · rw [max_eq_left hy, sub_self, mul_zero, max_eq_left (by nlinarith : scale m * (y - x) - a ≤ 0)]

def corrected (m : ℕ) (P : ProbabilityMeasure (E × C(I, ℝ) × C(I, ℝ))) :
    ProbabilityMeasure (E × C(I, ℝ)) :=
  P.map (difference_cont m).measurable.aemeasurable

/-- Pass the joint finite-source convergence through subtraction for
each fixed m. Apply this with outer supplied by sheet_limit. -/
theorem finite_to_slow
    {P : ℕ → ℕ → ProbabilityMeasure (E × C(I, ℝ) × C(I, ℝ))}
    {U : ℕ → ProbabilityMeasure (E × C(I, ℝ) × C(I, ℝ))}
    {target : ProbabilityMeasure (E × C(I, ℝ))} [(𝓝 target).IsCountablyGenerated]
    (fixed : ∀ m, Tendsto (fun n => P n m) atTop (𝓝 (U m)))
    (outer : Tendsto (fun m => corrected m (U m)) atTop (𝓝 target)) :
    (∀ m, Tendsto (fun n => corrected m (P n m)) atTop (𝓝 (corrected m (U m)))) ∧
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ᶠ n in atTop, m n ≤ R n) →
      Tendsto (fun n => corrected (m n) (P n (m n))) atTop (𝓝 target) := by
  have ct (m : ℕ) : Tendsto (fun n => corrected m (P n m)) atTop (𝓝 (corrected m (U m))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (fixed m) (difference_cont m)
  exact ⟨ct, slow_window (u := fun n m => corrected m (P n m)) ct outer⟩

end RiemannResearch.Analysis.PrimeAiryCorrection
