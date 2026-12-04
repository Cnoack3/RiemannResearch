import RiemannResearch.Analysis.ThreeBlockParabolicConfinement
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact

/-!
# Boxed optimization and removal of the interface box

This reconstruction uses the unequal-duration common-clock note and the
parabolic convention of Dauvergne, Ortmann and Virág, *The directed landscape*,
arXiv:1812.00309. The coupling estimate is the bounded-Lipschitz argument
for the approximation theorem in Billingsley, *Convergence of Probability
Measures*, 2nd edition, Theorem 3.2. Joint convergence of native slab fields
and value confinement are hypotheses in the law-transfer criterion.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.Localization

/-- A continuous score on a nonempty compact set of interfaces has a maximizer. -/
theorem exists_box_optimizer {I : Type*} [TopologicalSpace I] {D : Set I}
    (hD : IsCompact D) (hn : D.Nonempty) {f : I → ℝ} (hf : ContinuousOn f D) :
    ∃ q ∈ D, IsGreatest (f '' D) (f q) := by
  obtain ⟨q, hq, hmax⟩ := hD.exists_isMaxOn hn hf
  refine ⟨q, hq, ⟨⟨q, hq, rfl⟩, ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hmax hp

/-- Changing each slab score by at most its own error changes the attained
maximum by at most the sum, uniformly for any choice of interface set. -/
theorem boxField_stability {I : Type*} (D : Set I)
    (a b c a' b' c' : I → ℝ) {u v ea eb ec : ℝ}
    (hu : IsGreatest ((fun i => a i + b i + c i) '' D) u)
    (hv : IsGreatest ((fun i => a' i + b' i + c' i) '' D) v)
    (ha : ∀ i ∈ D, |a i - a' i| ≤ ea) (hb : ∀ i ∈ D, |b i - b' i| ≤ eb)
    (hc : ∀ i ∈ D, |c i - c' i| ≤ ec) : |u - v| ≤ ea + eb + ec := by
  obtain ⟨i, hi, he⟩ := hu.1
  obtain ⟨j, hj, he'⟩ := hv.1
  have huj := hu.2 (show a j + b j + c j ∈ _ from ⟨j, hj, rfl⟩)
  have hvi := hv.2 (show a' i + b' i + c' i ∈ _ from ⟨i, hi, rfl⟩)
  change a i + b i + c i = u at he
  change a' j + b' j + c' j = v at he'
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (ha j hj)).1, (abs_le.mp (hb j hj)).1, (abs_le.mp (hc j hj)).1]
  · linarith [(abs_le.mp (ha i hi)).2, (abs_le.mp (hb i hi)).2, (abs_le.mp (hc i hi)).2]

/-- All switches in a bounded set become physically admissible as their
edge-to-clock scale tends to zero. The middle duration separates the switches. -/
theorem eventually_admissible_box {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l (𝓝 0)) {a b c B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ i in l, ∀ x u v y : ℝ, |x| ≤ B → |u| ≤ B → |v| ≤ B → |y| ≤ B →
      t i * x ≤ a + t i * u ∧ a + t i * u ≤ a + b + t i * v ∧
        a + b + t i * v ≤ a + b + c + t i * y := by
  have hzero : Tendsto (fun i => |t i| * B + |t i| * B) l (𝓝 0) := by
    simpa using (ht.abs.mul_const B).add (ht.abs.mul_const B)
  filter_upwards [hzero.eventually_lt_const ha, hzero.eventually_lt_const hb,
    hzero.eventually_lt_const hc] with i h₁ h₂ h₃
  have hcoord {z : ℝ} (hz : |z| ≤ B) : |t i * z| ≤ |t i| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  intro x u v y hx hu hv hy
  obtain ⟨xl, xu⟩ := abs_le.mp (hcoord hx)
  obtain ⟨ul, uu⟩ := abs_le.mp (hcoord hu)
  obtain ⟨vl, vu⟩ := abs_le.mp (hcoord hv)
  obtain ⟨yl, yu⟩ := abs_le.mp (hcoord hy)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Joint evaluations on sample parameters, outer endpoints and interfaces
induce a continuous map into the space of optimized endpoint fields. -/
def boxMap {J K I : Type*} [TopologicalSpace J] [TopologicalSpace K]
    [TopologicalSpace I] (D : Set I) (hD : IsCompact D)
    (score : C((J × K) × I, ℝ)) : C(J, C(K, ℝ)) :=
  (⟨fun z => sSup ((fun q => score (z, q)) '' D),
    hD.continuous_sSup score.continuous⟩ : C(J × K, ℝ)).curry

/-- The optimized field law on a fixed compact interface set follows from
joint convergence of the input slabs via their continuous total score. -/
theorem fixedBox_joint_transfer {J K I ι : Type*} [PseudoMetricSpace J]
    [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
    [MetricSpace K] [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    [SecondCountableTopology C(K, ℝ)] [TopologicalSpace I]
    (D : Set I) (hD : IsCompact D) (score : C((J × K) × I, ℝ))
    (μ : ι → ProbabilityMeasure J) (ν : ProbabilityMeasure J) {l : Filter ι}
    (h : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun i => (μ i).map (boxMap D hD score).continuous.measurable.aemeasurable)
      l (𝓝 (ν.map (boxMap D hD score).continuous.measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h (boxMap D hD score).continuous

/-- For bounded endpoints, the exterior of an unshifted interface box pays
at least the square of the distance to the endpoint range divided by the
larger outer duration. -/
theorem outside_penalty {a b c M R x y u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hMR : M ≤ R)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hout : R ≤ |u| ∨ R ≤ |v|) :
    (R - M) ^ 2 / max a c ≤ ParabolicConfinement.action a b c x y u v := by
  have hs {z p d : ℝ} (hz : R ≤ |z|) (hp : |p| ≤ M) (hd : 0 < d) (hle : d ≤ max a c) :
      (R - M) ^ 2 / max a c ≤ (z - p) ^ 2 / d := by
    have htri := abs_add_le (z - p) p
    rw [sub_add_cancel] at htri
    have hab : R - M ≤ |z - p| := by linarith
    have hsquare := pow_le_pow_left₀ (sub_nonneg.mpr hMR) hab 2
    rw [sq_abs] at hsquare
    exact (div_le_div_of_nonneg_right hsquare (hd.le.trans hle)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hd hle)
  unfold ParabolicConfinement.action
  rcases hout with h | h
  · linarith [hs h hx ha (le_max_left a c),
      div_nonneg (sq_nonneg (v - u)) hb.le, div_nonneg (sq_nonneg (y - v)) hc.le]
  · have hlast := hs h hy hc (le_max_right a c)
    rw [show (v - y) ^ 2 = (y - v) ^ 2 by ring] at hlast
    linarith [div_nonneg (sq_nonneg (u - x)) ha.le, div_nonneg (sq_nonneg (v - u)) hb.le]

/-- Once an exterior bound loses to some feasible boxed path, the attained
boxed value is also attained and maximal on the full domain. -/
theorem confined_maximum {I : Type*} (D box : Set I) (score : I → ℝ)
    (anchor : I) (ha : anchor ∈ D ∩ box) {v : ℝ}
    (hv : IsGreatest (score '' (D ∩ box)) v)
    (hext : ∀ z ∈ D, z ∉ box → score z ≤ score anchor) :
    IsGreatest (score '' D) v := by
  obtain ⟨p, hp, he⟩ := hv.1
  refine ⟨⟨p, hp.1, he⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_cases h : q ∈ box
  · exact hv.2 ⟨q, ⟨hq, h⟩, rfl⟩
  · exact (hext q hq h).trans (hv.2 ⟨anchor, ha, rfl⟩)

variable {E : Type*} [PseudoMetricSpace E]

/-- A coupling pays the Lipschitz cost on the good event and only the test
oscillation on its complement. -/
theorem coupling_test_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → E) (f : E → ℝ) {L : NNReal} {δ M : ℝ}
    (hf : LipschitzWith L f) (hM : ∀ x y, dist (f x) (f y) ≤ M)
    (hδ : 0 ≤ δ) (hbad : MeasurableSet {ω | δ < dist (X ω) (Y ω)})
    (hi : Integrable (fun ω => f (X ω)) μ) (hj : Integrable (fun ω => f (Y ω)) μ) :
    |(∫ ω, f (X ω) ∂μ) - ∫ ω, f (Y ω) ∂μ| ≤
      (L : ℝ) * δ + M * μ.real {ω | δ < dist (X ω) (Y ω)} := by
  classical
  let B := {ω | δ < dist (X ω) (Y ω)}
  have hc := integrable_const (μ := μ) ((L : ℝ) * δ)
  have hb := (integrable_const (μ := μ) M).indicator hbad
  have hbound (ω : Ω) : |f (X ω) - f (Y ω)| ≤
      (L : ℝ) * δ + B.indicator (fun _ => M) ω := by
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h]
      have hm := hM (X ω) (Y ω)
      rw [Real.dist_eq] at hm
      linarith [mul_nonneg L.coe_nonneg hδ]
    · rw [indicator_of_notMem h, add_zero]
      have hd : dist (X ω) (Y ω) ≤ δ := le_of_not_gt h
      have hf' := hf.dist_le_mul (X ω) (Y ω)
      rw [Real.dist_eq] at hf'
      exact hf'.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  rw [← integral_sub hi hj]
  calc
    _ ≤ ∫ ω, |f (X ω) - f (Y ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((L : ℝ) * δ + B.indicator (fun _ => M) ω) ∂μ :=
      integral_mono (hi.sub hj).abs (hc.add hb) hbound
    _ = _ := by
      rw [integral_add hc hb, integral_indicator_const M hbad, integral_const]
      simp [mul_comm]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Weak convergence after removing a box. For each bounded Lipschitz test
and accuracy, first choose one radius controlling both truncation errors.
The boxed laws then converge with that radius fixed. -/
theorem unrestricted_law_of_confinement {ι r : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (native : ι → ProbabilityMeasure E) (target : ProbabilityMeasure E)
    (boxed : r → ι → ProbabilityMeasure E) (boxTarget : r → ProbabilityMeasure E)
    (hfixed : ∀ R, Tendsto (boxed R) l (𝓝 (boxTarget R)))
    (hconf : ∀ f : E → ℝ, (∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) →
      (∃ L, LipschitzWith L f) → ∀ ε > 0, ∃ R,
        |(∫ x, f x ∂(boxTarget R)) - ∫ x, f x ∂target| ≤ ε ∧
        ∀ᶠ i in l, |(∫ x, f x ∂(native i)) - ∫ x, f x ∂(boxed R i)| ≤ ε) :
    Tendsto native l (𝓝 target) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hr, hn⟩ := hconf f hb hl (ε / 3) (by positivity)
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp (hfixed R) f hb hl
  have hm := Metric.tendsto_nhds.mp hi (ε / 3) (by positivity)
  filter_upwards [hn, hm] with i h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  have h₃ := (abs_le.mp hr)
  have h₄ := (abs_le.mp h₁)
  have h₅ := (abs_lt.mp h₂)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A coupling of the two laws exceeds the distance threshold with probability
at most the stated tolerance. -/
def hasCloseCoupling (μ ν : ProbabilityMeasure E) (δ η : ℝ) : Prop :=
  ∃ Q : ProbabilityMeasure (E × E),
    Q.map measurable_fst.aemeasurable = μ ∧ Q.map measurable_snd.aemeasurable = ν ∧
      (Q : Measure (E × E)).real {p | δ < dist p.1 p.2} ≤ η

private theorem coupled_test {μ ν : ProbabilityMeasure E} {t : ℝ}
    (h : hasCloseCoupling μ ν t t) (ht : 0 ≤ t) (e : E) (f : E → ℝ)
    {L : NNReal} (hf : LipschitzWith L f) {M : ℝ} (hm : ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ((L : ℝ) + M) * t := by
  obtain ⟨Q, hfst, hsnd, hmass⟩ := h
  have hmpos : 0 ≤ M := by simpa using hm e e
  have hi (p : E × E → E) (hp : Continuous p) :
      Integrable (fun z => f (p z)) (Q : Measure (E × E)) := by
    apply (integrable_const (μ := (Q : Measure (E × E))) (|f e| + M)).mono'
      (hf.continuous.comp hp).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    have hb := hm (p z) e
    rw [Real.dist_eq] at hb
    change |f (p z)| ≤ |f e| + M
    calc
      |f (p z)| = |f (p z) - f e + f e| := by rw [sub_add_cancel]
      _ ≤ |f (p z) - f e| + |f e| := abs_add_le _ _
      _ ≤ |f e| + M := by linarith
  rw [← hfst, ← hsnd]
  change |(∫ x, f x ∂Measure.map Prod.fst (Q : Measure (E × E))) -
    ∫ x, f x ∂Measure.map Prod.snd (Q : Measure (E × E))| ≤ _
  rw [integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hf.continuous.aestronglyMeasurable]
  have hbad : MeasurableSet {p : E × E | t < dist p.1 p.2} :=
    measurableSet_lt measurable_const (continuous_fst.dist continuous_snd).measurable
  have hc := coupling_test_bound (Q : Measure (E × E)) Prod.fst Prod.snd f hf hm ht hbad
    (hi Prod.fst continuous_fst) (hi Prod.snd continuous_snd)
  linarith [mul_le_mul_of_nonneg_left hmass hmpos]

/-- A fixed-radius joint field limit and value confinement on the native
and limiting probability spaces imply the unrestricted weak limit.
Different radii may use different couplings. -/
theorem native_law_of_joint_boxes [Nonempty E] {ι r : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (native : ι → ProbabilityMeasure E) (target : ProbabilityMeasure E)
    (boxed : r → ι → ProbabilityMeasure E) (boxTarget : r → ProbabilityMeasure E)
    (hfixed : ∀ R, Tendsto (boxed R) l (𝓝 (boxTarget R)))
    (hconf : ∀ t > 0, ∃ R, hasCloseCoupling (boxTarget R) target t t ∧
      ∀ᶠ i in l, hasCloseCoupling (native i) (boxed R i) t t) :
    Tendsto native l (𝓝 target) := by
  apply unrestricted_law_of_confinement native target boxed boxTarget hfixed
  intro f hb hl ε hε
  obtain ⟨M, hm⟩ := hb
  obtain ⟨L, hf⟩ := hl
  let e : E := Classical.choice ‹Nonempty E›
  have hmpos : 0 ≤ M := by simpa using hm e e
  let c := (L : ℝ) + M + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let t := ε / c
  have ht : 0 < t := div_pos hε hc
  have hcost : ((L : ℝ) + M) * t ≤ ε := by
    have he : t * c = ε := div_mul_cancel₀ _ hc.ne'
    dsimp [c] at he
    nlinarith only [he, ht]
  obtain ⟨R, hr, hn⟩ := hconf t ht
  refine ⟨R, (coupled_test hr ht.le e f hf hm).trans hcost, ?_⟩
  filter_upwards [hn] with i hi
  exact (coupled_test hi ht.le e f hf hm).trans hcost

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.Localization.native_law_of_joint_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_law_of_joint_boxes

end RiemannResearch.Analysis.PrimePhasePassage.Localization
