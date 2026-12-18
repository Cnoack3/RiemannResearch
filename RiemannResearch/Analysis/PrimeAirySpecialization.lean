import RiemannResearch.Analysis.PrimeAiryShear
import RiemannResearch.Analysis.PrimeAiryBrownian
import RiemannResearch.Analysis.PrimeAiryBoxTails
import RiemannResearch.Analysis.PrimeAiryTransfer
import RiemannResearch.Analysis.PrimeAiryNoise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Combining the KSZ lattice kernel with the common correction

The marginal theorem, composition and Airy law inputs are separate
from the probability arguments here. The comparison is on the original
noise of the lattice field. Coordinates and time indices may be rounded.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis
open PrimeAirySlab PrimeAiryCorrection PrimeAiryWindows PrimeAiryCells PrimeAiryCut PrimeAiryTransfer
local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
local instance : MetricSpace Sheet := metrizableSpaceMetric Sheet
local instance : MetricSpace PrimeAiryBrownian.Trace := metrizableSpaceMetric PrimeAiryBrownian.Trace

def sheetLaw (P : Law) := P.map continuous_unit.measurable.aemeasurable

def sheetAt (r : Rule) (b : Scales) (j : ℕ) (ω : Noise) :=
  restrictUnit (field r b j ω)

theorem sheet_meas (r : Rule) (b : Scales) (j : ℕ) : Measurable (sheetAt r b j) :=
  continuous_unit.measurable.comp (field_meas r b j)

variable {r : Rule} {b : Scales} {e : Environment} {P : Law}

theorem sheet_limit (conv : Tendsto (laws r b e) atTop (𝓝 P))
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) (sheet_meas r b (j n)))
      atTop (𝓝 (sheetLaw P)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (conv.comp grow) continuous_unit
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact map_law (field_meas r b (j n)) continuous_unit.measurable

def pinned (S : Sheet) (k : ℕ) := S (((k : ℝ) + 1)⁻¹,0) - S (0,0)

theorem pin_meas : Measurable pinned :=
  measurable_pi_iff.mpr fun _ =>
    ((continuous_eval_const _).sub (continuous_eval_const _)).measurable

def ray (p : Kernel × Kernel) := pinned (restrictUnit p.2)

theorem ray_meas : Measurable ray :=
  pin_meas.comp (continuous_unit.measurable.comp measurable_snd)

def pairLaw (P : Law) := (P : Measure Kernel).prod (P : Measure Kernel)

instance (P : Law) : IsProbabilityMeasure (pairLaw P) := by unfold pairLaw; infer_instance

theorem pin_ac (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W) :
    (pairLaw P).map ray ≪ PrimeAiryBrownian.W := by
  change ((P : Measure Kernel).prod (P : Measure Kernel)).map
    (pinned ∘ restrictUnit ∘ Prod.snd) ≪ _
  rw [← Measure.map_map pin_meas (continuous_unit.measurable.comp measurable_snd),
    ← Measure.map_map continuous_unit.measurable measurable_snd, measurePreserving_snd.map_eq]
  exact ac

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)]
    [BorelSpace C(I,ℝ)] [SecondCountableTopology C(I,ℝ)]

def proxy (I : Type*) [TopologicalSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)]
    [BorelSpace C(I,ℝ)] (e : Environment) (r : Rule) (b : Scales) (a : ℝ) (n j k : ℕ) :=
  lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk
    ((continuous_common I a).measurable.comp ((signal_cont k 0).measurable.comp (sheet_meas r b j))))

def lifted (I : Type*) [TopologicalSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)]
    [BorelSpace C(I,ℝ)] (P : Law) (a : ℝ) (k : ℕ) :=
  lawOf (pairLaw P) (measurable_fst.prodMk
    ((continuous_common I a).measurable.comp ((PrimeAiryBrownian.mz k).comp ray_meas)))

theorem proxy_limit [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop)
    (small : Tendsto (fun n => N (j n) / N n) atTop (𝓝 0)) (a : ℝ) (k : ℕ) :
    Tendsto (fun n => proxy I e r b a n (j n) k) atTop (𝓝 (lifted I P a k)) := by
  let f (p : Kernel × Sheet) := (p.1,common I a (signal k 0 p.2))
  have hf : Continuous f :=
    continuous_fst.prodMk ((continuous_common I a).comp ((signal_cont k 0).comp continuous_snd))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (unit_limit r b e P conv comp grow small) hf
  have eq : ((P.prod P).map cont_takeUnit.measurable.aemeasurable).map hf.measurable.aemeasurable =
      lifted I P a k := by
    apply Subtype.ext
    exact Measure.map_map hf.measurable cont_takeUnit.measurable
  rw [eq] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact map_law ((field_meas r b n).prodMk (sheet_meas r b (j n))) hf.measurable

theorem lifted_limit {a : ℝ}
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W) :
    Tendsto (lifted I P a) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  refine PrimeAiryBrownian.reference.joint (μ := pairLaw P) measurable_fst ray_meas
    (continuous_common I a).measurable
    (fun k => (continuous_common I a).measurable.comp ((PrimeAiryBrownian.mz k).comp ray_meas))
    (pin_ac ac) ?_
  exact ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl

section Approximation
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The two-limit argument of PrimeAiryCut.simultaneous with a direct
distance bound. This version permits sublinear comparison without
constructing a law on optimizing paths. -/
theorem distance_limit [SecondCountableTopology E] {r : ℕ → ℝ}
    {P : ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {Q : ℕ → ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {q : ℕ → ProbabilityMeasure (E × C(I, ℝ))} {p : ProbabilityMeasure (E × C(I, ℝ))}
    (hz : Tendsto r atTop (𝓝 0))
    (slab : ∀ k, Tendsto (fun n => Q n k) atTop (𝓝 (q k)))
    (outer : Tendsto q atTop (𝓝 p))
    {M : ℕ → Ω → E} {H : ℕ → Ω → C(I,ℝ)} {A : ℕ → ℕ → Ω → C(I,ℝ)}
    (realP : ∀ n, realizes μ (fun ω => (M n ω,H n ω)) (P n))
    (realQ : ∀ n k, realizes μ (fun ω => (M n ω,A n k ω)) (Q n k))
    (cuts : ∀ δ : ℝ, 0 < δ → ∀ j : ℕ, ∃ k ≥ j,
      ∀ᶠ n in atTop, ∃ D : Set Ω, MeasurableSet D ∧ μ.real D ≤ δ ∧
        ∀ ω ∉ D, dist (H n ω) (A n k ω) ≤ δ + 2 * r n * Real.log 2) :
    Tendsto P atTop (𝓝 p) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f ho hl
  obtain ⟨C, hC⟩ := ho
  obtain ⟨K, hK⟩ := hl
  let F : (E × C(I, ℝ)) →ᵇ ℝ :=
    { toFun := f, continuous_toFun := hK.continuous, map_bounded' := ⟨C, hC⟩ }
  let T := fun ν : ProbabilityMeasure (E × C(I, ℝ)) =>
    ∫ y, f y ∂(ν : Measure (E × C(I, ℝ)))
  change Tendsto (fun n => T (P n)) atTop (𝓝 (T p))
  have out : Tendsto (fun k => T (q k)) atTop (𝓝 (T p)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp outer F
  apply Metric.tendsto_nhds.2
  intro ε hε
  let budget : ℝ := 2 * (K : ℝ) + |C| + 1
  have hA : 0 < budget := by unfold budget; positivity
  let δ := (ε / 3) / budget
  have hd : 0 < δ := by unfold δ; positivity
  have scale : (2 * (K : ℝ) + |C| + 1) * δ = ε / 3 := by
    change budget * (ε / 3 / budget) = ε / 3
    field_simp
  have he : 0 < ε / 3 := by positivity
  obtain ⟨j, hj⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 out _ he)
  obtain ⟨k, hk, hcut⟩ := cuts δ hd j
  have inner : Tendsto (fun n => T (Q n k)) atTop (𝓝 (T (q k))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (slab k) F
  have hlog : Tendsto (fun n => 2 * r n * Real.log 2) atTop (𝓝 0) := by
    simpa using (hz.const_mul 2).mul_const (Real.log 2)
  filter_upwards [hcut, hlog.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.1 inner _ he] with n hB hn' hin
  obtain ⟨D, hD, hsmall, hbr⟩ := hB
  have hP := realP n
  have hQ := realQ n k
  have e : dist (T (P n)) (T (Q n k)) ≤ ε / 3 := by
    rw [Real.dist_eq]
    change |(∫ y, F y ∂(P n : Measure (E × C(I, ℝ)))) -
      ∫ y, F y ∂(Q n k : Measure (E × C(I, ℝ)))| ≤ ε / 3
    rw [(hP F).2, (hQ F).2]
    have hclose : ∀ ω ∉ D,
        dist (M n ω, H n ω) (M n ω, A n k ω) ≤ 2 * δ := by
      intro ω hω
      rw [Prod.dist_eq, dist_self]
      exact max_le (by positivity) ((hbr ω hω).trans (by linarith))
    refine (mean_error (f := f) (U := fun ω => (M n ω, H n ω))
      (V := fun ω => (M n ω, A n k ω))
      (hP F).1 (hQ F).1 (fun x y => (hC x y).trans (le_abs_self C))
      hK.dist_le_mul (by positivity) (by positivity : 0 ≤ 2 * δ) D hD hclose).trans ?_
    linarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg C)]
  have h1 := dist_triangle (T (P n)) (T (Q n k)) (T p)
  have h2 := dist_triangle (T (Q n k)) (T (q k)) (T p)
  linarith [hj k hk]
end Approximation

def Safe (r : Rule) (b : Scales) (γ d K : ℝ) (S : ℕ → Step) (J : ℕ) (ω : Noise) :=
  ∀ a < J, ∀ i z j : ℤ, let s := S a
    s.ok b i z j → |s.z b s.T j| ≤ radius K a + 1 → s.R * radius K a ≤ |s.z b s.H z| →
    d * s.t * radius K a ^ 2 ≤
      γ * (raw r ω 0 i s.T j - raw r ω 0 i s.H z - raw r ω s.H z s.T j)

/-- The remaining comparison is deterministic. The exceptional set of
marks can have measure zero, independent of any localization error. -/
def Compare (D : LAT11 r e b) (γ a K u : ℝ) (j k : ℕ) (p : ℝ × ℝ)
    (H : Noise → C(I,ℝ)) : Prop :=
  ∃ (S : ℕ → Step) (J : ℕ), (∀ i < J, 2 * (S i).t ^ 3 ≤ (S (i + 1)).t ^ 3) ∧
    b.β * (K ^ 3 / (S 0).t) < D.η ∧
    ∀ᵐ ω ∂(e.law : Measure Noise), Safe r b γ (D.c γ / 6400) K S J ω →
      dist (H ω) (common I a (signal k 0 (sheetAt r b j ω))) ≤
        ‖deviation K k (p,sheetAt r b j ω)‖ + 2 * u * Real.log 2

theorem from_comparison [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    (D : LAT11 r e b) {γ : ℝ} (hg : 0 < γ)
    (ord : ∀ᵐ S ∂(sheetLaw P : Measure Sheet), Ordered S)
    (shift : ∀ K : ℝ, 0 ≤ K → MeasurePreserving (shear (2 * K))
      (sheetLaw P : Measure Sheet) (sheetLaw P : Measure Sheet))
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W)
    {j : ℕ → ℕ → ℕ} (grow : ∀ k, Tendsto (fun n => j n k) atTop atTop)
    (small : ∀ k, Tendsto (fun n => N (j n k) / N n) atTop (𝓝 0))
    {p : ℕ → ℕ → ℝ × ℝ} (hp : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (parameters k)))
    {u : ℕ → ℝ} (hz : Tendsto u atTop (𝓝 0))
    {a minK : ℝ} {H : ℕ → Noise → C(I,ℝ)} (hH : ∀ n, Measurable (H n))
    (localize : ∀ K ≥ minK, Wide (D.C γ) (D.c γ) K → ∀ k, ∀ᶠ n in atTop,
       Compare D γ a K (u n) (j n k) k (p n k) (H n)) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk (hH n))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  let μ := (e.law : Measure Noise)
  let U := fun n k => sheetAt r b (j n k)
  have hu : ∀ n k, Measurable (U n k) := fun n k => sheet_meas r b (j n k)
  refine distance_limit (μ := μ) (M := field r b) (H := H)
    (A := fun n k ω => common I a (signal k 0 (U n k ω)))
    hz (fun k => proxy_limit conv comp (grow k) (small k) a k) (lifted_limit ac)
    (fun n => realizes_law ((field_meas r b n).prodMk (hH n)))
    (fun n k => realizes_law ((field_meas r b n).prodMk
      ((continuous_common I a).measurable.comp ((signal_cont k 0).measurable.comp (hu n k))))) ?_
  intro δ hd l
  obtain ⟨K,hK,hw,budget⟩ := pick_window (C := D.C γ) (D.posc hg) hd minK
  have hk : 0 ≤ K := by linarith [hw.1.1]
  have osc := oscillation_small (μ := μ) hu
    (fun k => sheet_limit conv (grow k)) hp hk (shift K hk) ord hd
  obtain ⟨k,hkl,ho⟩ := ((eventually_ge_atTop l).and osc).exists
  refine ⟨k,hkl,?_⟩
  filter_upwards [ho,localize K hK hw k] with n ho hl
  obtain ⟨S,J,dbl,big,compare⟩ := hl
  obtain ⟨F,hF,hsmall,clean⟩ := uniform_height D hg S hw.1 dbl big
  obtain ⟨Z,hZ,hm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp compare)
  let G := {ω | δ ≤ ‖deviation K k (p n k,U n k ω)‖}
  have hmG : MeasurableSet G :=
    measurableSet_le measurable_const ((deviation_cont K k).measurable.comp
      (measurable_const.prodMk (hu n k))).norm
  refine ⟨F ∪ G ∪ Z,(hF.union hmG).union hm,?_,?_⟩
  · have hzero' : μ.real Z = 0 := by simp [measureReal_def,μ,hzero]
    have hF' : μ.real F ≤ δ / 2 := hsmall.trans budget
    have hG' : μ.real G < δ / 2 := ho
    refine (measureReal_union_le _ _).trans ?_
    linarith [measureReal_union_le (μ := μ) F G]
  intro ω hω
  obtain ⟨hfg,hz'⟩ := not_or.mp hω
  obtain ⟨hf,hg'⟩ := not_or.mp hfg
  have good : Safe r b γ (D.c γ / 6400) K S J ω →
      dist (H n ω) (common I a (signal k 0 (U n k ω))) ≤
        ‖deviation K k (p n k,U n k ω)‖ + 2 * u n * Real.log 2 := by
    by_contra h
    exact hz' (hZ h)
  have hc := good (clean ω hf)
  have lt : ‖deviation K k (p n k,U n k ω)‖ < δ := lt_of_not_ge hg'
  linarith

end RiemannResearch.Analysis.PrimeAiryLattice
