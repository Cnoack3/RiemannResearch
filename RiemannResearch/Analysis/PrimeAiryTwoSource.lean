import RiemannResearch.Analysis.PrimeAiryPropagation
import RiemannResearch.Analysis.PrimeAirySpecialization
import RiemannResearch.Analysis.PrimeAiryBrownian
import RiemannResearch.Analysis.PrimeAiryShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two sources in one lattice environment

KPZ_Simultaneous_Scaling, pp. 1-5. The two-source input uses the
specialization to two eligible sources of KSZ.Model.FiniteSources.height_error
in the AI-generated lattice development prompted by Kołodziejek, Sorensen
and Zeng, revision 73720f858a73670f0093dbc481926fa3c3893da9,
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models
Both that estimate and the single-source local evaluations are inputs.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis
open PrimeAiryCorrection PrimeAiryWindows

local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
local instance : MetricSpace Sheet := metrizableSpaceMetric Sheet
local instance : MetricSpace PrimeAiryBrownian.Trace :=
  metrizableSpaceMetric PrimeAiryBrownian.Trace

def layer (n : ℕ) : ℤ := ↑(n+1 : ℕ)
theorem layer_real (n : ℕ) : (layer n : ℝ) = N n := by simp [layer,N]

variable {r : Rule} {b : Scales} {γ : ℝ} {ω : Noise}

theorem space_pos (b : Scales) (n : ℕ) : 0 < space b n := by
  have h := b.hb
  unfold space N
  positivity

theorem grid_score (_hg : 0 < γ) {j : ℕ} {i z : ℤ} (h : Feasible 0 i (layer j) z) :
    γ * vertical b j * sheetAt r b j ω ((i : ℝ) / space b j,coord b (layer j) z) =
      logScore r b γ ω 0 i (layer j) z := by
  have hs := space_pos b j
  have hv : 0 < vertical b j := by have ha := b.ha; unfold vertical N; positivity
  have et : station b j (layer j) (coord b (layer j) z) = z := by
    unfold station coord movingPos
    rw [layer_real]
    change b.v * N j + space b j * (((z : ℝ) - b.v * N j) / space b j) = _
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  have ei : station b j 0 ((i : ℝ) / space b j) = i := by
    simp [station,mul_div_cancel₀ _ hs.ne']
  unfold sheetAt
  rw [unit_grid,ei,lin_at]
  change γ * vertical b j * lin (fun l => grid r b j ω 0 i (layer j) l)
    (station b j (layer j) (coord b (layer j) z)) = _
  rw [et,lin_at]
  unfold Feasible at h
  unfold grid logScore raw
  rw [if_pos h]
  field_simp

def argsAt (b : Scales) (γ u : ℝ) (j : ℕ) (d : ℤ) :=
  ((d : ℝ) / space b j,u * (γ * vertical b j))

def errAt (r : Rule) (b : Scales) (γ u K : ℝ) (j k : ℕ) (d : ℤ) (ω : Noise) :=
  ‖deviation K k (argsAt b γ u j d,sheetAt r b j ω)‖

theorem at_cut (hg : 0 < γ) {j k : ℕ} {d z : ℤ} {u K : ℝ}
    (h : |coord b (layer j) z| < K)
    (h₀ : Feasible 0 0 (layer j) z) (h₁ : Feasible 0 d (layer j) z) :
    |u * (logScore r b γ ω 0 d (layer j) z - logScore r b γ ω 0 0 (layer j) z) -
      signal k 0 (sheetAt r b j ω)| ≤ errAt r b γ u K j k d ω := by
  let y : Icc (-K) K := ⟨coord b (layer j) z,abs_le.mp h.le⟩
  have h1 := (deviation K k (argsAt b γ u j d,sheetAt r b j ω)).norm_coe_le_norm y
  rw [Real.norm_eq_abs] at h1
  rw [← grid_score hg h₀,← grid_score hg h₁,Int.cast_zero,zero_div,← mul_sub,← mul_assoc]
  exact h1

def PairBound (X Y U a u : ℝ) :=
  max X (Y - a / u) ≤ U ∧ U ≤ max X (Y - a / u) + Real.log 2

theorem pair_est {X Y U a u e f : ℝ} (h : PairBound X Y U a u)
    (hu : 0 < u) (he : 0 ≤ e)
    (hy : Y - X ≤ (f + e) / u + Real.log 2) (hx : X - Y ≤ (e - f) / u + Real.log 2) :
    |u * (U - X) - clip a f| ≤ e + 2 * u * Real.log 2 := by
  have hlog := mul_nonneg hu.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₁ := mul_le_mul_of_nonneg_left h.1 hu.le
  have h₂ := mul_le_mul_of_nonneg_left h.2 hu.le
  have h₃ := mul_le_mul_of_nonneg_left hy hu.le
  have h₄ := mul_le_mul_of_nonneg_left hx hu.le
  rw [mul_max_of_nonneg _ _ hu.le,mul_sub,mul_div_cancel₀ _ hu.ne'] at h₁
  rw [mul_add,mul_max_of_nonneg _ _ hu.le,mul_sub,mul_div_cancel₀ _ hu.ne'] at h₂
  rw [mul_add,mul_div_cancel₀ _ hu.ne'] at h₃ h₄
  unfold clip
  rw [abs_le]
  constructor
  · rcases le_total (f-a) (0:ℝ) with h | h
    · rw [max_eq_left h]
      linarith [le_max_left (u*X) (u*Y-a)]
    · rw [max_eq_right h]
      linarith [le_max_right (u*X) (u*Y-a)]
  · rcases le_total (u * Y - a) (u * X) with h | h
    · rw [max_eq_left h] at h₂
      linarith [le_max_left (0:ℝ) (f-a)]
    · rw [max_eq_right h] at h₂
      linarith [le_max_right (0:ℝ) (f-a)]

variable {S : ℕ → Step} {J n j k : ℕ} {c C K a u : ℝ} {d : ℤ}

/-- A deterministic finite arrangement of the layers and source stations. -/
structure Layout (b : Scales) (K : ℝ) (j n : ℕ) (d : ℤ) (S : ℕ → Step) (J : ℕ)
    extends Chain S J (layer j) (layer n) where
  src : ∀ l < J, |(S l).z b 0 d| ≤ 2
  reach : ∀ z, |coord b (layer j) z| < K → Feasible 0 0 (layer j) z ∧ Feasible 0 d (layer j) z

def VertexOK (b : Scales) (K : ℝ) (n : ℕ) (d : ℤ) (J : ℕ) (z : ℤ) :=
  |coord b (layer n) z| < radius K J ∧ Feasible 0 0 (layer n) z ∧ Feasible 0 d (layer n) z

theorem target_est (pc : Supports (weight r b γ ω)) (hg : 0 < γ) (hu : 0 < u)
    (G : Layout b K j n d S J) (hw : Wide C c K) (hc : 0 < c)
    (safe : Safe r b γ (c / 6400) K S J ω)
    {z : ℤ} (hz : VertexOK b K n d J z) {U : ℝ}
    (pair : PairBound (logScore r b γ ω 0 0 (layer n) z)
      (logScore r b γ ω 0 d (layer n) z) U a u) :
    |u * (U - logScore r b γ ω 0 0 (layer n) z) - clip a (signal k 0 (sheetAt r b j ω))|
      ≤ errAt r b γ u K j k d ω + 2 * u * Real.log 2 := by
  have cut (w : ℤ) (h : |coord b (layer j) w| < K) :=
    abs_le.mp (at_cut (r := r) (ω := ω) (u := u) (k := k) hg h (G.reach w h).1 (G.reach w h).2)
  refine pair_est pair hu (norm_nonneg _) ?_ ?_
  · refine score_upper pc G.toChain hw hc safe G.src (fun w h => (G.reach w h).1) ?_
      hz.1 hz.2.2 hz.2.1
    intro w h
    rw [le_div_iff₀ hu]
    linarith [(cut w h).2]
  · refine score_upper pc G.toChain hw hc safe (fun l _ => ?_) (fun w h => (G.reach w h).2)
      ?_ hz.1 hz.2.1 hz.2.2
    · simp [Step.z,movingPos]
    · intro w h
      rw [le_div_iff₀ hu]
      linarith [(cut w h).1]

theorem lin_bound {f : ℤ → ℝ} {x y D : ℝ} (l : |f ⌊x⌋ - y| ≤ D)
    (h : |f (⌊x⌋+1) - y| ≤ D) : |lin f x - y| ≤ D := by
  have e : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le _)
  have g : 0 ≤ 1 - (x - ⌊x⌋) := by linarith [Int.lt_floor_add_one x]
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold lin
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left l₁ g,mul_le_mul_of_nonneg_left h₁ e]
  · linarith [mul_le_mul_of_nonneg_left l₂ g,mul_le_mul_of_nonneg_left h₂ e]

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)]
    [BorelSpace C(I,ℝ)] [SecondCountableTopology C(I,ℝ)] {e : Environment} {P : Law}

def near (b : Scales) (n : ℕ) (y : I → ℝ) (z : ℤ) :=
  ∃ i, z = ⌊station b n (layer n) (y i)⌋ ∨ z = ⌊station b n (layer n) (y i)⌋ + 1

/-- Only the elementary two-source sandwich (KSZ height_error) and
the exact interpolation identity are needed from the joint evolution.
U is the centered joint height in log-weight units. -/
def Output (r : Rule) (b : Scales) (γ u a : ℝ) (n : ℕ) (d : ℤ) (y : I → ℝ)
    (ω : Noise) (H : C(I,ℝ)) :=
  ∃ U : ℤ → ℝ,
    (∀ z, near b n y z → Feasible 0 0 (layer n) z → Feasible 0 d (layer n) z →
      PairBound (logScore r b γ ω 0 0 (layer n) z) (logScore r b γ ω 0 d (layer n) z)
        (U z) a u) ∧
    ∀ i, H i = lin (fun z => u * (U z - logScore r b γ ω 0 0 (layer n) z))
      (station b n (layer n) (y i))

omit [BorelSpace C(I,ℝ)] [SecondCountableTopology C(I,ℝ)] in
theorem compare_output (D : LAT11 r e b) (hg : 0 < γ) (hu : 0 < u)
    (hw : Wide (D.C γ) (D.c γ) K) (G : Layout b K j n d S J)
    (dbl : ∀ i < J, 2 * (S i).t ^ 3 ≤ (S (i + 1)).t ^ 3)
    (big : b.β * (K ^ 3 / (S 0).t) < D.η)
    {y : I → ℝ} (ends : ∀ z, near b n y z → VertexOK b K n d J z)
    (pc : ∀ᵐ ω ∂(e.law : Measure Noise), Supports (weight r b γ ω))
    {H : Noise → C(I,ℝ)}
    (out : ∀ᵐ ω ∂(e.law : Measure Noise), Output r b γ u a n d y ω (H ω)) :
    Compare D γ a K u j k (argsAt b γ u j d) H := by
  refine ⟨S,J,dbl,big,?_⟩
  filter_upwards [pc,out] with ω hpc ho
  intro hsafe
  obtain ⟨U,hU,hH⟩ := ho
  have bound (z : ℤ) (hz : near b n y z) :=
    target_est (k := k) hpc hg hu G hw (D.posc hg) hsafe
      (ends z hz) (hU z hz (ends z hz).2.1 (ends z hz).2.2)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have he : 0 ≤ errAt r b γ u K j k d ω := norm_nonneg _
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ errAt r b γ u K j k d ω + 2 * u * Real.log 2)).mpr
  intro i
  rw [hH,Real.dist_eq]
  apply lin_bound (x := station b n (layer n) (y i))
  · exact (bound _ ⟨i,Or.inl rfl⟩)
  · exact (bound _ ⟨i,Or.inr rfl⟩)

/-- The short and long scales are recorded separately. These are only
deterministic lattice and rounding conditions. -/
def Geometry (D : LAT11 r e b) (K : ℝ) (j n : ℕ) (d : ℤ) (y : I → ℝ) :=
  ∃ (S : ℕ → Step) (J : ℕ), Nonempty (Layout b K j n d S J) ∧
    (∀ i < J, 2 * (S i).t ^ 3 ≤ (S (i + 1)).t ^ 3) ∧
    b.β * (K ^ 3 / (S 0).t) < D.η ∧
    ∀ z, near b n y z → VertexOK b K n d J z

theorem two_source_limit [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    (D : LAT11 r e b) {γ : ℝ} (hg : 0 < γ)
    (ord : ∀ᵐ S ∂(sheetLaw P : Measure Sheet), Ordered S)
    (shift : ∀ K : ℝ, 0 ≤ K → MeasurePreserving (shear (2 * K))
      (sheetLaw P : Measure Sheet) (sheetLaw P : Measure Sheet))
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W)
    {j : ℕ → ℕ → ℕ} (grow : ∀ k, Tendsto (fun n => j n k) atTop atTop)
    (small : ∀ k, Tendsto (fun n => N (j n k) / N n) atTop (𝓝 0))
    {d : ℕ → ℤ} {u : ℕ → ℝ} (positive : ∀ᶠ n in atTop, 0 < u n)
     (hz : Tendsto u atTop (𝓝 0))
    {a minK : ℝ} {H : ℕ → Noise → C(I,ℝ)} (hH : ∀ n, Measurable (H n))
    (hp : ∀ k, Tendsto (fun n => argsAt b γ (u n) (j n k) (d n)) atTop (𝓝 (parameters k)))
    (pc : ∀ᵐ ω ∂(e.law : Measure Noise), Supports (weight r b γ ω))
    {y : I → ℝ}
    (geo : ∀ K ≥ minK, ∀ k, ∀ᶠ n in atTop, Geometry D K (j n k) n (d n) y)
    (out : ∀ᶠ n in atTop, ∀ᵐ ω ∂(e.law : Measure Noise), Output r b γ (u n) a n (d n) y ω (H n ω)) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk (hH n))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  refine from_comparison conv comp D hg ord shift ac grow small hp hz (minK := minK) hH ?_
  intro K hK hw k
  filter_upwards [geo K hK k,positive,out] with n hn hu ho
  obtain ⟨S,J,⟨G⟩,dbl,big,ends⟩ := hn
  exact compare_output D hg hu hw G dbl big ends pc ho

end RiemannResearch.Analysis.PrimeAiryLattice
