import RiemannResearch.Probability.BernoulliFiniteSelection
import Mathlib.Probability.Moments.Variance

/-!
# Unbounded configurations from diverging window intensities

A relative variance tending to zero makes the window counts unbounded almost
surely. The windows need not be independent or nested. In particular any
finite configuration approximation whose counts share a uniform finite cap
has global event total variation one.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Probability.ConfigurationCounts

variable {Ω : Type*} [MeasurableSpace Ω]

def boundedCounts (N : ℕ → Ω → ℕ) : Set Ω := {x | ∃ m : ℕ, ∀ n, N n x ≤ m}

theorem boundedCounts_measurable {N : ℕ → Ω → ℕ} (h : ∀ n, Measurable (N n)) :
    MeasurableSet (boundedCounts N) := by
  have he : boundedCounts N = ⋃ m : ℕ, ⋂ n : ℕ, {x | N n x ≤ m} := by ext x; simp [boundedCounts]
  rw [he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    measurableSet_le (h n) measurable_const

def intensity (P : Measure Ω) (N : ℕ → Ω → ℕ) (n : ℕ) : ℝ :=
  ∫ x, (N n x : ℝ) ∂P

/-- Chebyshev on each window suffices for almost sure unboundedness with
arbitrary dependencies between windows. -/
theorem unbounded_of_relative_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → Ω → ℕ) (hN : ∀ n, MemLp (fun x => (N n x : ℝ)) 2 P)
    (hm : Tendsto (intensity P N) atTop atTop)
    (hv : Tendsto (fun n => variance (fun x => (N n x:ℝ)) P/(intensity P N n)^2) atTop (𝓝 0)) :
    P (boundedCounts N) = 0 := by
  have he : boundedCounts N = ⋃ m : ℕ, {x | ∀ n, N n x ≤ m} := by ext x; simp [boundedCounts]
  rw [he]
  apply measure_iUnion_null
  intro m
  let Z := fun n => ENNReal.ofReal (4*(variance (fun x => (N n x:ℝ)) P/(intensity P N n)^2))
  have hz : Tendsto Z atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv.const_mul 4)
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using h
  apply le_antisymm (ge_of_tendsto hz ?_) bot_le
  filter_upwards [hm.eventually_gt_atTop (2*(m:ℝ))] with n hl
  let a := intensity P N n
  have ha : 0 < a := (by positivity : 0 ≤ 2*(m:ℝ)).trans_lt hl
  have hsub : {x | ∀ j, N j x ≤ m} ⊆ {x | a/2 ≤ |(N n x:ℝ)-a|} := by
    intro x hx
    have hnm : (N n x : ℝ) ≤ m := by exact_mod_cast hx n
    change a/2 ≤ |(N n x:ℝ)-a|
    rw [abs_of_nonpos (by dsimp [a]; linarith)]
    dsimp [a]
    linarith
  have hcheb := meas_ge_le_variance_div_sq (hN n) (half_pos ha)
  apply (measure_mono hsub).trans
  change P {x | a/2 ≤ |(N n x:ℝ)-a|} ≤ _
  apply hcheb.trans
  apply ENNReal.ofReal_le_ofReal
  change variance (fun x => (N n x:ℝ)) P/(a/2)^2 ≤ 4*(variance (fun x => (N n x:ℝ)) P/a^2)
  exact le_of_eq (by ring)

/-- The determinantal variance bound gives almost sure unboundedness as
soon as the expected window count tends to infinity. -/
theorem unbounded_of_variance_le_mean (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → Ω → ℕ) (hN : ∀ n, MemLp (fun x => (N n x : ℝ)) 2 P)
    (hm : Tendsto (intensity P N) atTop atTop)
    (hv : ∀ᶠ n in atTop, variance (fun x => (N n x:ℝ)) P ≤ intensity P N n) :
    P (boundedCounts N) = 0 := by
  apply unbounded_of_relative_variance P N hN hm
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (variance_nonneg _ _) (sq_nonneg _)) _
    (show Tendsto (fun n => (1:ℝ)/intensity P N n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop hm)
  filter_upwards [hm.eventually_gt_atTop 0,hv] with n hn hi
  apply (div_le_div_of_nonneg_right hi (sq_nonneg _)).trans_eq
  field_simp [hn.ne']
  <;> ring

theorem global_tv_of_bounded_cutoffs (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : ℕ → Ω → ℕ) (hN : ∀ n, Measurable (N n)) (hP : P (boundedCounts N) = 0)
    (hQ : Q (boundedCounts N) = 1) : FiniteSelection.eventTV P Q = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro A
    exact max_le (tsub_le_iff_right.mpr (prob_le_one.trans (le_add_right le_rfl)))
      (tsub_le_iff_right.mpr (prob_le_one.trans (le_add_right le_rfl)))
  · apply le_iSup_of_le ⟨boundedCounts N,boundedCounts_measurable hN⟩
    simp only [hP,hQ,zero_tsub,tsub_zero,zero_le, max_eq_right,le_refl]

end RiemannResearch.Probability.ConfigurationCounts
