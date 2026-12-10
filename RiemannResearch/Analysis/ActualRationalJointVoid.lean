import RiemannResearch.Analysis.UnfoldedHeightStationarity
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Probability.JointVoidLaplace

/-!
# The countable signed arithmetic target for the actual zero law

The reference is the existing sine Fredholm series on the entire union,
including disconnected windows. Both forms of the unknown convergence
use the same series and count all actual occurrence labels.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Probability.OrderedPalm DysonFourPoint
open MontgomeryPositiveGap ContourWindowExclusion
open RiemannResearch.Probability.JointVoidGrid

/-- Eventwise total variation bound for translating the uniform height. Centering
the event indicator at one half gives the exact factor one. -/
theorem height_event_shift_bound {T : ℝ} (hT : 0 < T) (d : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    |(heightMeasure T).real ((fun x : ℝ => x+d) ⁻¹' E)-(heightMeasure T).real E| ≤
      min 1 (|d|/T) := by
  classical
  letI := heightMeasure_probability hT
  let Es := (fun x : ℝ => x+d) ⁻¹' E
  have hEs : MeasurableSet Es := (measurable_id.add_const d) hE
  let f := E.indicator (1 : ℝ → ℝ)
  have heq (x : ℝ) : f (x+d) = Es.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x+d ∈ E <;> simp [Es,f,Set.indicator_apply,hx]
  have hi : Integrable f (heightMeasure T) := (integrable_const 1).indicator hE
  have his : Integrable (fun x => f (x+d)) (heightMeasure T) := by
    simp_rw [heq]
    exact (integrable_const 1).indicator hEs
  have hs := height_shift_bound hT d
    (f := fun x => f x-(1/2:ℝ)) (M := 1/2)
    ((measurable_const.indicator hE).sub_const _) (fun x => by
      by_cases hx : x ∈ E <;> norm_num [f,Set.indicator_apply,hx,Real.norm_eq_abs])
  change |(∫ x, f (x+d)-1/2 ∂heightMeasure T)-(∫ x, f x-1/2 ∂heightMeasure T)| ≤ _ at hs
  have cancel (a b c : ℝ) : a-c-(b-c) = a-b := by ring
  rw [integral_sub his (integrable_const _),integral_sub hi (integrable_const _),cancel] at hs
  simp_rw [heq] at hs
  rw [integral_indicator_one hEs,show (∫ x, f x ∂heightMeasure T) = _ from integral_indicator_one hE] at hs
  change |(heightMeasure T).real Es-(heightMeasure T).real E| ≤ _
  apply le_min
  · have hb (A : Set ℝ) : (heightMeasure T).real A ≤ 1 := by
      simpa only [probReal_univ] using
        (measureReal_mono (μ := heightMeasure T) (subset_univ A))
    exact abs_le.mpr ⟨by linarith [hb E,measureReal_nonneg (μ := heightMeasure T) (s := Es)],
      by linarith [hb Es,measureReal_nonneg (μ := heightMeasure T) (s := E)]⟩
  · norm_num at hs
    exact hs

/-- Every measurable event in the actual configuration law satisfies the
Atlas total variation estimate, including events that detect multiplicities. -/
theorem unfolded_event_shift_bound {T : ℝ} (hT : 1 < T) (d : ℝ) {E : Set (Measure ℝ)}
    (hE : MeasurableSet E) :
    |(heightMeasure T).real {t | (unfoldedConfiguration T t).map (fun x => x-d) ∈ E} -
      (unfoldedLaw T).real E| ≤ min 1 (|d|/unfoldingScale T/T) := by
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hm := measurable_unfoldedConfiguration T
  simp_rw [unfoldedConfiguration_shift hL.ne']
  have hmap : (unfoldedLaw T).real E =
      (heightMeasure T).real (unfoldedConfiguration T ⁻¹' E) := by
    simp only [unfoldedLaw,measureReal_def,Measure.map_apply hm hE]
  rw [hmap]
  have he : (fun t : ℝ => t+d/unfoldingScale T) ⁻¹' (unfoldedConfiguration T ⁻¹' E) =
      {t | unfoldedConfiguration T (t+d/unfoldingScale T) ∈ E} := by ext t; rfl
  have hs := height_event_shift_bound (zero_lt_one.trans hT) (d/unfoldingScale T) (hm hE)
  rw [he] at hs
  simpa only [abs_div,abs_of_pos hL] using hs

/-- The random count under uniform physical height retains every occurrence in a cell. -/
def translatedCount (T a b t : ℝ) : ℕ :=
  Ncount (t+a/unfoldingScale T) (t+b/unfoldingScale T)

theorem translated_grid_void {ι : Type*} {T : ℝ} (hT : 0 < T) (s : Finset ι) (a b : ι → ℝ) :
    voidProbability (heightMeasure T) (fun t i => translatedCount T (a i) (b i) t) s =
      dyadicJointHole T s a b := by
  unfold voidProbability dyadicJointHole translatedCount
  rw [expected_eq_intervalMean hT, intervalIntegral.integral_of_le (by linarith : T ≤ 2*T)]
  rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := T) (b := 2*T))]
  ring

theorem translatedCount_first_intensity {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun T => ∫ t, (translatedCount T a b t : ℝ) ∂heightMeasure T) atTop (𝓝 (b-a)) := by
  have hh := unfoldedLaw_first_intensity (Ioc a b) (Icc a b) measurableSet_Ioc
    isCompact_Icc Ioc_subset_Icc_self
  rw [Real.volume_real_Ioc_of_le hab] at hh
  apply hh.congr'
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2*Real.pi)
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop |a|, hs.eventually_ge_atTop 1]
    with T hT ha hL
  have hp := zero_lt_one.trans hT
  have hL' := zero_lt_one.trans_le hL
  have hm : Measurable (fun c : Measure ℝ => c.real (Ioc a b)) :=
    (Measure.measurable_coe measurableSet_Ioc).ennreal_toReal
  rw [unfoldedLaw, integral_map (measurable_unfoldedConfiguration T).aemeasurable hm.aestronglyMeasurable,
    expected_eq_intervalMean hp, expected_eq_intervalMean hp]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : T ≤ 2*T)]
  intro t ht
  have hbnd : |a/unfoldingScale T| ≤ |a| := by
    rw [abs_div,abs_of_pos hL',div_le_iff₀ hL']
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (abs_nonneg a)
  change (unfoldedConfiguration T t).real (Ioc a b) = _
  rw [measureReal_def,unfoldedConfiguration_Ioc hL'
    (show 0 ≤ t+a/unfoldingScale T by linarith [ht.1,neg_abs_le (a/unfoldingScale T)]) hab]
  simp [translatedCount]

def rationalUnionWindow {k : ℕ} (a b : Fin k → ℚ) : Window where
  carrier := ⋃ i ∈ (Finset.univ : Finset (Fin k)), Ioc (a i : ℝ) (b i : ℝ)
  measurable := Finset.univ.measurableSet_biUnion fun _ _ => measurableSet_Ioc
  bounded := by
    let R := ∑ i, (|(a i : ℝ)| + |(b i : ℝ)|)
    refine ⟨-R,R,?_⟩
    intro x hx
    simp only [Finset.mem_univ, true_implies, mem_iUnion, mem_Ioc] at hx
    obtain ⟨i,hi⟩ := hx
    have hR : |(a i : ℝ)| + |(b i : ℝ)| ≤ R :=
      Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (a j : ℝ)) (abs_nonneg (b j : ℝ)))
        (Finset.mem_univ i)
    constructor <;> linarith [hi.1,hi.2,neg_abs_le (a i : ℝ),le_abs_self (b i : ℝ),
      abs_nonneg (a i : ℝ),abs_nonneg (b i : ℝ)]

def rationalSineHole {k : ℕ} (a b : Fin k → ℚ) : ℝ :=
  windowSeries (rationalUnionWindow a b).uniform (rationalUnionWindow a b).length

theorem rationalSineHole_eq_law {P : Measure Config} (hs : SineVoidLaw P)
    {k : ℕ} (a b : Fin k → ℚ) :
    rationalSineHole a b = P.real (void (rationalUnionWindow a b).carrier) :=
  (hs.single (rationalUnionWindow a b)).symm

def rationalContourHole {k : ℕ} (a b : Fin k → ℚ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in Icc T (2*T), ∏ i : Fin k, (1-test 0
    (t+(a i:ℝ)/unfoldingScale T) (t+(b i:ℝ)/unfoldingScale T))

def actualRationalHoleLimit : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℚ), (∀ i, a i ≤ b i) →
    Tendsto (fun T => (unfoldedLaw T).real {m | m (rationalUnionWindow a b).carrier = 0})
      atTop (𝓝 (rationalSineHole a b))

/-- All rational finite-union avoidance tests have their sine value exactly
when the signed cutoff-two contour products have that value. -/
theorem actualRationalHoleLimit_iff_signed :
    actualRationalHoleLimit ↔ ∀ (k : ℕ) (a b : Fin k → ℚ), (∀ i, a i ≤ b i) →
      Tendsto (rationalContourHole a b) atTop (𝓝 (rationalSineHole a b)) := by
  have eqn (k : ℕ) (a b : Fin k → ℚ) (hab : ∀ i, a i ≤ b i) :
      (fun T => (unfoldedLaw T).real {m | m (rationalUnionWindow a b).carrier = 0})
        =ᶠ[atTop] rationalContourHole a b := by
    exact unfoldedLaw_joint_hole_signed Finset.univ (fun i => (a i : ℝ)) (fun i => (b i : ℝ))
      (fun i _ => by exact_mod_cast hab i)
  constructor <;> intro h k a b hab
  · exact (h k a b hab).congr' (eqn k a b hab)
  · exact (h k a b hab).congr' (eqn k a b hab).symm

end RiemannResearch.Analysis.AriasRodgersHeight
