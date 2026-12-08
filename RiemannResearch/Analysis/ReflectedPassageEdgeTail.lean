import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.FiniteStrictTailSecondMoment
import RiemannResearch.Analysis.ReflectedPassageOrigin
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroSublinearEnergy
import RiemannResearch.Analysis.ActualZeroCauchyDensity
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-level tail test for the reflected prime-passage field

The threshold below uses the centering and scaling of the compact passage
field at its origin. Reflection gives two occurrences as soon as a fixed
zero lies strictly outside the proposed strip. The resulting probability
criterion concerns the moving far-right tail of the actual occurrence law.
For the external Brownian identification of the origin law, see Dauvergne,
Ortmann and Virág, *The directed landscape*, Section 1 and Theorem 2.3
(https://arxiv.org/abs/1812.00309).
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Multiplicity-weighted number of readings strictly beyond half-width `a`. -/
def passageStripCount (order : RowOrder) (n : ℕ) (T a : ℝ) : ℝ :=
  realSum T (fun ρ => if a < passageDisplacement order n ρ then 1 else 0)

theorem passageStripCount_eventually_exact (order : RowOrder) (H a : ℝ) :
    ∀ᶠ n : ℕ in atTop, passageStripCount order n H a = strictTail H a := by
  filter_upwards [passage_strict_strip_eventually order H a] with n hn
  rw [passageStripCount, strictTail_eq_realSum, realSum, realSum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp only [hn ρ hρ]

private theorem passageStripCount_mono (order : RowOrder) (n : ℕ) (a : ℝ) :
    Monotone (fun T => passageStripCount order n T a) := by
  intro S T hST
  unfold passageStripCount realSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hST)
  intro ρ _ _
  dsimp only
  split_ifs <;> positivity

/-- Edge-field calibration of the raw threshold for the exterior of a strip. -/
def passageEdgeThreshold (n : ℕ) (a : ℝ) : ℝ :=
  (n:ℝ) ^ (1/6:ℝ) * (Real.sqrt 2 * Real.exp (a * logCell (n^3) n 0) *
    Real.sqrt (n^3 : ℕ) - 2 * Real.sqrt n)

/-- Probability under uniform occurrence sampling with analytic multiplicity. -/
def passageEdgeTail (order : RowOrder) (n : ℕ) (T a : ℝ) : ℝ :=
  (sampleLaw T (fun ρ => field .pareto order n (n^3) (ρ.re-1/2) ρ.im 0 0) : Measure ℝ).real
    (Set.Ioi (passageEdgeThreshold n a))

theorem passageEdge_exceeds_iff (order : RowOrder) {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (ρ : ℂ) : passageEdgeThreshold n a < field .pareto order n (n^3) (ρ.re-1/2) ρ.im 0 0 ↔
      a < passageDisplacement order n ρ := by
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  have hm : 0 < n^3 := by positivity
  have hsm : 0 < Real.sqrt (n^3 : ℕ) := by positivity
  have hscale : 0 < (n:ℝ) ^ (1/6:ℝ) := by positivity
  have hL := cubicTopLog_pos n
  have hmax : 0 < max 1 (reflectedOrigin order n (n^3) (ρ.re-1/2) ρ.im / Real.sqrt 2) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hex := not_lt.mpr (Real.one_le_exp (mul_nonneg ha hL.le))
  rw [passageEdgeThreshold, field_origin_reflected order n (n^3) hm, passageDisplacement,
    mul_lt_mul_iff_right₀ hscale, sub_lt_sub_iff_right, mul_lt_mul_iff_left₀ hsm, lt_div_iff₀ hL]
  change Real.sqrt 2 * Real.exp (a * logCell (n^3) n 0) < _ ↔ _ < Real.log (max 1
    (reflectedOrigin order n (n^3) (ρ.re-1/2) ρ.im / Real.sqrt 2))
  rw [Real.lt_log_iff_exp_lt hmax, lt_max_iff, or_iff_right hex, lt_div_iff₀ hs,
    mul_comm (Real.sqrt 2)]

/-- Exact conversion between a single tail probability and an absolute count. -/
theorem passageEdgeTail_mul_count (order : RowOrder) {n : ℕ} (hn : 0 < n) {T a : ℝ}
    (hN : 0 < Ncount 0 T) (ha : 0 ≤ a) :
    passageEdgeTail order n T a * (Ncount 0 T : ℝ) = passageStripCount order n T a := by
  classical
  rw [passageEdgeTail, sampleLaw_event T hN _ _ measurableSet_Ioi, passageStripCount,
    realSum_eq_copies, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Set.indicator_apply, Set.mem_Ioi, passageEdge_exceeds_iff order hn ha]


/-- The full energy in a finite array is read from the one-dimensional
origin law by integrating its tail, with the original occurrence count. -/
theorem passageEnergy_eq_edgeTail_integral (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hN : 0 < Ncount 0 T) :
    passageEnergy order n T =
      ∫ a in (0:ℝ)..(1/2:ℝ), (passageEdgeTail order n T a * (Ncount 0 T : ℝ)) * (2*a) := by
  let x := fun c : Copies T => passageDisplacement order n c.1.1
  have hx (c : Copies T) (_ : c ∈ (Finset.univ : Finset (Copies T))) :
      x c ∈ Set.Icc 0 (1/2:ℝ) := ⟨passageDisplacement_nonneg order n c.1.1,
    (passageDisplacement_le order hn c.1.1).trans (displacement_lt_half c.1.2).le⟩
  rw [passageEnergy, realSum_eq_copies]
  change (∑ c : Copies T, x c ^ 2) = _
  rw [FiniteStrictTail.secondMoment_eq_integral Finset.univ x (1/2) (by norm_num) hx]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1/2 by norm_num)] at ha
  dsimp only
  rw [passageEdgeTail_mul_count order hn hN ha.1, passageStripCount, realSum_eq_copies]
  rfl


/-- The unmarked orbit has zero tail at the critical threshold at every
nonempty sampling cutoff, for every positive row count. -/
theorem orbit_edgeTail_zero (order : RowOrder) {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hN : 0 < Ncount 0 T) :
    (sampleLaw T (fun ρ => field .orbit order n (n^3) (ρ.re-1/2) ρ.im 0 0) : Measure ℝ).real
      (Set.Ioi (passageEdgeThreshold n 0)) = 0 := by
  have hm : 0 < n^3 := by positivity
  have hu (d γ : ℝ) : field .orbit order n (n^3) d γ 0 0 ≤ passageEdgeThreshold n 0 := by
    have hrow (j : ℕ) : row .orbit (n^3) d γ j = row .pareto (n^3) 0 γ j := by
      funext t
      simp only [row, step, View.amplitude, zero_mul, Real.cosh_zero, one_mul]
    have he : field .orbit order n (n^3) d γ 0 0 = field .pareto order n (n^3) 0 γ 0 0 := by
      simp only [field, hrow]
    rw [he, field_origin_reflected order n (n^3) hm, passageEdgeThreshold, zero_mul,
      Real.exp_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply sub_le_sub_right
    have hraw := (le_abs_self _).trans (reflectedOrigin_critical order hn hm γ)
    exact mul_le_mul_of_nonneg_right hraw (Real.sqrt_nonneg _)
  rw [sampleLaw_event T hN _ _ measurableSet_Ioi]
  simp [not_lt_of_ge (hu _ _)]


/-- A finite array cannot have more exceedances than the actual two-sided
zero-density count at the same threshold. Reflection doubles the right tail. -/
theorem passageEdgeTail_le_twice_rightCount (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T a : ℝ} (hN : 0 < Ncount 0 T) (ha : 0 ≤ a) :
    passageEdgeTail order n T a * (Ncount 0 T : ℝ) ≤ 2 * rightStrictTail T a := by
  rw [passageEdgeTail_mul_count order hn hN ha, ← strictTail_eq_twice_right T a ha,
    passageStripCount, strictTail_eq_realSum]
  apply realSum_mono
  intro ρ _
  by_cases h : a < passageDisplacement order n ρ
  · simp only [if_pos h, if_pos (h.trans_le (passageDisplacement_le order hn ρ)), le_refl]
  · rw [if_neg h]
    split_ifs <;> norm_num

/-- The Cauchy zero-density estimate gives an unconditional uniform upper
bound for the tails of all positive row counts and all strip thresholds. -/
theorem passageEdgeTail_density_bound (order : RowOrder) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n → ∀ a ∈ Set.Icc (0:ℝ) (1/2),
      passageEdgeTail order n T a * (Ncount 0 T : ℝ) ≤
        C * T * (Real.log T)^(4:ℝ) * Real.exp (-((1/4:ℝ) * Real.log T) * a) := by
  obtain ⟨C,hC,h⟩ := rightTailProfile_of_uniformLogLossDensity _ _
    uniformLogLossDensity_quarter_four
  refine ⟨2*C, mul_nonneg (by norm_num) hC, ?_⟩
  filter_upwards [h, eventually_count_pos] with T ht hN n hn a ha
  exact (passageEdgeTail_le_twice_rightCount order hn hN ha.1).trans
    ((mul_le_mul_of_nonneg_left (ht.2 a ha) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

private theorem two_le_strictTail_of_displaced {H a : ℝ} (ha : 0 ≤ a) {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) (hoff : a < |ρ.re - 1 / 2|) : 2 ≤ strictTail H a := by
  obtain ⟨w,hw,hout⟩ : ∃ w ∈ ActualZeroOrdinate.cutoff H, 1/2+a < w.re := by
    rcases le_total 0 (ρ.re-1/2) with hp | hm
    · rw [abs_of_nonneg hp] at hoff
      exact ⟨ρ,hρ,by linarith⟩
    · rw [abs_of_nonpos hm] at hoff
      exact ⟨reflect ρ,reflect_mem hρ,by rw [reflect_re]; linarith⟩
  let f : ℂ → ℝ := fun z => (zeroMult z : ℝ) * (if 1/2+a < z.re then 1 else 0)
  have hp (z : ℂ) : 0 ≤ f z := by dsimp [f]; split_ifs <;> positivity
  have hs := Finset.single_le_sum (f := f) (fun z _ => hp z) hw
  change f w ≤ rightStrictTail H a at hs
  have hm : (1:ℝ) ≤ zeroMult w := by exact_mod_cast multiplicity_pos hw
  have hfw : f w = zeroMult w := by simp only [f, if_pos hout, mul_one]
  rw [strictTail_eq_twice_right H a ha]
  linarith only [hfw, hm, hs]

/-- At arbitrarily high cutoffs, a probability strictly below two occurrences
is equivalent to the whole positive-height zero set lying in the closed strip. -/
theorem cofinal_passageEdgeTail_iff_strip (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 ≤ a) :
    (∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T a < 2 / (Ncount 0 T : ℝ)) ↔
      ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, |ρ.re - 1/2| ≤ a := by
  constructor
  · intro h H ρ hρ
    by_contra! hoff
    have hpair := two_le_strictTail_of_displaced ha hρ hoff
    have hl : ∀ᶠ T : ℝ in atTop, 2 ≤ passageEdgeTail order (n T) T a * (Ncount 0 T : ℝ) := by
      filter_upwards [hn.eventually (passageStripCount_eventually_exact order H a),
        hn.eventually_gt_atTop 0, eventually_count_pos, eventually_ge_atTop H] with T he hi hN hHT
      rw [passageEdgeTail_mul_count order hi hN ha]
      exact (hpair.trans_eq he.symm).trans (passageStripCount_mono order (n T) a hHT)
    obtain ⟨T,hsmall,hlarge,hN⟩ := (h.and_eventually (hl.and eventually_count_pos)).exists
    exact (not_lt_of_ge hlarge) ((lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hsmall)
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos] with T hi hN
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    rw [passageEdgeTail_mul_count order hi hN ha]
    have hz : passageStripCount order (n T) T a = 0 := by
      unfold passageStripCount realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [not_lt_of_ge ((passageDisplacement_le order hi ρ).trans (h T ρ hρ))]
    rw [hz]
    norm_num

theorem cofinal_passageEdgeTail_iff_RH (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) :
    (∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T 0 < 2 / (Ncount 0 T : ℝ)) ↔
      RiemannHypothesis := by
  rw [cofinal_passageEdgeTail_iff_strip order n hn (le_refl 0)]
  have hline : (∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  simpa only [abs_nonpos_iff, sub_eq_zero] using hline



/-- The single moving-level probability comparison forces the full signed
detector to vanish at every regular height and every real frequency. -/
theorem contourResidual_zero_of_passageEdgeTail (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop)
    (htail : ∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T 0 < 2 / (Ncount 0 T : ℝ))
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    LowFrequencyMellinPrimeDetector.contourResidual A T u = 0 := by
  have hstrip := (cofinal_passageEdgeTail_iff_strip order n hn (le_refl 0)).mp htail
  rw [LowFrequencyMellinPrimeDetector.contourResidual_eq hA hAT hb hreg u, realSum]
  apply Finset.sum_eq_zero
  intro ρ hρ
  have hd : ρ.re - 1/2 = 0 := abs_nonpos_iff.mp (hstrip T ρ hρ)
  simp only [hd, mul_zero, Real.cosh_zero, sub_self]

/-- Direct comparison between the signed arithmetic score and a tail integral
of the one-dimensional marked field. The increasing heights and row counts
may have unrelated growth rates. -/
theorem subquadraticScore_sub_edgeTail_integral_tendsto (order : RowOrder) {A L : ℝ}
    (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (hL : IsLUB (Set.range horizontalEnergy) L) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℝ} (hn : Tendsto n l atTop) (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => LowFrequencyMellinPrimeDetector.truncatedReciprocalScore A (t i)
      ⌈(t i)^2 / Real.sqrt (Real.log (t i))⌉₊ -
      (∫ a in (0:ℝ)..(1/2:ℝ), (passageEdgeTail order (n i) (t i) a *
        (Ncount 0 (t i) : ℝ)) * (2*a)) / 2) l (𝓝 0) := by
  apply (subquadraticScore_sub_passageEnergy_tendsto order hA hb hL hn ht hreg).congr'
  filter_upwards [hn.eventually_gt_atTop 0, ht.eventually eventually_count_pos] with i hi hN
  simp only [passageEnergy_eq_edgeTail_integral order hi hN]

/-- The centered reflected origin in the tail test is the evaluation at
`(0, 0)` of the field in the strong-row theorem. The law on the right is
the origin marginal of the supplied Brownian limit. -/
theorem centeredPassageOrigin_of_strong_rows {Ω : Type*} [MeasurableSpace Ω]
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    [SecondCountableTopology C(K, ℝ)] (hk : (0, 0) ∈ K) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (order : RowOrder) (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (fun ρ => field .pareto order (rows T) ((rows T)^3)
      (ρ.re-1/2) ρ.im 0 0)) atTop (𝓝 (sheet.map (f := fun F : C(K, ℝ) => F ⟨(0, 0),hk⟩)
      (by exact (ContinuousEvalConst.continuous_eval_const (F := C(K, ℝ))
        (⟨(0, 0),hk⟩ : K)).measurable.aemeasurable))) := by
  let ev := fun F : C(K, ℝ) => F ⟨(0, 0),hk⟩
  have hev : Continuous ev := ContinuousEvalConst.continuous_eval_const _
  have h := all_three_marginals_of_strong_rows K μ order brownian sheet s hBrownian .pareto
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hev).congr'
  filter_upwards with T
  rw [sampleLaw_map T _ ev hev.measurable]
  rfl

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.passageEnergy_eq_edgeTail_integral'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passageEnergy_eq_edgeTail_integral

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinal_passageEdgeTail_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_passageEdgeTail_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.passageEdgeTail_density_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passageEdgeTail_density_bound

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.centeredPassageOrigin_of_strong_rows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centeredPassageOrigin_of_strong_rows

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.contourResidual_zero_of_passageEdgeTail'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contourResidual_zero_of_passageEdgeTail

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.subquadraticScore_sub_edgeTail_integral_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subquadraticScore_sub_edgeTail_integral_tendsto

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
