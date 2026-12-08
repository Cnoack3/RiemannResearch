import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageSubpower
import RiemannResearch.Analysis.ReflectedPassagePrimeRows
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import RiemannResearch.Analysis.ReciprocalMellinCutoffs
import RiemannResearch.Analysis.ActualZeroCauchyDensity
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ReciprocalMellinDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering horizontal zeta marks from the reflected prime-passage origin

Use the raw reflected origin with the cubic mesh. The largest unmarked
origin is bounded by `sqrt 2`. Thresholding there gives a nonnegative
estimate of each absolute horizontal displacement. The full signed
contour is recovered at fixed height with its ordinate phases and analytic
multiplicities. Increasing the number of rows and the height independently
recovers the total quadratic energy.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus ActualZeroOrdinate LowFrequencyMellinPrimeDetector

theorem cubicTopLog_pos (n : ℕ) : 0 < logCell (n^3) n 0 := by
  unfold logCell
  apply Real.log_pos
  exact_mod_cast (orderedPrime (n * (3 * n^3) + 0)).property.one_lt

/-- The displacement read from the raw origin, with zero reading up to
the deterministic critical-line threshold. -/
def passageDisplacement (order : RowOrder) (n : ℕ) (ρ : ℂ) : ℝ :=
  Real.log (max 1 (originAt order n ρ)) / logCell (n^3) n 0

theorem passageDisplacement_nonneg (order : RowOrder) (n : ℕ) (ρ : ℂ) :
    0 ≤ passageDisplacement order n ρ :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (cubicTopLog_pos n).le

/-- Every finite array gives a one-sided estimate, including at equality
with a proposed strip half-width. -/
theorem passageDisplacement_le (order : RowOrder) {n : ℕ} (hn : 0 < n) (ρ : ℂ) :
    passageDisplacement order n ρ ≤ |ρ.re-1/2| := by
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  have hu := reflectedOrigin_top_upper order (m := n^3) hn (by positivity) (ρ.re-1/2) ρ.im
  let L := logCell (n^3) n 0
  have he : max 1 (reflectedOrigin order n (n^3) (ρ.re-1/2) ρ.im / Real.sqrt 2)
      ≤ Real.exp (|ρ.re-1/2| * L) :=
    max_le (Real.one_le_exp (mul_nonneg (abs_nonneg _) (cubicTopLog_pos n).le))
      ((div_le_iff₀ hs).mpr (by simpa only [L, mul_comm] using hu))
  exact (div_le_iff₀ (cubicTopLog_pos n)).mpr
    ((Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) he).trans_eq (Real.log_exp _))

theorem passageDisplacement_tendsto (order : RowOrder) (ρ : ℂ) (hγ : 0 < ρ.im) :
    Tendsto (fun n : ℕ => passageDisplacement order n ρ) atTop (𝓝 |ρ.re-1/2|) := by
  let R := fun n : ℕ => reflectedOrigin order n (n^3) (ρ.re-1/2) ρ.im
  let L := fun n : ℕ => logCell (n^3) n 0
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < R n :=
    (reflectedOrigin_eventual_lower order (ρ.re-1/2) ρ.im hγ).mono
      fun n h => lt_of_lt_of_le (by positivity) h
  have hc : Tendsto (fun n => Real.log (Real.sqrt 2) / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop reflectedTopLog_tendsto_atTop
  have h := (tendsto_const_nhds (x := (0:ℝ))).max
    ((reflectedOrigin_log_growth order (ρ.re-1/2) ρ.im hγ).sub hc)
  simp only [sub_zero, max_eq_right (abs_nonneg (ρ.re-1/2))] at h
  apply h.congr'
  filter_upwards [hpos] with n hn
  change max 0 (Real.log (R n) / L n - Real.log (Real.sqrt 2) / L n) =
    Real.log (max 1 (R n / Real.sqrt 2)) / L n
  rw [← sub_div, ← Real.log_div hn.ne' hs.ne']
  by_cases hle : R n / Real.sqrt 2 ≤ 1
  · rw [max_eq_left hle, Real.log_one, zero_div, max_eq_left]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hn hs).le hle)
      (cubicTopLog_pos n).le
  · have hge := le_of_not_ge hle
    rw [max_eq_right hge, max_eq_right]
    exact div_nonneg (Real.log_nonneg hge) (cubicTopLog_pos n).le

/-- At each fixed height the reflected origin eventually identifies the
entire strict exterior of any fixed horizontal strip, including width zero. -/
theorem passage_strict_strip_eventually (order : RowOrder) (H a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ ActualZeroOrdinate.cutoff H,
      (a < passageDisplacement order n ρ ↔ a < |ρ.re-1/2|) := by
  classical
  apply (ActualZeroOrdinate.cutoff H).eventually_all.mpr
  intro ρ hρ
  by_cases h : a < |ρ.re-1/2|
  · filter_upwards [(passageDisplacement_tendsto order ρ (mem_cutoff.mp hρ).2.1).eventually
      (lt_mem_nhds h)] with n hn using ⟨fun _ => h, fun _ => hn⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ⟨fun h' => h.elim (h'.trans_le (passageDisplacement_le order hn ρ)), h.elim⟩

/-- This limit keeps every signed ordinate phase and every analytic order.
It reconstructs the real residual of the full four-sided rectangle. -/
theorem passage_tendsto_contourResidual (order : RowOrder) {A T : ℝ}
    (hA : 0 < A) (hAT : A ≤ T) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    Tendsto (fun n : ℕ => realSum T (fun ρ =>
      Real.cos (u*ρ.im) * (Real.cosh (u * passageDisplacement order n ρ) - 1)))
      atTop (𝓝 (contourResidual A T u)) := by
  rw [contourResidual_eq hA hAT hb hreg u]
  simp only [realSum]
  apply tendsto_finsetSum
  intro ρ hρ
  have he : Real.cosh (u * |ρ.re-1/2|) = Real.cosh (u * (ρ.re-1/2)) := by
    rcases le_total 0 (ρ.re-1/2) with hp | hm
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hm, mul_neg, Real.cosh_neg]
  have h := (passageDisplacement_tendsto order ρ (mem_cutoff.mp hρ).2.1).const_mul u
  have hc := (Real.continuous_cosh.continuousAt.tendsto.comp h).sub_const 1
  simpa only [Function.comp_apply, he] using
    (hc.const_mul (Real.cos (u*ρ.im))).const_mul (zeroMult ρ : ℝ)

/-- Quadratic energy read from marked origins without dividing by the count. -/
def passageEnergy (order : RowOrder) (n : ℕ) (T : ℝ) : ℝ :=
  realSum T (fun ρ => passageDisplacement order n ρ ^ 2)

theorem passageEnergy_nonneg (order : RowOrder) (n : ℕ) (T : ℝ) : 0 ≤ passageEnergy order n T :=
  realSum_nonneg T _ (fun _ _ => sq_nonneg _)

theorem passageEnergy_le (order : RowOrder) {n : ℕ} (hn : 0 < n) (T : ℝ) :
    passageEnergy order n T ≤ horizontalEnergy T := by
  apply realSum_mono
  intro ρ _
  simpa only [sq_abs] using pow_le_pow_left₀ (passageDisplacement_nonneg order n ρ)
    (passageDisplacement_le order hn ρ) 2

theorem passageEnergy_tendsto_at_height (order : RowOrder) (T : ℝ) :
    Tendsto (fun n : ℕ => passageEnergy order n T) atTop (𝓝 (horizontalEnergy T)) := by
  unfold passageEnergy horizontalEnergy realSum
  apply tendsto_finsetSum
  intro ρ hρ
  simpa only [sq_abs] using ((passageDisplacement_tendsto order ρ
    (mem_cutoff.mp hρ).2.1).pow 2).const_mul (zeroMult ρ : ℝ)

theorem passageEnergy_mono_height (order : RowOrder) (n : ℕ) :
    Monotone (passageEnergy order n) := by
  intro S T hST
  unfold passageEnergy realSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hST)
    (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem passageEnergy_eventually_gt_of_prefix (order : RowOrder)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {t : ι → ℝ}
    (hn : Tendsto n l atTop) (ht : Tendsto t l atTop) {b H : ℝ} (hb : b < horizontalEnergy H) :
    ∀ᶠ i in l, b < passageEnergy order (n i) (t i) := by
  filter_upwards [((passageEnergy_tendsto_at_height order H).comp hn).eventually (lt_mem_nhds hb),
    ht.eventually_ge_atTop H] with i hi hH
  exact hi.trans_le (passageEnergy_mono_height order (n i) hH)

/-- Rows and heights may grow on any common filter, with no comparison
of their growth rates. A finite total energy is recovered in full. -/
theorem passageEnergy_tendsto_of_isLUB (order : RowOrder) {L : ℝ}
    (hL : IsLUB (Set.range horizontalEnergy) L) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℝ} (hn : Tendsto n l atTop) (ht : Tendsto t l atTop) :
    Tendsto (fun i => passageEnergy order (n i) (t i)) l (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨H,hH⟩ : ∃ H : ℝ, b < horizontalEnergy H := by
      by_contra! h
      exact hb.not_ge (hL.2 (by rintro _ ⟨H,rfl⟩; exact h H))
    exact passageEnergy_eventually_gt_of_prefix order hn ht hH
  · intro b hb
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact ((passageEnergy_le order hi (t i)).trans (hL.1 (Set.mem_range_self _))).trans_lt hb

/-- Infinite total energy forces divergence on all growing row and height schedules. -/
theorem passageEnergy_tendsto_of_unbounded (order : RowOrder)
    (hu : ¬ BddAbove (Set.range horizontalEnergy)) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℝ} (hn : Tendsto n l atTop) (ht : Tendsto t l atTop) :
    Tendsto (fun i => passageEnergy order (n i) (t i)) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨H,hH⟩ : ∃ H : ℝ, b < horizontalEnergy H := by
    by_contra! h
    exact hu ⟨b, by rintro _ ⟨H,rfl⟩; exact h H⟩
  exact (passageEnergy_eventually_gt_of_prefix order hn ht hH).mono (fun _ hi => hi.le)

/-- Along regular cutoffs, the signed subquadratic prime score and half the
energy of the marked origin differ by a quantity tending to zero whenever
the total horizontal energy is finite. -/
theorem subquadraticScore_sub_passageEnergy_tendsto (order : RowOrder) {A L : ℝ}
    (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (hL : IsLUB (Set.range horizontalEnergy) L) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℝ} (hn : Tendsto n l atTop) (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => truncatedReciprocalScore A (t i) ⌈(t i)^2 / Real.sqrt (Real.log (t i))⌉₊
      - passageEnergy order (n i) (t i) / 2) l (𝓝 0) := by
  simpa only [sub_self] using (tendsto_subquadraticScore_of_isLUB hA hb hL ht hreg).sub
    ((passageEnergy_tendsto_of_isLUB order hL hn ht).div_const 2)

/-- With unbounded energy both observables diverge, including the signed
prime score with the inclusive subquadratic right-edge cutoff. -/
theorem subquadraticScore_and_passageEnergy_diverge (order : RowOrder) {A : ℝ}
    (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (hu : ¬ BddAbove (Set.range horizontalEnergy)) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℝ} (hn : Tendsto n l atTop) (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => truncatedReciprocalScore A (t i) ⌈(t i)^2 / Real.sqrt (Real.log (t i))⌉₊)
      l atTop ∧ Tendsto (fun i => passageEnergy order (n i) (t i)) l atTop := by
  refine ⟨tendsto_atTop.mpr ?_, passageEnergy_tendsto_of_unbounded order hu hn ht⟩
  intro b
  have hr := ((tendsto_const_nhds (x := chebyshevTailFactor)).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).comp ht
  have hfull := tendsto_scaled_contourResidual_of_unbounded A hA hb hu ht hreg
  filter_upwards [hfull.eventually_ge_atTop (b+1),
    hr.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    ht.eventually_ge_atTop A, ht.eventually_ge_atTop 2] with i hi herr hAT h2
  change chebyshevTailFactor / Real.sqrt (Real.log (t i)) < 1 at herr
  linarith only [hi, herr, (abs_le.mp (reciprocal_error_subquadratic_le hAT h2)).2]

/-- The height-normalized energy of the reflected passage vanishes
unconditionally, uniformly in the choice of an eventually positive row count. -/
theorem passageEnergy_div_height_tendsto_zero (order : RowOrder) (n : ℝ → ℕ)
    (hn : ∀ᶠ T in atTop, 0 < n T) :
    Tendsto (fun T : ℝ => passageEnergy order (n T) T / T) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sublinearHorizontalEnergy
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    exact div_nonneg (passageEnergy_nonneg order _ _) hT
  · filter_upwards [hn, eventually_ge_atTop (0:ℝ)] with T hi hT
    exact div_le_div_of_nonneg_right (passageEnergy_le order hi T) hT

/-- An unconditional absolute estimate for the arithmetic score on every
sufficiently high regular cutoff. The right-edge radius stays additive. -/
theorem subquadraticScore_loglog_bound {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) :
    ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop, (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
      |truncatedReciprocalScore A T ⌈T^2 / Real.sqrt (Real.log T)⌉₊| ≤
        C * horizontalLogRate T * T / 2 + chebyshevTailFactor / Real.sqrt (Real.log T) := by
  obtain ⟨C,hC,he⟩ :=
    Asymptotics.isBigO_iff'.mp horizontalEnergy_div_height_isBigO_loglog_sq_div_log
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_ge_atTop A, eventually_ge_atTop (2:ℝ)] with T hE hAT hT hreg
  have hpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hrate : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) hlog.le
  have hbound : horizontalEnergy T ≤ C * horizontalLogRate T * T := by
    apply (div_le_iff₀ hpos).mp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (horizontalEnergy_nonneg T) hpos.le),
      abs_of_nonneg hrate] using hE
  have hfull := scaled_contourResidual_descent hA hAT le_rfl hb hreg hreg
  have hr := abs_le.mp (reciprocal_error_subquadratic_le hAT hT)
  exact abs_le.mpr ⟨by linarith only [hr.2, hfull.1, horizontalEnergy_nonneg T, hbound],
    by linarith only [hr.1, hfull.2.2, hbound]⟩


/-- All regular high cutoffs have a vanishing height-normalized arithmetic
score. The absolute cofinal score criterion uses the score before this division. -/
theorem subquadraticScore_div_height_tendsto_zero {A : ℝ}
    (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅) {ι : Type*} {l : Filter ι}
    {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => truncatedReciprocalScore A (t i) ⌈(t i)^2 / Real.sqrt (Real.log (t i))⌉₊
      / t i) l (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := subquadraticScore_loglog_bound hA hb
  have hmain := ((horizontalLogRate_tendsto_zero.const_mul C).div_const 2).comp ht
  have hr := ((tendsto_const_nhds (x := chebyshevTailFactor)).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).comp ht
  have h := hmain.add (hr.mul (tendsto_inv_atTop_zero.comp ht))
  simp only [mul_zero, zero_div, add_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [ht.eventually hbound, hreg, ht.eventually_gt_atTop (0:ℝ)] with i hi hregi hp
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  apply (div_le_div_of_nonneg_right (hi hregi) hp.le).trans_eq
  field_simp [hp.ne'] <;> ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.passage_tendsto_contourResidual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_tendsto_contourResidual

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.subquadraticScore_sub_passageEnergy_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subquadraticScore_sub_passageEnergy_tendsto

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.subquadraticScore_loglog_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subquadraticScore_loglog_bound

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.subquadraticScore_div_height_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subquadraticScore_div_height_tendsto_zero

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
