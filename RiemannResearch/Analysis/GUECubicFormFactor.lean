/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.SineGapResolventBand
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# A GUE pair test on a frequency interval of length proportional to N^(1/3)

The test sinc⁴(π R x) is a linear combination of two cubic cosine windows.
For each window, the Fourier reference of the sine pair measure is the
atom at zero minus the triangle. We evaluate the reference on its support
and retain the signed error in the resulting energy. All pairs are ordered.

At R³ = N the reference for the distinct-pair sum is 1/6 - 1/(20R).
An off-line zero contributes at least two after removing the full analytic
diagonal. A cofinal signed error ≤ 11/6 would therefore imply RH. This
comparison is open. The bound concerns the unnormalized sum and a moving
frequency window. Fixed-test GUE imposes neither that scale nor that rate.

The sine pair density and conventions are given in Theorem 2 of
Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GUECubicFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open SineGapResolventBand

/-- The quadratic tail of the band cancels exactly between two scales. -/
theorem four_band_sub (x : ℝ) : 4 * band (2 * x) - band x = 3 * Real.sinc x ^ 4 := by
  by_cases h : x = 0
  · subst x
    norm_num
  have hh : 2 * x ≠ 0 := mul_ne_zero (by norm_num) h
  simp only [band, if_neg hh, if_neg h, Real.sinc_of_ne_zero hh, Real.sinc_of_ne_zero h,
    Real.sin_two_mul]
  field_simp
  nlinarith only [congrArg (fun t : ℝ => Real.sin x ^ 2 * t) (Real.sin_sq_add_cos_sq x)]

/-- The Fourier transform of the unit sine distinct-pair density is the atom
at zero minus the triangle. The band puts weight 2/R at the atom. For R ≥ 1
the entire triangle lies in the interval [-R,R] of cyclic frequencies. -/
def triangleReference (R : ℝ) : ℝ :=
  2 / R - 4 / R * ∫ u in (0 : ℝ)..1, (1 - u / R) ^ 3 * (1 - u)

private def rampPrimitive (R x : ℝ) : ℝ :=
  x - ((1 + 3 / R) / 2) * x ^ 2 + (1 / R + 1 / R ^ 2) * x ^ 3 -
    ((3 / R ^ 2 + 1 / R ^ 3) / 4) * x ^ 4 + (1 / (5 * R ^ 3)) * x ^ 5

private theorem rampPrimitive_deriv {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (rampPrimitive R) ((1 - x / R) ^ 3 * (1 - x)) x := by
  have s := hasDerivAt_id' x
  have h₂ := (s.pow 2).const_mul ((1 + 3 / R) / 2)
  have h₃ := (s.pow 3).const_mul (1 / R + 1 / R ^ 2)
  have h₄ := (s.pow 4).const_mul ((3 / R ^ 2 + 1 / R ^ 3) / 4)
  have h₅ := (s.pow 5).const_mul (1 / (5 * R ^ 3))
  convert (((s.sub h₂).add h₃).sub h₄).add h₅ using 1 <;>
    first | rfl | (dsimp; field_simp; ring)

theorem triangleReference_eq {R : ℝ} (hR : 1 ≤ R) :
    triangleReference R = 2 / R ^ 2 - 1 / R ^ 3 + 1 / (5 * R ^ 4) := by
  have hp : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  have hc : Continuous (fun u : ℝ => (1 - u / R) ^ 3 * (1 - u)) := by fun_prop
  unfold triangleReference
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rampPrimitive_deriv hp t)
    (hc.intervalIntegrable 0 1)]
  unfold rampPrimitive
  field_simp
  ring

def pairReference (R : ℝ) : ℝ := (4 * triangleReference (2 * R) - triangleReference R) / 3

theorem pairReference_eq {R : ℝ} (hR : 1 ≤ R) :
    pairReference R = 1 / (6 * R ^ 3) - 1 / (20 * R ^ 4) := by
  have hp : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  rw [pairReference, triangleReference_eq (show 1 ≤ 2 * R by linarith), triangleReference_eq hR]
  field_simp
  ring

/-- Exact theta-unfolding of each occurrence, including copies. -/
def unfolded (T : ℝ) (i : Copies T) := ActualZeroDiscrepancy.smoothCount (copyOrdinate T i)

/-- Squared modulus of the exponential sum, in real coordinates. -/
def traceSq (T u : ℝ) : ℝ :=
  (∑ i : Copies T, Real.cos (2 * Real.pi * u * unfolded T i)) ^ 2 +
  (∑ i : Copies T, Real.sin (2 * Real.pi * u * unfolded T i)) ^ 2

theorem traceSq_eq_sum (T u : ℝ) :
    traceSq T u = ∑ i : Copies T, ∑ j : Copies T,
      Real.cos (2 * Real.pi * u * (unfolded T i - unfolded T j)) := by
  classical
  simp only [traceSq, mul_sub, Real.cos_sub, Finset.sum_add_distrib, pow_two,
    Finset.sum_mul_sum]

def smoothedTrace (T R : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 * traceSq T (R * t)

theorem smoothedTrace_eq_sum (T R : ℝ) :
    smoothedTrace T R = ∑ i : Copies T, ∑ j : Copies T,
      band (Real.pi * R * (unfolded T i - unfolded T j)) := by
  classical
  let f (i j : Copies T) (t : ℝ) :=
    4 * (1 - t) ^ 3 * Real.cos (2 * (Real.pi * R * (unfolded T i - unfolded T j)) * t)
  have h (i j : Copies T) : Continuous (f i j) := by unfold f; fun_prop
  have hi (i : Copies T) : Continuous (fun t => ∑ j, f i j t) :=
    continuous_finsetSum _ (fun j _ => h i j)
  have he (t : ℝ) : 4 * (1 - t) ^ 3 * traceSq T (R * t) = ∑ i, ∑ j, f i j t := by
    simp only [traceSq_eq_sum, Finset.mul_sum, f]
    simp only [mul_left_comm, mul_assoc, mul_comm]
  unfold smoothedTrace
  simp_rw [he, band_eq_cosine]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro i _
  exact intervalIntegral.integral_finsetSum (fun j _ => (h i j).intervalIntegrable 0 1)

/-- The signed discrepancy of a single cubic window, retaining the analytic diagonal. -/
def windowError (T R : ℝ) :=
  smoothedTrace T R - analyticPairCount T - (Ncount 0 T : ℝ) * triangleReference R

def pairError (T R : ℝ) := (4 * windowError T (2 * R) - windowError T R) / 3

def pairEnergy (T R : ℝ) := ∑ i : Copies T, ∑ j : Copies T,
  Real.sinc (Real.pi * R * (unfolded T i - unfolded T j)) ^ 4

theorem smoothedTrace_sub (T R : ℝ) :
    4 * smoothedTrace T (2 * R) - smoothedTrace T R = 3 * pairEnergy T R := by
  classical
  simp only [smoothedTrace_eq_sum, pairEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib,
    show ∀ y : ℝ, Real.pi * (2 * R) * y = 2 * (Real.pi * R * y) by intro; ring, four_band_sub]

theorem pairError_eq (T R : ℝ) :
    pairError T R = pairEnergy T R - analyticPairCount T - (Ncount 0 T : ℝ) * pairReference R := by
  unfold pairError windowError pairReference
  linear_combination (smoothedTrace_sub T R) / 3

def otherPairs (T R : ℝ) : ℝ := by
  classical
  exact ∑ i : Copies T, ∑ j : Copies T, if copyOrdinate T i = copyOrdinate T j then 0 else
    Real.sinc (Real.pi * R * (unfolded T i - unfolded T j)) ^ 4

theorem otherPairs_nonneg (T R : ℝ) : 0 ≤ otherPairs T R := by
  classical
  unfold otherPairs
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

theorem pairEnergy_split (T R : ℝ) :
    pairEnergy T R = (actualCollision T : ℝ) + otherPairs T R := by
  classical
  unfold pairEnergy actualCollision occurrenceCollision otherPairs
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : copyOrdinate T i = copyOrdinate T j
  · simp [h, unfolded]
  · simp [h]

/-- The exact signed identity separates coincident distinct roots and the
different-height remainder after subtracting all copies of the same root. -/
theorem pairError_split (T R : ℝ) :
    pairError T R = (distinctZeroCollision T : ℝ) + otherPairs T R -
      (Ncount 0 T : ℝ) * pairReference R := by
  rw [pairError_eq, pairEnergy_split, collision_eq_analytic_add_distinctZeroCollision, Nat.cast_add]
  ring

theorem reference_at_cubic_scale {R : ℝ} (hR : 1 ≤ R) :
    R ^ 3 * pairReference R = 1 / 6 - 1 / (20 * R) := by
  have hp : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  rw [pairReference_eq hR]
  field_simp

/-- A signed upper estimate at a single scale certifies the entire finite prefix. -/
theorem critical_of_cubic_error {T R : ℝ} (hR : 1 ≤ R) (hs : R ^ 3 = (Ncount 0 T : ℝ))
    (hu : pairError T R ≤ 11 / 6) : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  intro ρ hρ
  by_contra hn
  have ht : (2 : ℝ) ≤ distinctZeroCollision T := by
    exact_mod_cast two_le_distinctZeroCollision_of_off_line hρ hn
  rw [pairError_split, ← hs, reference_at_cubic_scale hR] at hu
  have hp : 0 < 1 / (20 * R) := by positivity
  linarith only [ht, hu, otherPairs_nonneg T R, hp]

/-- The sole hypothesis is the quantitative moving GUE pair comparison.
The two windows extend to cyclic frequency 2R. -/
theorem rh_of_cubic_formFactor_error
    (hu : ∃ᶠ T : ℝ in atTop, ∃ R : ℝ, 1 ≤ R ∧ R ^ 3 = (Ncount 0 T : ℝ) ∧
      pairError T R ≤ 11 / 6) : RiemannHypothesis := by
  apply (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp
  intro T ρ hρ
  obtain ⟨U, hU, R, hR, hs, he⟩ := frequently_atTop.mp hu T
  obtain ⟨hz, hp, hh⟩ := mem_cutoff.mp hρ
  exact critical_of_cubic_error hR hs he ρ (mem_cutoff.mpr ⟨hz, hp, hh.trans hU⟩)

/--
info: 'RiemannResearch.Analysis.GUECubicFormFactor.rh_of_cubic_formFactor_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_cubic_formFactor_error

private theorem cutoff_subset {s t : ℝ} (h : s ≤ t) : cutoff s ⊆ cutoff t := by
  intro ρ hρ
  obtain ⟨hz, hp, hh⟩ := mem_cutoff.mp hρ
  exact mem_cutoff.mpr ⟨hz, hp, hh.trans h⟩

private theorem sum_copy (t : ℝ) (f : ℂ → ℝ) :
    (∑ i : Copies t, f i.1.1) = ∑ ρ ∈ cutoff t, (zeroMult ρ : ℝ) * f ρ := by
  classical
  simp [Copies, Fintype.sum_sigma, ← Finset.sum_attach (cutoff t) (fun ρ => (zeroMult ρ : ℝ) * f ρ)]

private theorem sum_copy_mono {s t : ℝ} (h : s ≤ t) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i : Copies s, f i.1.1) ≤ ∑ i : Copies t, f i.1.1 := by
  rw [sum_copy s f, sum_copy t f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset h)
    (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hf x))

theorem pairEnergy_monotone (R : ℝ) : Monotone (fun t => pairEnergy t R) := by
  classical
  let u := fun x : ℂ => ActualZeroDiscrepancy.smoothCount x.im
  let k := fun x y : ℂ => Real.sinc (Real.pi * R * (u x - u y)) ^ 4
  have hk (x y : ℂ) : 0 ≤ k x y := by unfold k; positivity
  intro s t h
  have hr (x : ℂ) := sum_copy_mono h (k x) (hk x)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun (i : Copies s) _ => hr i.1.1)).trans
    (sum_copy_mono h (fun x => ∑ j : Copies t, k x j.1.1)
      (fun x => Finset.sum_nonneg (fun j _ => hk x j.1.1)))

theorem pairError_integrable (R a b : ℝ) :
    IntervalIntegrable (fun t => pairError t R) volume a b := by
  have ha : Monotone (fun t : ℝ => (analyticPairCount t : ℝ)) := by
    intro s t h
    simp only [Nat.cast_le, analyticPairCount_eq_sum_sq]
    exact Finset.sum_le_sum_of_subset (cutoff_subset h)
  have hn : Monotone (fun t : ℝ => (Ncount 0 t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Ncount_mono le_rfl h)
  simp_rw [pairError_eq]
  exact ((pairEnergy_monotone R).intervalIntegrable.sub ha.intervalIntegrable).sub
    (hn.intervalIntegrable.mul_const _)

/-- Sample the physical cutoff uniformly in (T,2T), with one bandwidth
held fixed throughout the average and the full prefix at each cutoff. -/
def dyadicError (T R : ℝ) :=
  ∫ t, pairError t R ∂AriasRodgersHeight.heightMeasure T

private theorem exists_cutoff_of_dyadic_upper {T R : ℝ} (hp : 0 < T) (hr : 1 ≤ R)
    (hs : R ^ 3 = (Ncount 0 (2 * T) : ℝ)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (2 * T))
    (hu : (∫ t, f t ∂AriasRodgersHeight.heightMeasure T) ≤ 11 / 6) :
    ∃ t ∈ Set.Icc T (2 * T), f t + (Ncount 0 t : ℝ) * pairReference R < 2 := by
  have hv := reference_at_cubic_scale hr
  have hd : 0 < 1 / (20 * R) := by positivity
  have hd' : 1 / (20 * R) ≤ (1 : ℝ) / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hm : 0 ≤ pairReference R :=
    nonneg_of_mul_nonneg_right (by linarith only [hv, hd']) (by positivity : 0 < R ^ 3)
  by_contra! hn
  let c := 11 / 6 + 1 / (20 * R)
  have hl : ∀ t ∈ Set.Icc T (2 * T), c ≤ f t := by
    intro t ht
    have hc : (Ncount 0 t : ℝ) ≤ R ^ 3 := by
      rw [hs]
      exact Nat.cast_le.mpr (Ncount_mono le_rfl ht.2)
    have hval := (mul_le_mul_of_nonneg_right hc hm).trans_eq hv
    dsimp [c]
    linarith only [hval, hn t ht]
  have hi := intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T)
    intervalIntegrable_const hf hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [AriasRodgersHeight.expected_eq_intervalMean hp, div_le_iff₀ hp] at hu
  have hh : c ≤ 11 / 6 := (mul_le_mul_iff_right₀ hp).mp (by linarith only [hi, hu])
  dsimp [c] at hh
  linarith only [hd, hh]

theorem critical_of_dyadic_error {T R : ℝ} (hp : 0 < T) (hr : 1 ≤ R)
    (hs : R ^ 3 = (Ncount 0 (2 * T) : ℝ)) (hu : dyadicError T R ≤ 11 / 6) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  obtain ⟨t, ht, hv⟩ := exists_cutoff_of_dyadic_upper hp hr hs (pairError_integrable R _ _) hu
  intro ρ hρ
  by_contra hn
  have htwo : (2 : ℝ) ≤ distinctZeroCollision t := by
    exact_mod_cast two_le_distinctZeroCollision_of_off_line (cutoff_subset ht.1 hρ) hn
  rw [pairError_split] at hv
  linarith only [hv, htwo, otherPairs_nonneg t R]

/-- A single signed estimate on arbitrarily large dyadic averages implies RH. -/
theorem rh_of_dyadic_cubic_formFactor_error
    (hu : ∃ᶠ T : ℝ in atTop, ∃ R : ℝ, 1 ≤ R ∧ R ^ 3 = (Ncount 0 (2 * T) : ℝ) ∧
      dyadicError T R ≤ 11 / 6) : RiemannHypothesis := by
  apply (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp
  intro T ρ hρ
  obtain ⟨U, hU, R, hR, hs, he⟩ := frequently_atTop.mp hu (max T 1)
  exact critical_of_dyadic_error (zero_lt_one.trans_le ((le_max_right _ _).trans hU)) hR hs he
    ρ (cutoff_subset ((le_max_left _ _).trans hU) hρ)

/--
info: 'RiemannResearch.Analysis.GUECubicFormFactor.rh_of_dyadic_cubic_formFactor_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_dyadic_cubic_formFactor_error

/-- Uses only occurrence labels and their ordinates. The diagonal is N. -/
def ordinateError (T R : ℝ) :=
  pairEnergy T R - Ncount 0 T - (Ncount 0 T : ℝ) * pairReference R

theorem ordinateError_eq_trace (T R : ℝ) :
    ordinateError T R = (4 * smoothedTrace T (2 * R) - smoothedTrace T R) / 3 -
      (Ncount 0 T : ℝ) * (1 + pairReference R) := by
  rw [smoothedTrace_sub, ordinateError]
  ring

def dyadicOrdinateError (T R : ℝ) :=
  ∫ t, ordinateError t R ∂AriasRodgersHeight.heightMeasure T

/-- An upper bound using only the ordinates gives simplicity as well as criticality. -/
theorem simple_critical_of_dyadic_ordinate_error {T R : ℝ} (hp : 0 < T) (hr : 1 ≤ R)
    (hs : R ^ 3 = (Ncount 0 (2 * T) : ℝ)) (hu : dyadicOrdinateError T R ≤ 11 / 6) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  have hn : Monotone (fun t : ℝ => (Ncount 0 t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Ncount_mono le_rfl h)
  have hi : IntervalIntegrable (fun t => ordinateError t R) volume T (2 * T) :=
    ((pairEnergy_monotone R).intervalIntegrable.sub hn.intervalIntegrable).sub
      (hn.intervalIntegrable.mul_const _)
  obtain ⟨t, ht, hv⟩ := exists_cutoff_of_dyadic_upper hp hr hs hi hu
  rw [ordinateError, pairEnergy_split] at hv
  have he : (actualCollision t : ℝ) < (Ncount 0 t : ℝ) + 2 :=
    by linarith only [hv, otherPairs_nonneg t R]
  have he' : actualCollision t < Ncount 0 t + 2 := by exact_mod_cast he
  have hc := actualCollision_eq_count_add_excess t
  obtain ⟨k, hk⟩ := actualCollision_sub_count_even t
  have hh : actualCollision t = Ncount 0 t := by omega
  exact fun ρ hρ => (actualCollision_eq_count_iff t).mp hh ρ (cutoff_subset ht.1 hρ)

/-- Direct GUE target depending exclusively on the chronological ordinates. -/
theorem rh_and_simple_of_dyadic_ordinate_error
    (hu : ∃ᶠ T : ℝ in atTop, ∃ R : ℝ, 1 ≤ R ∧ R ^ 3 = (Ncount 0 (2 * T) : ℝ) ∧
      dyadicOrdinateError T R ≤ 11 / 6) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
  intro H
  obtain ⟨T, hT, R, hr, hs, hh⟩ := frequently_atTop.mp hu (max H 1)
  refine ⟨T, (le_max_left _ _).trans hT, (zeroInteriorGapCount_eq_zero_iff T).mpr ?_⟩
  exact simple_critical_of_dyadic_ordinate_error
    (zero_lt_one.trans_le ((le_max_right _ _).trans hT)) hr hs hh

/--
info: 'RiemannResearch.Analysis.GUECubicFormFactor.rh_and_simple_of_dyadic_ordinate_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_and_simple_of_dyadic_ordinate_error

end RiemannResearch.Analysis.GUECubicFormFactor
