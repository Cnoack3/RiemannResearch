import RiemannResearch.Analysis.PrimeBoundaryMaskSliding
import RiemannResearch.Analysis.PrimeBoundaryMaskAverage
import RiemannResearch.Analysis.PrimeBoundaryMaskMesh

/-!
# Finite multiplicity averages and regularity of moving endpoints

The exceptional centers are confined to the two translates of each
zero height in the fixed cutoff. The clipped zero sum is integrable and
averages to the full, positive cutoff mass.
-/

noncomputable section
open Complex Set MeasureTheory Zeta23
open scoped BigOperators
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

/-- An indexed indicator formula for the sliding multiplicity-weighted zero sum. -/
def slidingZeros (u h A B c : ℝ) : ℂ :=
  ∑ ρ ∈ (zerosIn_finite A B).toFinset,
    (Ioc (ρ.im - h) (ρ.im + h)).indicator
      (fun x => (zeroMult ρ : ℂ) * correctedWeight u h x ρ) c

/-- Only finitely many centers meet a zero on either moving edge. -/
theorem ae_avoid_shifted_cutoff (B h : ℝ) :
    ∀ᵐ c : ℝ ∂volume, ∀ ρ ∈ cutoff B, c ≠ ρ.im - h ∧ c ≠ ρ.im + h := by
  apply (Filter.eventually_all_finset (cutoff B)).mpr
  intro ρ _
  exact ((volume : Measure ℝ).ae_ne _).and ((volume : Measure ℝ).ae_ne _)

theorem regular_clipped_ends {A B h c : ℝ} (hA : 0 < A) (hab : A ≤ B) (hh : 0 ≤ h)
    (hc : c ∈ Icc (A - h) (B + h))
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B)
    (havoid : ∀ ρ ∈ cutoff B, c ≠ ρ.im - h ∧ c ≠ ρ.im + h) :
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ lower A h c) ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ upper B h c) := by
  have hlo : A ≤ lower A h c := le_max_left _ _
  have hhi : upper B h c ≤ B := min_le_left _ _
  have hord := clipped_order hab hh hc
  constructor
  · intro ρ hz he
    have hm : ρ ∈ cutoff B := mem_cutoff.mpr
      ⟨hz, he.symm ▸ hA.trans_le hlo, he.symm ▸ hord.trans hhi⟩
    have hf := havoid ρ hm
    rcases le_total A (c - h) with h | h
    · rw [lower, max_eq_right h] at he
      exact hf.2 (by linarith)
    · rw [lower, max_eq_left h] at he
      exact hgoodA ρ hz he
  · intro ρ hz he
    have hm : ρ ∈ cutoff B := mem_cutoff.mpr
      ⟨hz, he.symm ▸ hA.trans_le (hlo.trans hord), he.symm ▸ hhi⟩
    have hf := havoid ρ hm
    rcases le_total B (c + h) with h | h
    · rw [upper, min_eq_left h] at he
      exact hgoodB ρ hz he
    · rw [upper, min_eq_right h] at he
      exact hf.1 (by linarith)

/-- At every nonexceptional center, the indicator convention agrees with the
actual open-left, closed-right zero window of the argument principle. -/
theorem slidingZeros_eq_window {A B h c : ℝ} (hA : 0 ≤ A)
    (havoid : ∀ ρ ∈ cutoff B, c ≠ ρ.im - h ∧ c ≠ ρ.im + h) (u : ℝ) :
    slidingZeros u h A B c = ∑ ρ ∈ (zerosIn_finite (lower A h c) (upper B h c)).toFinset,
      (zeroMult ρ : ℂ) * correctedWeight u h c ρ := by
  classical
  let W := (zerosIn_finite A B).toFinset
  have he : (zerosIn_finite (lower A h c) (upper B h c)).toFinset =
      W.filter (fun ρ => c ∈ Ioc (ρ.im - h) (ρ.im + h)) := by
    ext ρ
    simp only [W, Set.Finite.mem_toFinset, Finset.mem_filter]
    change (IsNontrivialZero ρ ∧ lower A h c < ρ.im ∧ ρ.im ≤ upper B h c) ↔
      (IsNontrivialZero ρ ∧ A < ρ.im ∧ ρ.im ≤ B) ∧ (ρ.im - h < c ∧ c ≤ ρ.im + h)
    unfold lower upper
    rw [max_lt_iff, le_min_iff]
    constructor
    · rintro ⟨hz, ⟨ha, hl⟩, hb, hr⟩
      have hρ := havoid ρ (mem_cutoff.mpr ⟨hz, hA.trans_lt ha, hb⟩)
      exact ⟨⟨hz, ha, hb⟩, lt_of_le_of_ne (by linarith) (Ne.symm hρ.1), by linarith⟩
    · rintro ⟨⟨hz, ha, hb⟩, hl, hr⟩
      have hρ := havoid ρ (mem_cutoff.mpr ⟨hz, hA.trans_lt ha, hb⟩)
      exact ⟨hz, ⟨ha, by linarith [lt_of_le_of_ne hr hρ.2]⟩, hb, by linarith⟩
  rw [he, Finset.sum_filter]
  unfold slidingZeros
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : c ∈ Ioc (ρ.im - h) (ρ.im + h) <;> simp [h]

/-- Norm-integrability and exact, complex-valued integral of the finite zero side. -/
theorem slidingZeros_integral {u h A B : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 ≤ A) (hAB : A ≤ B) :
    IntervalIntegrable (slidingZeros u h A B) volume (A - h) (B + h) ∧
      (∫ c in A - h..B + h, slidingZeros u h A B c) =
        ((2 * h * (cutoffMass B u - cutoffMass A u) : ℝ) : ℂ) := by
  classical
  let W := (zerosIn_finite A B).toFinset
  let v (ρ : ℂ) (c : ℝ) := (zeroMult ρ : ℂ) * correctedWeight u h c ρ
  let J := Ioc (A - h) (B + h)
  let C (ρ : ℂ) := Ioc (ρ.im - h) (ρ.im + h)
  have hJ : A - h ≤ B + h := by linarith
  have hv (ρ : ℂ) : Continuous (v ρ) := by
    unfold v correctedWeight
    fun_prop
  have hi (ρ : ℂ) : Integrable ((C ρ).indicator (v ρ)) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact ((hv ρ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he (ρ : ℂ) (hρ : ρ ∈ W) :
      (∫ c in A - h..B + h, (C ρ).indicator (v ρ) c) =
        ((2 * h * ((zeroMult ρ : ℝ) * mark u (ρ.re - 1 / 2)) : ℝ) : ℂ) := by
    have hz : ρ ∈ zerosIn A B := (zerosIn_finite A B).mem_toFinset.mp hρ
    have hsub : C ρ ⊆ J := by
      intro c hc
      exact ⟨by linarith [hc.1, hz.2.1], by linarith [hc.2, hz.2.2]⟩
    rw [intervalIntegral.integral_of_le hJ, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    change (∫ c in C ρ ∩ J, v ρ c) = _
    rw [inter_eq_left.mpr hsub]
    change (∫ c in Ioc (ρ.im - h) (ρ.im + h), v ρ c) = _
    rw [← intervalIntegral.integral_of_le (by linarith : ρ.im - h ≤ ρ.im + h)]
    unfold v
    rw [intervalIntegral.integral_const_mul, center_average_correctedWeight hu hh hband]
    push_cast
    ring
  have hs : ∀ c, slidingZeros u h A B c = ∑ ρ ∈ W, (C ρ).indicator (v ρ) c := fun _ => rfl
  constructor
  · change IntervalIntegrable (fun c => slidingZeros u h A B c) volume (A-h) (B+h)
    simp_rw [hs]
    have hf : (∑ ρ ∈ W, (C ρ).indicator (v ρ)) =
        (fun c => ∑ ρ ∈ W, (C ρ).indicator (v ρ) c) := by
      funext c
      simp only [Finset.sum_apply]
    rw [← hf]
    exact IntervalIntegrable.sum W (fun ρ _ => (hi ρ).intervalIntegrable)
  · simp_rw [hs]
    rw [intervalIntegral.integral_finsetSum (fun ρ _ => (hi ρ).intervalIntegrable),
      cutoffMass_sub_eq_window hA hAB, Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl he

end RiemannResearch.Analysis.PrimeBoundaryMask
