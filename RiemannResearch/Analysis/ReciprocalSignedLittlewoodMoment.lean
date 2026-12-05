import RiemannResearch.Analysis.ActualBGSTBVerticalLog
import RiemannResearch.Analysis.RightLogExcessSquare
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector

/-! # The signed Littlewood reading of squared horizontal displacement
The two horizontal logarithms are chosen once on the entire segment and
normalized at 2. The vertical logarithms and horizontal arguments are retained.
-/

noncomputable section
open Complex Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ReciprocalLittlewood
open ActualZeroOrdinate

/-- One branch of the horizontal zeta logarithm normalized at real part two. -/
def HorizontalLift (t : ℝ) (L : ℝ → ℂ) : Prop :=
  Continuous L ∧
    (∀ x ∈ Icc (1 / 2 : ℝ) 2, exp (L x) = riemannZeta (zetaLinePoint x t)) ∧
    L 2 = log (riemannZeta (zetaLinePoint 2 t))

private theorem right_regular {H T : ℝ} (hHT : H ≤ T) :
    zetaRegularRectangle H T 2 := by
  intro z hz
  have hg := (zetaLinePoint_mem_rectangle_iff (a := (2 : ℝ)) le_rfl hHT z).mp
    (rectangleBorder_subset_rectangle _ _ hz)
  exact riemannZeta_ne_zero_of_one_le_re (by linarith [hg.1])

private theorem regular_one : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ 1 := by
  intro ρ hρ he
  have hm : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hρ, by rw [he]; norm_num, he.le⟩
  rw [ActualZeroReciprocalConstant.cutoff_one_empty] at hm
  exact Finset.notMem_empty _ hm

/-- A degenerate rectangle at a regular ordinate gives a single lift on
the entire horizontal segment, including the critical endpoint. -/
theorem exists_horizontalLift {t : ℝ} (ht : 0 < t)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) : ∃ L, HorizontalLift t L := by
  have hreg : zetaRegularRectangle t t (1 / 2) := by
    intro z hz hzero
    have hg := (zetaLinePoint_mem_rectangle_iff (a := (1 / 2 : ℝ)) (by norm_num)
      (le_refl t) z).mp (rectangleBorder_subset_rectangle _ _ hz)
    exact hr z (positive_zero_in_strip hzero (lt_of_lt_of_le ht hg.2.2.1))
      (le_antisymm hg.2.2.2 hg.2.2.1)
  obtain ⟨B, U, hB, hU, hBe, hUe, hBb, hUb, hid⟩ :=
    zeta_adjacent_signed_littlewood ht (le_refl t) (a := (1 / 2 : ℝ)) (s := (2 : ℝ))
      le_rfl (by norm_num) le_rfl hreg (right_regular (le_refl t))
  exact ⟨B, hB, hBe, hBb⟩

private theorem border_coord {a H T : ℝ} {z : ℂ}
    (hz : z ∈ RectangleBorder (zetaLinePoint a H) (zetaLinePoint 2 T)) :
    z.im = H ∨ z.re = a ∨ z.im = T ∨ z.re = 2 := by
  simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff] at hz
  rcases hz with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
  · exact Or.inl (by simpa [zetaLinePoint] using h)
  · exact Or.inr (Or.inl (by simpa [zetaLinePoint] using h))
  · exact Or.inr (Or.inr (Or.inl (by simpa [zetaLinePoint] using h)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [zetaLinePoint] using h)))

/-- The left vertical of the Littlewood rectangle can hit a zero only at
one of finitely many real parts. The two horizontal ordinates are regular. -/
theorem regular_abscissa_ae {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    ∀ᵐ a : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 → zetaRegularRectangle 1 T a := by
  classical
  let bad := (cutoff T).image (fun ρ : ℂ => ρ.re)
  filter_upwards [bad.finite_toSet.countable.ae_notMem volume] with a hgood ha
  intro z hz hzero
  have hg := (zetaLinePoint_mem_rectangle_iff ha.2 hT z).mp
    (rectangleBorder_subset_rectangle _ _ hz)
  have hmem : z ∈ cutoff T := mem_cutoff_iff_zeta.mpr
    ⟨hzero, by linarith [hg.2.2.1], hg.2.2.2⟩
  have hnon := (mem_cutoff.mp hmem).1
  rcases border_coord hz with h | h | h | h
  · exact regular_one z hnon h
  · exact hgood (Finset.mem_image.mpr ⟨z, hmem, h⟩)
  · exact hr z hnon h
  · exact (riemannZeta_ne_zero_of_one_le_re (s := z) (by linarith)) hzero

private theorem excess_two (T : ℝ) : rightLogExcessWindow 1 T 2 = 0 := by
  classical
  unfold rightLogExcessWindow realSum
  apply Finset.sum_eq_zero
  intro z hz
  have hle : z.re - 2 ≤ 0 := by linarith [(mem_cutoff.mp hz).1.2.2]
  by_cases h : 1 < z.im <;> simp [h, max_eq_left hle]

private theorem lift_cap {t a : ℝ} {L K : ℝ → ℂ}
    (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hL : HorizontalLift t L) (hK : Continuous K)
    (heK : ∀ x ∈ Icc a 2, exp (K x) = riemannZeta (zetaLinePoint x t))
    (hbK : K 2 = log (riemannZeta (zetaLinePoint 2 t))) :
    (∫ x in a..2, (K x).im) = ∫ x in a..2, (L x).im := by
  have eqon : EqOn K L (Icc a 2) :=
    logLifts_eqOn_of_exp_eq isPreconnected_Icc hK.continuousOn hL.1.continuousOn
      (fun x hx => (heK x hx).trans (hL.2.1 x ⟨ha.1.trans hx.1, hx.2⟩).symm)
      (right_mem_Icc.mpr ha.2) (hbK.trans hL.2.2.symm)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha.2]
  exact fun x hx => congrArg Complex.im (eqon hx)

def signedReading (T : ℝ) (B U : ℝ → ℂ) (a : ℝ) : ℝ :=
  zetaVerticalLog 1 T a - zetaVerticalLog 1 T 2 +
    (∫ x in a..2, (U x).im) - (∫ x in a..2, (B x).im)

/-- The same normalized top and bottom logarithms give the signed reading
at almost every left abscissa. This avoids an integral of arbitrary choices. -/
theorem signedReading_ae {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    {B U : ℝ → ℂ} (hB : HorizontalLift 1 B) (hU : HorizontalLift T U) :
    ∀ᵐ a : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 →
      signedReading T B U a = 2 * Real.pi * rightLogExcessWindow 1 T a := by
  filter_upwards [regular_abscissa_ae hT hr] with a hreg ha
  obtain ⟨K, J, hK, hJ, heK, heJ, hbK, hbJ, hid⟩ :=
    zeta_adjacent_signed_littlewood (by norm_num : (0 : ℝ) < 1) hT
      ha.1 ha.2 (le_refl (2 : ℝ)) (hreg ha) (right_regular hT)
  rw [excess_two, sub_zero, lift_cap ha hU hJ heJ hbJ, lift_cap ha hB hK heK hbK] at hid
  exact hid.symm

/-- At every regular height, the integrated log-modulus and argument reading
is exactly pi times the energy of the right-of-line zeros. -/
theorem integrated_signedReading_eq {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    {B U : ℝ → ℂ} (hB : HorizontalLift 1 B) (hU : HorizontalLift T U) :
    (∫ a in (1 / 2 : ℝ)..2, signedReading T B U a) =
      Real.pi / 2 * horizontalEnergy T := by
  have high (ρ : ℂ) (hρ : ρ ∈ cutoff T) : 1 < ρ.im := by
    by_contra! hh
    have hmem := mem_cutoff.mpr ⟨(mem_cutoff.mp hρ).1, (mem_cutoff.mp hρ).2.1, hh⟩
    rw [ActualZeroReciprocalConstant.cutoff_one_empty] at hmem
    exact Finset.notMem_empty _ hmem
  have he : realSum T (fun ρ => if 1 < ρ.im ∧ (1:ℝ)/2 < ρ.re then (ρ.re-1/2)^2 else 0) =
      realSum T (fun ρ => if (1:ℝ)/2 < ρ.re then (ρ.re-1/2)^2 else 0) := by
    unfold realSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only [high ρ hρ, true_and]
  have href := weighted_horizontal_sq_eq_twice_right T (fun _ => 1)
  simp only [one_mul] at href
  change horizontalEnergy T = _ at href
  calc
    _ = ∫ a in (1 / 2 : ℝ)..2, 2 * Real.pi * rightLogExcessWindow 1 T a := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [signedReading_ae hT hr hB hU] with a hh hwin
      have ha : a ∈ Ioc (1 / 2 : ℝ) 2 := by
        rwa [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hwin
      exact hh ⟨ha.1.le, ha.2⟩
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_rightLogExcessWindow_eq_half_strict_sq 1 T (1/2) 2 (by norm_num) (by norm_num),
        he, href]
      ring

/-- An upper estimate cofinally smaller than every positive constant would
exclude every fixed off-line zero. This arithmetic upper estimate is open. -/
theorem cofinal_integrated_signedReading_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ ∃ B U : ℝ → ℂ,
        HorizontalLift 1 B ∧ HorizontalLift T U ∧
        (∫ a in (1/2 : ℝ)..2, signedReading T B U a) < ε) ↔ RiemannHypothesis := by
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · intro h H ρ hρ
    by_contra hne
    let e := (zeroMult ρ : ℝ)*(ρ.re-1/2)^2
    have hepos : 0 < e := mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hc : 0 < Real.pi / 2 := by positivity
    obtain ⟨T,hHT,hT,hreg,B,U,hB,hU,hs⟩ := h _ (mul_pos hc hepos) H
    have hρT := ActualZeroCoshMass.cutoff_subset_of_le hHT hρ
    have hlo : e ≤ horizontalEnergy T := Finset.single_le_sum
      (fun σ _ => mul_nonneg (Nat.cast_nonneg (zeroMult σ)) (sq_nonneg (σ.re-1/2))) hρT
    rw [integrated_signedReading_eq hT hreg hB hU] at hs
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hlo hc.le)) hs
  · intro h ε hε H
    obtain ⟨_, _, R, hR⟩ := WeilEF.good_heights_full_landau_strip
    obtain ⟨j, hj⟩ := exists_nat_gt (max H 1)
    let T := R j
    have hTH : max H 1 ≤ T := by dsimp [T]; linarith [(hR j).1]
    have hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T := by
      intro ρ hz hii
      exact ((hR j).2.2 ρ (Or.inl hii) (by linarith [hz.2.1]) (by linarith [hz.2.2])).1 hz.1
    have hT := (le_max_right H 1).trans hTH
    obtain ⟨B,hB⟩ := exists_horizontalLift (by norm_num : (0 : ℝ) < 1) regular_one
    obtain ⟨U,hU⟩ := exists_horizontalLift (by linarith : 0 < T) hr
    refine ⟨T, (le_max_left H 1).trans hTH, hT, hr, B, U, hB, hU, ?_⟩
    rw [integrated_signedReading_eq hT hr hB hU, (horizontalEnergy_eq_zero_iff T).mpr (h T), mul_zero]
    exact hε

#print axioms signedReading_ae
#print axioms integrated_signedReading_eq
#print axioms cofinal_integrated_signedReading_iff_RH
end RiemannResearch.Analysis.ReciprocalLittlewood
