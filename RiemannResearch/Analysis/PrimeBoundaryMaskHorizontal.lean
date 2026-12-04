import RiemannResearch.Analysis.PrimeBoundaryMaskSlidingZeros
import RiemannResearch.Analysis.PrimeBoundaryMaskHarmonics
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence

/-!
# Exact one-prime horizontal observable

Translate a fixed-width cell through all possible centers, retaining its
center when the cell is clipped. The corrected seven harmonics recover
every zero mark and separately cancel each complete vertical side.
The remaining signed horizontal average is real and equals the
unnormalized positive charge at every regular pair of heights.
-/

noncomputable section
open Complex Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

def slidingVertical (u h σ A B c : ℝ) : ℂ :=
  verticalOf (correctedWeight u h c) σ (lower A h c) (upper B h c)

def slidingHorizontal (u h A B c : ℝ) : ℂ :=
  horizontalOf (correctedWeight u h c) (lower A h c) (upper B h c)

/-- Mean of the full bottom-minus-top correction, normalized by the cell width. -/
def horizontalAverage (u h A B : ℝ) : ℂ :=
  (1 / (2 * (h : ℂ))) * ∫ c in A - h..B + h, slidingHorizontal u h A B c

private theorem continuousOn_edge_logDeriv {A B σ : ℝ} (hA : 0 < A) (hσ : σ = -1 ∨ σ = 2) :
    ContinuousOn (fun t : ℝ => logDeriv riemannZeta ((σ : ℂ) + t * I)) (Icc A B) := by
  intro t ht
  let s : ℂ := (σ : ℂ) + t * I
  have hi : 0 < s.im := by simpa [s] using hA.trans_le ht.1
  have ha := XiPrime.Hardy.analyticAt_riemannZeta (show s ≠ 1 by intro he; simp [he] at hi)
  have hz : riemannZeta s ≠ 0 := by
    intro he
    have hh := positive_zero_in_strip he hi
    have hre : s.re = σ := by simp [s]
    rcases hσ with h | h <;> linarith [hh.2.1, hh.2.2]
  exact ((XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt ha hz).comp
    (x := t) (f := fun r : ℝ => (σ : ℂ) + r * I) (by fun_prop)).continuousWithinAt

/-- The two complete vertical sides cancel separately after translation averaging. -/
theorem slidingVertical_integral_zero {u h A B σ : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 < A) (hAB : A ≤ B) (hσ : σ = -1 ∨ σ = 2) :
    IntervalIntegrable (slidingVertical u h σ A B) volume (A - h) (B + h) ∧
      (∫ c in A - h..B + h, slidingVertical u h σ A B c) = 0 := by
  let F (c t : ℝ) := correctedWeight u h c ((σ : ℂ) + t * I) *
    logDeriv riemannZeta ((σ : ℂ) + t * I)
  have hc : Continuous (fun p : ℝ × ℝ => correctedWeight u h p.1 ((σ : ℂ) + p.2 * I)) := by
    unfold correctedWeight
    fun_prop
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      ((Icc (A - h) (B + h)).prod (Icc A B)) := hc.continuousOn.mul
    ((continuousOn_edge_logDeriv hA hσ).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  obtain ⟨hi, he⟩ := clipped_integral_fubini hAB hh.le F hF
  have hz (t : ℝ) : (∫ c in t - h..t + h, F c t) = 0 := by
    unfold F
    rw [intervalIntegral.integral_mul_const, center_integral_correctedWeight_edge hu hh hband hσ,
      zero_mul]
  simp_rw [hz] at he
  rw [intervalIntegral.integral_zero] at he
  constructor
  · exact hi.const_mul _
  · unfold slidingVertical verticalOf
    rw [intervalIntegral.integral_const_mul]
    change (1 / (2 * Real.pi) : ℂ) * (∫ c in A - h..B + h,
      ∫ t in lower A h c..upper B h c, F c t) = 0
    rw [he, mul_zero]

/-- Integrability of the signed horizontal observable and its exact finite-height integral.
Near-zero horizontal crossings are controlled by the a.e. argument principle. -/
theorem slidingHorizontal_integral {u h A B : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    IntervalIntegrable (slidingHorizontal u h A B) volume (A - h) (B + h) ∧
      (∫ c in A - h..B + h, slidingHorizontal u h A B c) =
        ((2 * h * (cutoffMass B u - cutoffMass A u) : ℝ) : ℂ) := by
  let J := Ioc (A - h) (B + h)
  have hJ : A - h ≤ B + h := by linarith
  have hae : slidingHorizontal u h A B =ᵐ[volume.restrict J]
      (fun c => slidingZeros u h A B c - slidingVertical u h 2 A B c +
        slidingVertical u h (-1) A B c) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [ae_avoid_shifted_cutoff B h] with c havoid hc
    have hc' : c ∈ Icc (A - h) (B + h) := ⟨hc.1.le, hc.2⟩
    obtain ⟨hlo, hhi⟩ := regular_clipped_ends hA hAB hh.le hc' hgoodA hgoodB havoid
    have hw := window_eq_four_sides_of (A := lower A h c) (B := upper B h c)
      (hA.trans_le (le_max_left _ _)) (clipped_order hAB hh.le hc') hlo hhi (correctedWeight u h c)
        (differentiable_correctedWeight u h c)
    rw [slidingZeros_eq_window hA.le havoid u, hw]
    unfold slidingVertical slidingHorizontal
    ring
  obtain ⟨hiZ, hZ⟩ := slidingZeros_integral hu hh hband hA.le hAB
  obtain ⟨hiR, hR⟩ := slidingVertical_integral_zero hu hh hband hA hAB (Or.inr rfl)
  obtain ⟨hiL, hL⟩ := slidingVertical_integral_zero hu hh hband hA hAB (Or.inl rfl)
  have hIntZ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mp hiZ
  have hIntR := (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mp hiR
  have hIntL := (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mp hiL
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mpr
    exact ((hIntZ.sub hIntR).add hIntL).congr hae.symm
  · rw [intervalIntegral.integral_of_le hJ] at hZ hR hL ⊢
    rw [integral_congr_ae hae]
    dsimp only [J]
    have hadd := integral_add (hIntZ.sub hIntR) hIntL
    simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub hIntZ hIntR, hZ, hR, hL, sub_zero, add_zero]

theorem horizontalAverage_eq_cutoffMass_sub {u h A B : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    horizontalAverage u h A B = ((cutoffMass B u - cutoffMass A u : ℝ) : ℂ) := by
  rw [horizontalAverage, (slidingHorizontal_integral hu hh hband hA hAB hgoodA hgoodB).2]
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp

/-- The signed horizontal average is exactly real and nonnegative on every regular window. -/
theorem horizontalAverage_real_nonneg {u h A B : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    (horizontalAverage u h A B).im = 0 ∧ 0 ≤ (horizontalAverage u h A B).re := by
  rw [horizontalAverage_eq_cutoffMass_sub hu hh hband hA hAB hgoodA hgoodB,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl,sub_nonneg.mpr (cutoffMass_monotone u hAB)⟩

/-- At almost every allowable center, the complete horizontal side equals
the seven original Landau corrections at the true prime powers. -/
theorem slidingHorizontal_eq_primePower_ae {A B h : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hh : 0 ≤ h)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (p : ℕ) :
    ∀ᵐ c : ℝ ∂volume.restrict (Ioc (A-h) (B+h)), slidingHorizontal (Real.log p) h A B c =
      ∑ k ∈ Finset.range 7, harmonicCoefficient (Real.log p) h c k *
        horizontalLandauCorrection (lower A h c) (upper B h c) (Real.log ((p^k : ℕ) : ℝ)) := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [ae_avoid_shifted_cutoff B h] with c havoid hc
  have hc' : c ∈ Icc (A-h) (B+h) := ⟨hc.1.le,hc.2⟩
  obtain ⟨hlo,hhi⟩ := regular_clipped_ends hA hAB hh hc' hgoodA hgoodB havoid
  have hl : 0 < lower A h c := hA.trans_le (le_max_left _ _)
  exact corrected_prime_horizontal_eq hl (hl.trans_le (clipped_order hAB hh hc')) hlo hhi p h c

/-- The complete signed harmonic sum may be integrated directly. -/
theorem horizontalAverage_eq_primePower_integral {A B h : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hh : 0 ≤ h)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (p : ℕ) :
    horizontalAverage (Real.log p) h A B = (1/(2*(h:ℂ))) *
      ∫ c in A-h..B+h, ∑ k ∈ Finset.range 7, harmonicCoefficient (Real.log p) h c k *
        horizontalLandauCorrection (lower A h c) (upper B h c) (Real.log ((p^k : ℕ) : ℝ)) := by
  unfold horizontalAverage
  rw [intervalIntegral.integral_of_le (by linarith : A-h ≤ B+h),
    intervalIntegral.integral_of_le (by linarith : A-h ≤ B+h)]
  exact congrArg _ (integral_congr_ae
    (slidingHorizontal_eq_primePower_ae hA hAB hh hgoodA hgoodB p))

/-- The exact remaining cofinal upper bound, using a fixed prime frequency and fixed cell width. -/
theorem cofinal_horizontalAverage_small_iff_RH {u h A : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ (horizontalAverage u h A T).re < ε) ↔
        RiemannHypothesis := by
  have hregA (ρ : ℂ) (hz : IsNontrivialZero ρ) : ρ.im ≠ A := by
    intro he
    have hρ : ρ ∈ cutoff A := mem_cutoff.mpr ⟨hz, he.symm ▸ hA, he.le⟩
    simp [hb] at hρ
  have hbase : cutoffMass A u = 0 := by simp [cutoffMass, realSum, hb]
  have hmass (T : ℝ) (hT : A ≤ T) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
      (horizontalAverage u h A T).re = cutoffMass T u := by
    rw [horizontalAverage_eq_cutoffMass_sub hu.le hh hband hA hT hregA hreg, Complex.ofReal_re,
      hbase, sub_zero]
  constructor
  · intro h
    apply (cofinal_cutoffMass_small_iff_RH hu).mp
    intro ε hε B
    obtain ⟨T, hBT, hAT, hR, hT⟩ := h ε hε B
    exact ⟨T, hBT, hmass T hAT hR ▸ hT⟩
  · intro h ε hε B
    have hall : ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 :=
      (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
        MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mpr h
    obtain ⟨T, hT, hreg⟩ := RvM.exists_goodHeight (max B A)
    have hAT := (le_max_right B A).trans hT.1
    refine ⟨T, (le_max_left B A).trans hT.1, hAT, hreg, ?_⟩
    rw [hmass T hAT hreg, (cutoffMass_eq_zero_iff hu T).mpr (hall T)]
    exact hε

/-- One explicit width works for every prime p, using only the frequencies k log p, 0≤k≤6. -/
theorem prime_horizontalAverage_small_iff_RH {p : ℕ} (hp : p.Prime) {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
        (horizontalAverage (Real.log p) (1 / (12 * Real.log p)) A T).re < ε) ↔
      RiemannHypothesis := by
  have hu := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  apply cofinal_horizontalAverage_small_iff_RH hu (by positivity) _ hA hb
  have he : 6 * Real.log p * (1 / (12 * Real.log p)) = (1 / 2 : ℝ) := by
    field_simp [hu.ne'] <;> ring
  rw [he]
  linarith [Real.pi_gt_three]

/-- A common fixed baseline below the first positive zero works simultaneously
for every genuine prime. -/
def CofinalPrimeHorizontalSmall (A : ℝ) (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
      (horizontalAverage (Real.log p) (1 / (12 * Real.log p)) A T).re < ε

theorem exists_common_prime_baseline :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ cutoff A = ∅ ∧
      ∀ p : ℕ, p.Prime → (CofinalPrimeHorizontalSmall A p ↔ RiemannHypothesis) := by
  obtain ⟨A,hA,hA1,hbase⟩ := exists_empty_lower_landau_cutoff
  exact ⟨A,hA,hA1,hbase,fun _ hp => prime_horizontalAverage_small_iff_RH hp hA hbase⟩

#print axioms slidingVertical_integral_zero
#print axioms slidingHorizontal_integral
#print axioms prime_horizontalAverage_small_iff_RH

end RiemannResearch.Analysis.PrimeBoundaryMask
