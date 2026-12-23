import RiemannResearch.Analysis.PrimePhasePassageSchedules
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualRationalFMZRate

/-!
# Prime characters on the full square-root logarithmic band

Equation (2) of RH/PrimePhasePassageAirySheet.md, with every zero occurrence
retained. The rational contour remainder and the proved slope-one Selberg
density bound replace the log-log loss in the smaller passage band.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimePhasePassage
open ActualZeroOrdinate ActualPrimeTorusFMZ PrimeTorusHaar

theorem rational_sqrt_band :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      rationalModeWeight n m ≤ 1 + Real.sqrt (Real.log T) →
      ‖centeredRationalOrdinate T n m / (Ncount 0 T : ℂ)‖ ≤ C / Real.log T := by
  obtain ⟨B,hB,hbound⟩ :=
    eventually_centeredRationalOrdinate_remainder_rate zero_lt_one uniformSelbergDensity_one
  refine ⟨(4*B+1)*(16*Real.pi), by positivity, ?_⟩
  filter_upwards [hbound, eventually_count_ge_log, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hmode hcount hT hlog n m hn hm hw
  have hTp : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hπ := Real.pi_pos
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have h1 := norm_sub_le (centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m)
    (-rationalFMZMain n m)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
  have hr := hmode n m hn hm
  have hmain := rationalFMZMain_norm_le_one hn hm
  have ht : ‖centeredRationalOrdinate T n m / (T:ℂ)‖ ≤ 4*B+1 := by
    have hw' : 0 ≤ rationalModeWeight n m := by unfold rationalModeWeight; positivity
    have hs : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hlog
    have hsq := pow_le_pow_left₀ hw' (hw.trans (show 1 + Real.sqrt (Real.log T)
      ≤ 2 * Real.sqrt (Real.log T) by linarith)) 2
    rw [mul_pow, Real.sq_sqrt hL.le] at hsq
    have hu : B / Real.log T * rationalModeWeight n m ^ 2 ≤ 4 * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hB.le]
    linarith only [h1, hr, hmain, hu]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp, div_le_iff₀ hTp] at ht
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hN hL]
  have hcount' : T * Real.log T ≤ (16*Real.pi) * (Ncount 0 T : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 16*Real.pi by positivity)
    field_simp at h
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right ht hL.le,
    mul_le_mul_of_nonneg_left hcount' (by linarith : 0 ≤ 4*B+1)]

/-- Uniform over all finite prime sets and all nonzero modes within the budget. -/
theorem uniform_character :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ (J : ℝ), J * (∑ p ∈ P, Real.log p) ≤ Real.sqrt (Real.log T) →
      ∀ k : P → ℤ, k ≠ 0 → (∀ p, |(k p : ℝ)| ≤ J) →
        ‖sampleFunctional P T (character k) / (Ncount 0 T : ℂ)‖ ≤ C / Real.log T := by
  obtain ⟨C,hC,h⟩ := rational_sqrt_band
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT P hP J hJ k hk hb
  let a : ℕ → ℤ := fun p => if h : p ∈ P then k ⟨p,h⟩ else 0
  have he : (fun p : P => a p) = k := by funext p; simp [a]
  have hw : primeModeWeight P a ≤ 1 + Real.sqrt (Real.log T) := by
    rw [primeModeWeight_eq P a hP]
    apply add_le_add_right
    refine le_trans ?_ hJ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_
      (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
    simpa [a,hp] using hb ⟨p,hp⟩
  have ht := hT (PrimePhaseTorus.primeNumerator P a) (PrimePhaseTorus.primeDenominator P a)
    (PrimePhaseTorus.primeProduct_pos _ _ hP) (PrimePhaseTorus.primeProduct_pos _ _ hP) hw
  rw [← centered_character_eq_rational P a hP T, he, haarIntegral_character_eq, if_neg hk,
    mul_zero, sub_zero] at ht
  exact ht

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.uniform_character' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_character

end RiemannResearch.Analysis.PrimePhasePassage
