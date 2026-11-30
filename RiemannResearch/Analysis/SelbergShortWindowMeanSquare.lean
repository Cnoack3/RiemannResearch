import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryGapTailDensity
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.MicroscopicWindowTailVariance
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.HighMomentTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Untranslated mean square and the actual microscopic window count

Selberg's unconditional unshifted mean-square approximation is recorded in
D. Goldston, *Notes on pair correlation of zeros and prime numbers*, Theorem 8
(10.5), https://arxiv.org/pdf/math/0412313. The translation estimates below
are finite interval inequalities. The comparison uses actual multiplicities,
the exact smooth-count discrepancy and the repository's fixed-width clipping
identity. No moment of the shifted zeta argument is an input. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.HighMomentTransfer ActualZeroDiscrepancy

/-- Both endpoint errors of a short increment are bounded by the same
unshifted squared error on the enclosing interval. -/
theorem shifted_error_le_unshifted (f : ℝ → ℝ) (hf : Continuous f)
    {T h : ℝ} (hh : 0 ≤ h) (hhT : h ≤ T) :
    evenMoment (fun t => discrepancy (t + h) - f (t + h)) 1 0 T ≤
      evenMoment (fun t => discrepancy t - f t) 1 0 (2 * T) := by
  let g := fun t : ℝ => ‖discrepancy t - f t‖ ^ (2 * 1 : ℕ)
  have hT := hh.trans hhT
  have hi : IntervalIntegrable g volume 0 (2 * T) := by
    simpa [g] using discrepancy_sub_continuous_shift_pow_intervalIntegrable f hf 0 0 (2 * T) (2 * 1)
  change (∫ t in (0 : ℝ)..T, g (t + h)) ≤ ∫ t in (0 : ℝ)..(2 * T), g t
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact intervalIntegral.integral_mono_interval hh (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t => by dsimp [g]; positivity) hi

/-- A finite-height three-term estimate. The error budget is an ordinary
untranslated squared error; the only increment budget is for the continuous
approximating function. -/
theorem discrepancy_increment_of_unshifted_l2 (f : ℝ → ℝ) (hf : Continuous f)
    {T h U V : ℝ} (hh : 0 ≤ h) (hhT : h ≤ T)
    (hp : evenMoment (fun t => f (t + h) - f t) 1 0 T ≤ T * U)
    (he : evenMoment (fun t => discrepancy t - f t) 1 0 (2 * T) ≤ T * V) :
    (∫ t in (0 : ℝ)..T, (discrepancy (t + h) - discrepancy t) ^ 2) ≤
      3 * T * (U + 2 * V) := by
  have h0 := shifted_error_le_unshifted f hf (h := 0) le_rfl (hh.trans hhT)
  simp only [add_zero] at h0
  have h1 := (shifted_error_le_unshifted f hf hh hhT).trans he
  have h2 := h0.trans he
  have h3 := increment_evenMoment_le_continuous_approximation f hf h 0 T
    (hh.trans hhT) 1 le_rfl
  norm_num only at h3
  have hn : evenMoment (fun t => discrepancy (t + h) - discrepancy t) 1 0 T =
      ∫ t in (0 : ℝ)..T, (discrepancy (t + h) - discrepancy t) ^ 2 := by
    simp [evenMoment, Real.norm_eq_abs, sq_abs]
  rw [←hn]
  linarith only [h3, h1, h2, hp]

/-- A uniform untranslated error budget and a sublinear prime-polynomial
increment budget at cofinally many fixed widths supply the actual count
premise. No simultaneous moving-width estimate is required. -/
theorem cofinalWindowUpper_of_unshifted_approximation
    (P : ℝ → ℝ → ℝ) (hp : ∀ T, Continuous (P T)) {V : ℝ}
    (hS : ∀ᶠ T : ℝ in atTop,
      evenMoment (fun t => discrepancy t - P T t) 1 0 (2 * T) ≤ T * V)
    (hpoly : ∀ η : ℝ, 0 < η → ∀ B : ℝ, ∃ R : ℝ, B ≤ R ∧
      ∀ᶠ T : ℝ in atTop, let h := R / (Real.log T / (2 * Real.pi))
        evenMoment (fun t => P T (t + h) - P T t) 1 0 T ≤ T * (η * R)) :
    CofinalShortWindowSecondMomentUpper := by
  intro ε hε B
  obtain ⟨R, hR, he⟩ := hpoly (ε / 6) (by positivity)
    (max (max 1 B) (2 * (6 * V + 1) / ε))
  have hB : B ≤ R := (le_max_right 1 B).trans ((le_max_left _ _).trans hR)
  have hR1 : 1 ≤ R := (le_max_left 1 B).trans ((le_max_left _ _).trans hR)
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hbudget : 2 * (6 * V + 1) ≤ R * ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans hR)
  refine ⟨R, hB, ?_⟩
  have hU := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hR0).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he, hS, hU, eventually_gt_atTop (max R 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.pi)] with T hE hS' herr hT hl
  let L := Real.log T / (2 * Real.pi)
  have hTp : 0 < T := zero_lt_one.trans ((le_max_right _ _).trans_lt hT)
  have hL : 1 ≤ L := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by simpa using hl)
  have hL0 := zero_lt_one.trans_le hL
  have hh : 0 ≤ R / L := div_nonneg hR0 hL0.le
  have hhT : R / L ≤ T := (div_le_self hR0 hL).trans ((le_max_left _ _).trans hT.le)
  have hs := discrepancy_increment_of_unshifted_l2 (P T) (hp T) hh hhT hE hS'
  have hd : pureArgumentWidthMoment T R ≤ 3 * ((ε / 6) * R + 2 * V) := by
    apply (div_le_iff₀ hTp).mpr
    change (∫ t in (0 : ℝ)..T, (discrepancy (t + R / L) - discrepancy t) ^ 2) ≤ _
    linarith only [hs]
  change unfoldedWindowEnergy T R ≤ R ^ 2 + ε * R
  linarith only [hd, herr, hbudget]

/-- Selberg's unconditional estimate in the cumulative, exact gamma-discrepancy
normalization. An additive constant in the choice of argument is absorbed by
the squared-error constant. This is the sole external hypothesis below. -/
def UnshiftedSelbergMeanSquare : Prop :=
  ∃ V : ℝ, ∀ᶠ T : ℝ in atTop,
    evenMoment (fun t => discrepancy t -
      MicroscopicSelbergPrimeTrace.polynomial (MicroscopicSelbergPrimeTrace.primeCutoff (2 * T)) t)
      1 0 (2 * T) ≤ T * V

/-- The prime increment uses the native Dirichlet mean-value bound and the
elementary prime harmonic sum at the fixed widths k³. Only the untranslated
Selberg approximation for the actual zeta discrepancy is supplied externally. -/
theorem shortWindowSecondMomentUpper_of_selberg_unshifted (hs : UnshiftedSelbergMeanSquare) :
    ShortWindowSecondMomentUpper := by
  obtain ⟨V, hV⟩ := hs
  obtain ⟨C, hC, hprime⟩ := MicroscopicSelbergPrimeTrace.eventually_prime_increment_cube
  apply MicroscopicWindowTailVariance.cofinalShortWindowUpper_iff_shortWindowUpper.mp
  let P := fun T : ℝ => MicroscopicSelbergPrimeTrace.polynomial
    (MicroscopicSelbergPrimeTrace.primeCutoff (2 * T))
  have hcP (T : ℝ) : Continuous (P T) := by
    unfold P MicroscopicSelbergPrimeTrace.polynomial
    fun_prop
  apply cofinalWindowUpper_of_unshifted_approximation P hcP hV
  intro η hη B
  let k : ℝ := max (max 1 B) (C / η)
  have hk : 1 ≤ k := (le_max_left 1 B).trans (le_max_left _ _)
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hB : B ≤ k := (le_max_right 1 B).trans (le_max_left _ _)
  have hk2 : 1 ≤ k ^ 2 := by nlinarith only [sq_nonneg (k - 1), hk]
  have hk3 : k ≤ k ^ 3 := by nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk2)]
  have hc : C ≤ η * k := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  refine ⟨k ^ 3, hB.trans hk3, ?_⟩
  filter_upwards [hprime k hk, eventually_ge_atTop (0 : ℝ)] with T hp hT
  have h : T * C * k ^ 2 ≤ T * (η * k ^ 3) := calc
    _ ≤ T * (η * k) * k ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hT) (sq_nonneg k)
    _ = _ := by ring
  simpa only [P, evenMoment, Nat.reduceMul, Real.norm_eq_abs, sq_abs] using hp.trans h

end RiemannResearch.Analysis.MontgomeryPositiveGap
