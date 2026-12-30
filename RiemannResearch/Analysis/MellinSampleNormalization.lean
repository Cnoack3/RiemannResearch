import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gaussian normalization for the actual positive zeta ordinates

This supplies the two normalization hypotheses from the proof of Theorem B
of Christian Noack's *Mellin sampling at zeta ordinates*. The cumulative
Riemann--von Mangoldt estimate and its consequences here are unconditional.
-/

noncomputable section
open Filter MeasureTheory

namespace RiemannResearch.Analysis.MellinSampleGaussian

open Zeta23
open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ThreePrimeFirstGap
open RiemannResearch.Analysis.DyadicZeroWasserstein

/-- Direct consequence of the actual cumulative Riemann--von Mangoldt
estimate, retaining multiplicity at both endpoints. -/
theorem sqrt_window_count_log :
    ∀ᶠ R : ℝ in atTop,
      Real.sqrt R * Real.log R / 32 ≤
        (Ncount 0 (R + Real.sqrt R) : ℝ) - (Ncount 0 R : ℝ) := by
  obtain ⟨C,hC,hrvm⟩ := actual_cumulativeRvM
  obtain ⟨t,ht⟩ := eventually_atTop.mp hrvm
  filter_upwards [eventually_ge_atTop t, eventually_gt_atTop (1 : ℝ),
    eventually_ge_atTop ((96*C)^2),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log (2 * Real.pi)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2)]
    with R hRt hR hC' hL₁ hL₂
  let U := R + Real.sqrt R
  have hr : 0 < R := by linarith
  have hp := Real.sqrt_pos.mpr hr
  have hsq := Real.sq_sqrt hr.le
  have hs : 96 * C ≤ Real.sqrt R := by nlinarith
  have hU : R < U := by dsimp [U]; linarith
  have hu : U ≤ 2*R := by dsimp [U]; nlinarith
  have hlog := (Real.log_le_log (hr.trans hU) hu)
  rw [Real.log_mul (by norm_num) hr.ne'] at hlog
  have hlog' : Real.log U ≤ 2 * Real.log R := by linarith
  obtain ⟨s,hsm,hd⟩ := exists_hasDerivAt_eq_slope countMain
    RiemannResearch.Analysis.DyadicZeroWasserstein.slope hU
    (fun v hv => (countMain_deriv (hr.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => countMain_deriv (hr.trans hv.1))
  have hmain : countMain U - countMain R =
      Real.sqrt R * RiemannResearch.Analysis.DyadicZeroWasserstein.slope s := by
    rw [show U - R = Real.sqrt R by dsimp [U]; ring] at hd
    linarith only [(eq_div_iff hp.ne').mp hd]
  have hslope : Real.log R / 16 ≤
      RiemannResearch.Analysis.DyadicZeroWasserstein.slope s := by
    unfold RiemannResearch.Analysis.DyadicZeroWasserstein.slope
    rw [Real.log_div (hr.trans hsm.1).ne' (by positivity)]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have h := Real.log_le_log hr hsm.1.le
    nlinarith only [h,hL₁,mul_nonneg (Real.log_pos hR).le
      (sub_nonneg.mpr Real.pi_lt_four.le)]
  have ha := (abs_le.mp (ht R hRt)).2
  have hb := (abs_le.mp (ht U (hRt.trans hU.le))).1
  unfold countError at ha hb
  change Real.sqrt R * Real.log R / 32 ≤ (Ncount 0 U : ℝ) - _
  linarith only [ha,hb,hmain,mul_le_mul_of_nonneg_left hlog' hC,
    mul_le_mul_of_nonneg_left hslope hp.le, mul_le_mul_of_nonneg_right hs (Real.log_pos hR).le]

theorem actual_mass_lower_log :
    ∀ᶠ R : ℝ in atTop, Real.sqrt R * Real.log R / 32 * Real.exp (-(1 / 2)) ≤ mass ordinate R := by
  filter_upwards [sqrt_window_count_log,eventually_gt_atTop (0 : ℝ)] with R hcnt hR
  let I := Finset.Ico (Ncount 0 R) (Ncount 0 (R + Real.sqrt R))
  have hm : Ncount 0 R ≤ Ncount 0 (R + Real.sqrt R) :=
    Ncount_mono le_rfl (le_add_of_nonneg_right (Real.sqrt_nonneg R))
  have hc : Real.sqrt R * Real.log R / 32 ≤ (I.card : ℝ) := by
    simpa only [I, Nat.card_Ico, Nat.cast_sub hm] using hcnt
  calc
    Real.sqrt R * Real.log R / 32 * Real.exp (-(1 / 2)) ≤
        ∑ _j ∈ I, Real.exp (-(1 / 2)) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(1/2))).le
    _ ≤ ∑ j ∈ I, weight R (ordinate j) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
      have ht : R < ordinate j := lt_of_not_ge fun h =>
        (not_lt_of_ge h₁) ((ordinate_le_iff_count j R).mp h)
      have hu := (ordinate_le_iff_count j (R + Real.sqrt R)).mpr h₂
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ht.le)
        (show ordinate j - R ≤ Real.sqrt R by linarith) 2
      rw [Real.sq_sqrt hR.le] at hsq
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0 < 2 * R)).mpr
      linarith
    _ ≤ mass ordinate R := (MellinSamplePositive.weight_sum R hR).sum_le_tsum I
      (fun _ _ => (Real.exp_pos _).le)


theorem actual_mass_lower :
    ∀ᶠ R : ℝ in atTop, Real.sqrt R ≤ mass ordinate R := by
  filter_upwards [actual_mass_lower_log,
    Real.tendsto_log_atTop.eventually_ge_atTop (32 * Real.exp (1 / 2))] with R hm hL
  apply le_trans _ hm
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg R)]


/-- Reflection at the origin introduces an exponentially small error. -/
theorem reflected_tail (hpos : ∀ j, 0 < ordinate j)
    (hexp : Summable fun j => Real.exp (-ordinate j / 4)) {R : ℝ} (hR : 0 < R) (y : Reading) :
    |∑' j, weight R (-ordinate j) * sample (ordinate j) y| ≤
      Real.exp (-(1/2)*R) * ∑' j, Real.exp (-ordinate j / 4) := by
  have h (j : ℕ) : ‖weight R (-ordinate j) * sample (ordinate j) y‖ ≤
      Real.exp (-(1/2)*R) * Real.exp (-ordinate j / 4) := by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < weight R (-ordinate j) from Real.exp_pos _)]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.abs_cos_le_one (ordinate j * phase y))).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    field_simp
    nlinarith [mul_pos hR (hpos j)]
  have hs := hexp.mul_left (Real.exp (-(1/2)*R))
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (hs.of_norm_bounded h).norm).trans
    ((hs.of_norm_bounded h).norm.tsum_le_tsum h hs)


theorem phase_lower (y : Reading) : 12 ≤ phase y := by
  have h := Real.log_le_log (show 0 < shift from Real.exp_pos _)
    (show shift ≤ shift + (y : ℝ) by linarith [y.property.1])
  unfold shift at h
  rw [Real.log_exp] at h
  unfold phase shift
  linarith [Real.pi_gt_three]

theorem shifted_exponent {R Y : ℝ} (hR : 4 ≤ R) (hY : R/2 ≤ Y)
    (hu : Y ≤ R/2 + 2) (y : Reading) :
    Y^2 / (2*R) - phase y * Y ≤ -5*R := by
  have hp : 0 ≤ Y := by linarith
  have h₁ : Y^2 / (2*R) ≤ Y / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*R)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show Y ≤ R by linarith) hp]
  linarith [mul_le_mul_of_nonneg_right (phase_lower y) hp]

/-- Absolute Gaussian envelope for the digamma residues at i(1/2+2j). -/
def residue (R : ℝ) (y : Reading) (j : ℕ) : ℝ :=
  let v : ℝ := 1/2 + 2*(j:ℝ)
  Real.exp (-R/2 + v^2/(2*R) - phase y * v)

theorem residue_sum {R Y : ℝ} (hR : 4 ≤ R) (hY : Y ≤ R/2+2)
    (y : Reading) (J : Finset ℕ) (hJ : ∀ j ∈ J, (1:ℝ)/2 + 2*(j:ℝ) < Y) :
    (∑ j ∈ J, residue R y j) ≤ Real.exp (-R/2) * (1 - Real.exp (-1))⁻¹ := by
  have hh (j : ℕ) (hj : j ∈ J) :
      residue R y j ≤ Real.exp (-R/2) * Real.exp (-1)^j := by
    let v : ℝ := 1/2 + 2*(j:ℝ)
    have hv : v < Y := hJ j hj
    have hp : 0 < v := by dsimp [v]; positivity
    have he : v^2 / (2*R) ≤ v / 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 2*R)).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show v ≤ R by linarith) hp.le]
    rw [← Real.exp_nat_mul, ← Real.exp_add, residue, Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right (phase_lower y) hp.le
    dsimp [v] at he hm
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))]
  exact mul_le_mul_of_nonneg_left (h.sum_le_tsum J (fun i _ => by positivity)) (Real.exp_pos _).le

theorem shifted_integral_factor {R Y : ℝ} (hR : 4 ≤ R) (hY : R/2 ≤ Y)
    (hu : Y ≤ R/2 + 2) (y : Reading) :
    Real.sqrt R * Real.log R * Real.exp (Y^2 / (2*R) - phase y * Y) ≤
      Real.exp (-R/2) := by
  have hp : 0 < R := by linarith
  have hs : Real.sqrt R ≤ R := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg R]
  have hl : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hp]
  have he : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  calc
    _ ≤ Real.exp R * Real.exp R * Real.exp (-5*R) :=
      mul_le_mul (mul_le_mul (hs.trans he) (hl.trans he)
        (Real.log_nonneg (by linarith)) (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (shifted_exponent hR hY hu y))
        (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

theorem zero_frequency_factor {R : ℝ} (hR : 4 ≤ R) (y : Reading) :
    Real.sqrt R * Real.exp (-(R / 2) * (phase y)^2) ≤ Real.exp (-R/2) := by
  have hp : 0 < R := by linarith
  have hs : Real.sqrt R ≤ R := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg R]
  have he : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  apply (mul_le_mul_of_nonneg_right (hs.trans he) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) (phase_lower y) 2
  linarith [mul_le_mul_of_nonneg_left h₁ hp.le]


/-- The remaining explicit-formula input, stated directly for the
positive list of actual ordinates with multiplicities. -/
def ActualGaussianFormulaBound : Prop :=
  ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop, ∀ y : Reading,
      |∑' i, weight R (ordinate i) * sample (ordinate i) y| ≤
        K * Real.exp (-c * R) + K * Real.sqrt R * ∑' n, primeTerm R y n


/-- An explicit-formula estimate before arithmetic or contour decay is applied.
The two sums on the left are the two packets in the even test function.
On the right one retains the pole, the integral at frequency zero, the
shifted contour, all crossed residues, and the absolute prime sum. -/
def GuinandWeilEnvelope : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∀ y : Reading, ∃ (Y : ℝ) (J : Finset ℕ),
    R/2 ≤ Y ∧ Y ≤ R/2 + 2 ∧ (∀ j ∈ J, (1:ℝ)/2 + 2*(j:ℝ) < Y) ∧
    |(∑' i, weight R (ordinate i) * sample (ordinate i) y) +
      (∑' i, weight R (-ordinate i) * sample (ordinate i) y)| ≤
      K * (Real.exp (-R/2) + Real.sqrt R * Real.exp (-(R/2) * (phase y)^2) +
        Real.sqrt R * Real.log R * Real.exp (Y^2 / (2*R) - phase y * Y) +
        (∑ j ∈ J, residue R y j)) +
      K * Real.sqrt R * ∑' n, primeTerm R y n

theorem bound_of_envelope (hpos : ∀ j, 0 < ordinate j)
    (hexp : Summable fun j => Real.exp (-ordinate j / 4))
    (h : GuinandWeilEnvelope) : ActualGaussianFormulaBound := by
  obtain ⟨K,hK,hf⟩ := h
  let D : ℝ := (1 - Real.exp (-1))⁻¹
  let L : ℝ := ∑' j, Real.exp (-ordinate j / 4)
  let B := K * (3 + D) + L
  have hD : 0 ≤ D := inv_nonneg.mpr
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).le)
  have hL : 0 ≤ L := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hb : K ≤ B := by unfold B; nlinarith
  refine ⟨B,1/2,hK.trans hb,by norm_num,?_⟩
  filter_upwards [hf,eventually_ge_atTop (4 : ℝ)] with R hR hr y
  obtain ⟨Y,J,hY,hu,hJ,h⟩ := hR y
  have he := reflected_tail hpos hexp (show 0 < R by linarith) y
  have hs := shifted_integral_factor hr hY hu y
  have hz := zero_frequency_factor hr y
  have hr' := residue_sum hr hu y J hJ
  have hpr : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg R)) hpr
  have hh := abs_sub
    ((∑' i, weight R (ordinate i) * sample (ordinate i) y) +
      (∑' i, weight R (-ordinate i) * sample (ordinate i) y))
    (∑' i, weight R (-ordinate i) * sample (ordinate i) y)
  rw [add_sub_cancel_right] at hh
  rw [show -(1/2)*R = -R/2 by ring] at he ⊢
  unfold B L D at hw ⊢
  linarith only [hh,h,he,hw,mul_le_mul_of_nonneg_left hs hK,
    mul_le_mul_of_nonneg_left hz hK,mul_le_mul_of_nonneg_left hr' hK]

theorem actual_comparison (h : ActualGaussianFormulaBound) :
    GaussianComparison ordinate := by
  obtain ⟨K,c,hK,hc,hf⟩ := h
  refine ⟨K,c,hK,hc,?_⟩
  filter_upwards [hf,actual_mass_lower,eventually_gt_atTop (0 : ℝ)] with R hw hm hR
  exact ⟨MellinSamplePositive.weight_sum R hR,hm,hw⟩

theorem actual_signed_average_decay (h : ActualGaussianFormulaBound) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, ∀ (μ ν : Measure Reading),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        |average ordinate R (fun t => readingMean μ t - readingMean ν t)| ≤
          K * Real.exp (-c * R) :=
  signed_average_decay (actual_comparison h)

end RiemannResearch.Analysis.MellinSampleGaussian
