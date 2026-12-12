import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import RiemannResearch.Analysis.ConjugatePowerDefect

/-!
# A sign test for pairs of Gaussian prime readings

The normalized main terms disappear in the determinant. The finite
conjugate-pair identity detects a fixed off-line zero in every late block,
with no choice of a leading orbit and no minimum-gap input. The two-sided
comparison with the actual primes is proved analytically in HeatPrimeTest.md
and TwoScalePrimeSign.md. It is an explicit premise of the prime transfer.
The one-sided determinant sign itself is open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate DiskPowerDetection MontgomeryFormFactor ConjugatePowerDefect

/-- A signed comparison, uniform up to twice the testing horizon.
The constant half accounts for prime squares. -/
def SquareComparison (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 2*k^4 →
    |P k m - 2 * trace k m - 1 / 2| ≤ 1 / 16

/-- The determinant of the two-scale moment matrix is nonnegative. -/
def TwoScaleSign (P : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k^4 → P k m ^ 2 ≤ P k (2*m)

private theorem trace_tiny_of_RH (h : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → |trace k m| ≤ 1 / 64 := by
  have hline :=
    (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mpr h
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)^2 / 4) atTop atTop from
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0:ℝ) < 4))).const_mul 32
  simp only [Function.comp_def, mul_zero, pow_one] at hs
  filter_upwards [short_count, hs.eventually_lt_const zero_lt_one] with k hn hk
  intro m hm
  let b := Real.exp (-((k:ℝ)^2 / 4))
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ha (c : Copies (2*(k:ℝ))) : |(heatAtom k c.1.1 ^ m).re| ≤ b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    have hz := c.1.2
    have hi := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
    have hu : ‖heatAtom k c.1.1‖ ≤ b := by
      rw [heatAtom_norm, hline _ _ hz]
      unfold b
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ c.1.1.im^2 by nlinarith)
        (sq_nonneg (k:ℝ))]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hu.trans hb))).trans hu
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
  have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  unfold b
  linarith only [mul_le_mul_of_nonneg_right hnr (Real.exp_pos (-((k:ℝ)^2 / 4))).le, hk]


theorem eventually_twoScaleSign_of_RH {P : ℕ → ℕ → ℝ}
    (hs : SquareComparison P) (h : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, TwoScaleSign P k := by
  filter_upwards [hs,trace_tiny_of_RH h] with k hk ht
  have hb (m : ℕ) (hm : 0 < m) (hM : m ≤ 2*k^4) :
      2 / 5 ≤ P k m ∧ P k m ≤ 3 / 5 := by
    obtain ⟨a,b⟩ := abs_le.mp (hk m hm hM)
    obtain ⟨c,d⟩ := abs_le.mp (ht m hm)
    constructor <;> linarith
  intro m hm hM
  obtain ⟨a,b⟩ := hb m hm (by omega)
  have hd := (hb (2*m) (by omega) (by omega)).1
  nlinarith only [hd,mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 3/5 + P k m by linarith)]

theorem twoScaleSign_fails {P : ℕ → ℕ → ℝ} (hs : SquareComparison P)
    {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) (hρ : 1 / 2 < ρ.re) :
    ∀ᶠ k : ℕ in atTop, ¬TwoScaleSign P k := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [hs,short_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 1, hh.eventually_ge_atTop 200] with k hs' hn hk hk' hu
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  let z := fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1
  have hl : 100 * ((Fintype.card (Copies (2*(k:ℝ))) : ℝ) + 1) < ‖z a‖ := by
    change _ < ‖heatAtom k ρ‖
    rw [card_copies, heatAtom_norm]
    dsimp only [c] at hu
    have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', hnr, mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  obtain ⟨m,hm,hM,hbad⟩ := power_defect z a hl
  rw [card_copies] at hM
  have hm4 : m ≤ k^4 := by
    have hsq := Nat.pow_le_pow_left hn 2
    nlinarith only [hsq,hM,sq_nonneg (Ncount 0 (2*(k:ℝ)))]
  have hb (r : ℕ) (hr : 0 < r) (hr' : r ≤ 2*k^4) :
      |P k r - 2 * trace k r| ≤ 1 := by
    obtain ⟨a₁,a₂⟩ := abs_le.mp (hs' r hr hr')
    exact abs_le.mpr (by constructor <;> linarith only [a₁,a₂])
  intro hgood
  exact (hbad (P k) (hb m hm (by omega)) (hb (2*m) (by omega) (by omega))).not_ge
    (hgood m hm hm4)

/-- A single limit of blocks, with arbitrary gaps allowed between tests. -/
theorem cofinal_twoScaleSign_iff_RH {P : ℕ → ℕ → ℝ} (hs : SquareComparison P) :
    (∃ᶠ k : ℕ in atTop, TwoScaleSign P k) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro T z hz
    have hb (w : ℂ) (hw : w ∈ cutoff T) : w.re ≤ 1 / 2 := by
      by_contra! hd
      obtain ⟨_,h₁,h₂⟩ := (h.and_eventually (twoScaleSign_fails hs hw hd)).exists
      exact h₂ h₁
    have hr := hb _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hr
    linarith only [hr,hb z hz]
  · exact fun h => (eventually_twoScaleSign_of_RH hs h).frequently

theorem cofinal_trace_twoScaleSign_iff_RH :
    (∃ᶠ k : ℕ in atTop, TwoScaleSign (fun k m => 2 * trace k m + 1 / 2) k) ↔
      RiemannHypothesis := by
  apply cofinal_twoScaleSign_iff_RH
  exact Filter.Eventually.of_forall (fun _ _ _ _ => by
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    norm_num)

theorem cofinal_prime_twoScaleSign_iff_RH (hs : SquareComparison primeReading) :
    (∃ᶠ k : ℕ in atTop, TwoScaleSign primeReading k) ↔ RiemannHypothesis :=
  cofinal_twoScaleSign_iff_RH hs

/-- The uncentered Gaussian sum at one scale. -/
def gaussianPrimeSum (k m : ℕ) : ℝ :=
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  (∑ p ∈ (Finset.Icc 2 ⌊Real.exp (2*n)⌋₊).filter Nat.Prime,
    Real.log p * Real.exp (-((Real.log p - n)^2) / a)) / Real.sqrt (Real.pi * a)

def gaussianMain (k m : ℕ) : ℝ :=
  Real.exp ((m:ℝ) * (k:ℝ)^4 + (m:ℝ) * (k:ℝ)^2 / 4)

private def gaussianScale (k m : ℕ) : ℝ :=
  Real.exp ((m:ℝ) * (k:ℝ)^4 / 2 + (m:ℝ) * (k:ℝ)^2 / 16)

theorem prime_sign_iff (k m : ℕ) :
    primeReading k m ^ 2 ≤ primeReading k (2*m) ↔
      gaussianPrimeSum k m ^ 2 + gaussianPrimeSum k (2*m) ≤
        2 * gaussianMain k m * gaussianPrimeSum k m := by
  have he : gaussianMain k (2*m) = gaussianMain k m ^ 2 := by
    unfold gaussianMain
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hr : gaussianScale k (2*m) = gaussianScale k m ^ 2 := by
    unfold gaussianScale
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hp : 0 < gaussianScale k m := Real.exp_pos _
  have h (r : ℕ) : primeReading k r =
      (gaussianMain k r - gaussianPrimeSum k r) / gaussianScale k r := rfl
  rw [h m, h (2*m), he, hr, div_pow, div_le_div_iff_of_pos_right (pow_pos hp 2)]
  constructor <;> intro hh <;> linarith only [hh]

theorem cofinal_gaussian_prime_sign_iff_RH (hs : SquareComparison primeReading) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^4 →
      gaussianPrimeSum k m ^ 2 + gaussianPrimeSum k (2*m) ≤
        2 * gaussianMain k m * gaussianPrimeSum k m) ↔ RiemannHypothesis := by
  simpa only [TwoScaleSign, prime_sign_iff] using cofinal_prime_twoScaleSign_iff_RH hs

#print axioms cofinal_gaussian_prime_sign_iff_RH

#print axioms cofinal_trace_twoScaleSign_iff_RH
#print axioms cofinal_prime_twoScaleSign_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
