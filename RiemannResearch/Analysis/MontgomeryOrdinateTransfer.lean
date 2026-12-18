import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.GUEGapRigidity
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact transfer to ordinates, with labels retained

Sources: RH editions of Montgomery pair correlation, §2, the band-edge
paper, (2), and the zero tuple and modular phase notes. Cf. Baluyot,
Goldston, Suriajaya and Turnage-Butterbaugh, https://arxiv.org/abs/2306.04799.
No asymptotic formula for the complex pair sum is assumed for the transfer.
-/

noncomputable section
open Zeta23 MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate
open MontgomeryPoisson ZeroOrdinate FMZQuantitativeEndpoint

def onLine (T : ℝ) := ∀ ρ ∈ cutoff T, ρ.re = 1 / 2

theorem onLine_of_rh (rh : RiemannHypothesis) (T : ℝ) : onLine T :=
  fun _ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1

theorem horizontal_vanish {T : ℝ} (h : onLine T) :
    horizontalEnergy T = 0 ∧ GUEGapRigidity.distinctExcess T = 0 :=
  ⟨(horizontalEnergy_eq_zero_iff T).mpr h,
    (GUEGapRigidity.distinctExcess_eq_zero_iff T).mpr h⟩

/-- Exact even at a repeated root and with arbitrary label weights. -/
theorem tilt_vanish {T : ℝ} (h : onLine T) (a : Copies T → ℝ) (s : ℝ) :
    (∑ i : Copies T, a i * Real.exp (s * |i.1.1.re - 1 / 2|)) = ∑ i, a i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h _ i.1.2]

theorem strict_tail_empty {T : ℝ} (h : onLine T) {s : ℝ} (hs : 0 ≤ s) :
    ∀ i : Copies T, ¬ s < |i.1.1.re - 1 / 2| := by
  intro i
  simpa [h _ i.1.2] using hs

theorem root_difference {T : ℝ} (h : onLine T) (i j : Copies T) :
    i.1.1 - j.1.1 = ((copyOrdinate T i - copyOrdinate T j : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [copyOrdinate, h _ i.1.2, h _ j.1.2]

def complexTerm (u : ℝ) (z : ℂ) : ℂ :=
  4 / (4 - z ^ 2) * Complex.exp ((u : ℂ) * z)

theorem complexTerm_eq {T : ℝ} (h : onLine T) (i j : Copies T) (u : ℝ) :
    complexTerm u (i.1.1 - j.1.1) =
      (cauchyWeight (copyOrdinate T i - copyOrdinate T j) : ℂ) *
        phase u (copyOrdinate T i - copyOrdinate T j) := by
  rw [root_difference h, complexTerm, mul_pow, Complex.I_sq, cauchyWeight, phase]
  push_cast
  rw [mul_neg_one, sub_neg_eq_add, mul_assoc]

/-- Test any collection of ordered pairs, allowing complex coefficients. -/
theorem weighted_pair_transfer {T : ℝ} (h : onLine T) (a : Copies T → Copies T → ℂ) (u : ℝ) :
    (∑ i, ∑ j, a i j * complexTerm u (i.1.1 - j.1.1)) =
      ∑ i, ∑ j, a i j * ((cauchyWeight (copyOrdinate T i - copyOrdinate T j) : ℂ) *
        phase u (copyOrdinate T i - copyOrdinate T j)) := by
  simp_rw [complexTerm_eq h]

def complexPairs (T u : ℝ) : ℂ :=
  ∑ i : Copies T, ∑ j : Copies T, complexTerm u (i.1.1 - j.1.1)

theorem pairs_exact {T : ℝ} (h : onLine T) (u : ℝ) :
    complexPairs T u = pairSum (copyOrdinate T) u := by
  unfold complexPairs pairSum
  simp_rw [complexTerm_eq h]

theorem pairs_gram {T : ℝ} (h : onLine T) (u : ℝ) :
    (complexPairs T u).im = 0 ∧ 0 ≤ (complexPairs T u).re ∧
      (complexPairs T u).re =
      ∫ s : ℝ, Real.exp (-2*|s|) * ‖∑ i : Copies T, phase (u+s) (copyOrdinate T i)‖^2 := by
  rw [pairs_exact h]
  exact ⟨pairSum_real _ _, pairSum_nonneg _ _, pairSum_gram _ _⟩

theorem factor_exact (rh : RiemannHypothesis) (T α : ℝ) :
    (complexPairs T (α * Real.log T)).re / (T * Real.log T / (2 * Real.pi)) =
      formFactor T α := by
  rw [pairs_exact (onLine_of_rh rh T), formFactor]

theorem cutoff_simple {T : ℝ} (h : onLine T) :
    actualCollision T < Ncount 0 T + 2 ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  have he := actualCollision_eq_count_add_excess T
  obtain ⟨k, hk⟩ := actualCollision_sub_count_even T
  constructor
  · intro hl ρ hρ
    have h0 : actualCollision T = Ncount 0 T := by omega
    exact ((actualCollision_eq_count_iff T).mp h0 ρ hρ).2
  · intro hs
    have h0 := (actualCollision_eq_count_iff T).mpr (fun ρ hρ => ⟨h ρ hρ, hs ρ hρ⟩)
    omega


/-- The relative loss is uniform in u. Only the absolute estimate needs a
band restriction. The peak protects the origin and the ramp protects the tail. -/
theorem peak_relative {L u C F : ℝ} (hL : 1 < L) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (h : |F - (L * Real.exp (-2 * u) + u / L)| ≤ C * (Real.exp (-2 * u) + 1 / L)) :
    |F - (L * Real.exp (-2 * u) + u / L)| ≤
      2 * C / Real.log L * (L * Real.exp (-2 * u) + u / L) := by
  have h₀ := zero_lt_one.trans hL
  have hl := Real.log_pos hL
  have hll : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos h₀]
  have hx := Real.exp_pos (-2 * u)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_right h hl.le).trans ?_
  rw [mul_assoc C, mul_comm (2 : ℝ) C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hp := mul_le_mul_of_nonneg_right hll hx.le
  rcases le_total (Real.log L) (2 * u) with hs | hs
  · have hd := div_le_div_of_nonneg_right hs h₀.le
    simp only [div_eq_mul_inv] at hd ⊢
    linarith [mul_pos h₀ hx]
  · have hb : 1 / L ≤ Real.exp (-2 * u) := by
      rw [one_div, ← Real.exp_log h₀, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hb hl.le, div_nonneg hu h₀.le]

/-- Every difference has unit phase modulus for every log-scale, even
with a repeated root. -/
theorem phase_modulus {T : ℝ} (h : onLine T) (u : ℝ) (i j : Copies T) :
    ‖Complex.exp ((u : ℂ) * (i.1.1 - j.1.1))‖ = 1 := by
  rw [root_difference h, Complex.norm_exp]
  simp

theorem disk_margin (rh : RiemannHypothesis) {ρ : ℂ} (hz : IsNontrivialZero ρ) (s : ℝ) :
    ‖(s : ℂ) - ρ‖ ^ 2 = s * (s - 1) + 1 / 4 + ρ.im ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, RH_implies_on_line rh hz]
  ring

/-- info: 'RiemannResearch.Analysis.MontgomeryFormFactor.weighted_pair_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_pair_transfer

/-- info: 'RiemannResearch.Analysis.MontgomeryFormFactor.pairs_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairs_gram

/-- info: 'RiemannResearch.Analysis.MontgomeryFormFactor.factor_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms factor_exact

/-- info: 'RiemannResearch.Analysis.MontgomeryFormFactor.peak_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peak_relative

/-- info: 'RiemannResearch.Analysis.MontgomeryFormFactor.cutoff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_simple

end RiemannResearch.Analysis.MontgomeryFormFactor
