import RiemannResearch.Analysis.ParetoJointPhase
import RiemannResearch.Analysis.ParetoCharacterTrace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed energy of an even Gauss row on a ternary orbit

Source: TP-06 signed energy question and DirichletFockKernel.md, §§6–7.
The two real coordinates diagonalize the ternary compression. On smaller
Gauss supports their difference still gives the signed form.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TernarySignedEnergy
open ParetoCharacterTrace ParetoJointPhase

def plus (ξ u : ℂ) : ℝ := 2 * (ξ*u).re ^ 2
def minus (ξ u : ℂ) : ℝ := 2 * (ξ*u).im ^ 2
def gap (ξ u : ℂ) : ℝ := plus ξ u - minus ξ u
def paired (ξ u v : ℂ) : ℝ := (gap ξ (u+v) - gap ξ (u-v))/2

theorem gap_eq (ξ u : ℂ) : gap ξ u = 2 * (ξ^2 * u^2).re := by
  rw [← mul_pow]
  simp only [gap, plus, minus, sq, Complex.mul_re]
  ring

theorem energy_sum (ξ u : ℂ) : plus ξ u + minus ξ u = 2 * ‖ξ*u‖^2 := by
  rw [plus, minus, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem paired_eq (ξ u v : ℂ) : paired ξ u v = 4 * (ξ^2 * u * v).re := by
  have h : ξ^2 * (u+v)^2 - ξ^2 * (u-v)^2 = 4 * (ξ^2*u*v) := by ring
  have he := congrArg Complex.re h
  rw [Complex.sub_re, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
    Complex.mul_re ((4:ℝ):ℂ),
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  rw [paired, gap_eq, gap_eq]
  linarith

theorem sharp_floor (ξ u : ℂ) :
    -(2 * ‖ξ*u‖^2) ≤ gap ξ u ∧
    (gap ξ u = -(2 * ‖ξ*u‖^2) ↔ (ξ*u).re = 0) := by
  rw [← energy_sum, gap, plus]
  constructor
  · linarith [sq_nonneg (ξ*u).re]
  · constructor
    · intro h
      exact sq_eq_zero_iff.mp (by linarith)
    · intro h
      rw [h]
      ring

variable {h : ℕ} [NeZero h]

abbrev ζ (a : ZMod h) : ℂ := ZMod.stdAddChar a

theorem root_data {r : ZMod h} (hr : r ≠ 0) (h3 : r + r + r = 0) :
    ζ r + conj (ζ r) = -1 ∧ ζ r * conj (ζ r) = 1 := by
  have hc : conj (ζ r) = ζ r ^ 2 := by
    rw [add_conj, sq, ← AddChar.map_add_eq_mul, show -r = r+r from
      (eq_neg_of_add_eq_zero_left h3).symm]
  constructor
  · rw [hc]
    linear_combination root_cycle hr h3
  · rw [add_conj, ← AddChar.map_add_eq_mul, add_neg_cancel]
    simp

/-- Any packet, including multiplicity-weighted coefficients. -/
def amp (a r : ZMod h) (v : Char h → ℂ) : ℂ :=
  projected (ζ r) (sector v 1 a / (h.totient:ℂ))
    (sector v 1 (a + r) / (h.totient:ℂ)) (sector v 1 (a + r + r) / (h.totient:ℂ))

theorem packet_eq {M : ℝ} (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    (a r : ZMod h) :
    amp a r (packet W G L s) = ∑ χ, coeff (ζ r) a (a + r) (a + r + r) χ * packet W G L s χ := by
  rw [projected_packet]
  simp only [amp, sector_eq]

theorem window_gap {M : ℝ} (W : Window h M) (G : ℝ → ℂ) (L : ℝ)
    (a r : ZMod h) :
    gap (ζ a) (amp a r (packet W G L 0)) =
      2 * (ζ a ^ 2 * joint W G L (coeff (ζ r) a (a + r) (a + r + r)) (osc 0)).re := by
  rw [gap_eq, packet_eq, joint_osc, neg_zero,
    pow_two (∑ χ, coeff (ζ r) a (a + r) (a + r + r) χ * packet W G L 0 χ)]

theorem window_pair {M : ℝ} (W : Window h M) (G : ℝ → ℂ) (L s : ℝ)
    (a r : ZMod h) :
    paired (ζ a) (amp a r (packet W G L s)) (amp a r (packet W G L (-s))) =
      4 * (ζ a ^ 2 * joint W G L (coeff (ζ r) a (a + r) (a + r + r)) (osc s)).re := by
  rw [paired_eq, packet_eq, packet_eq, joint_osc, mul_assoc]

theorem average_identity {ι : Type*} (I : Finset ι) (w : ι → ℝ) (ξ u : ι → ℂ) :
    (∑ i ∈ I, w i * gap (ξ i) (u i)) + (∑ i ∈ I, w i * (2 * ‖ξ i*u i‖^2)) =
      4 * ∑ i ∈ I, w i * (ξ i*u i).re^2 := by
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← energy_sum, gap, plus]
  ring

theorem average_floor {ι : Type*} (I : Finset ι) (w : ι → ℝ) (ξ u : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    -(∑ i ∈ I, w i * (2 * ‖ξ i*u i‖^2)) ≤ ∑ i ∈ I, w i * gap (ξ i) (u i) := by
  have h : 0 ≤ ∑ i ∈ I, w i * (ξ i*u i).re^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  linarith [average_identity I w ξ u]

end RiemannResearch.Analysis.TernarySignedEnergy
