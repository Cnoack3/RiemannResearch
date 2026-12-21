import RiemannResearch.Analysis.HankelMultiplicity
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.HankelWindow
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite Möbius grids for the Hankel test

All sums defining the arithmetic condition are finite. The diagonal and
the signed expansion are unconditional. The analytic pole estimate is
an explicit hypothesis of the transfer. See the accompanying note for
the contour proof of that hypothesis. The signed saving remains open.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

def support (k : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊Real.exp ((k : ℝ)^2 / 2)⌋₊ ⌊Real.exp (3*(k : ℝ)^2 / 2)⌋₊

def weight (k n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * Real.exp (-8 * (Real.log n - (k : ℝ)^2)^2 / (k : ℝ)^2)
    / ((k : ℝ) * Real.sqrt n)

def angle (k j n : ℕ) : ℝ := (j : ℝ) / (k : ℝ) * Real.log n

def rePart (k j n : ℕ) := weight k n * Real.cos (angle k j n)
def imPart (k j n : ℕ) := weight k n * Real.sin (angle k j n)

def power (k j : ℕ) : ℝ :=
  (∑ n ∈ support k, rePart k j n)^2 + (∑ n ∈ support k, imPart k j n)^2

def mass (H k : ℕ) := ∑ j ∈ Finset.range (H * k+1), power k j
def diag (k : ℕ) := ∑ n ∈ support k, weight k n ^ 2

def signed (H k : ℕ) :=
  ∑ j ∈ Finset.range (H * k+1), ∑ n ∈ support k, ∑ m ∈ (support k).erase n,
    weight k n * weight k m * Real.cos (angle k j n - angle k j m)

theorem exact_mass (H k : ℕ) :
    mass H k = ((H : ℝ)*k+1) * diag k + signed H k := by
  have he (j : ℕ) : power k j = diag k +
      ∑ n ∈ support k, ∑ m ∈ (support k).erase n,
        weight k n * weight k m * Real.cos (angle k j n - angle k j m) := by
    unfold power diag
    rw [sq,sq,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ hn]
    congr 1
    · unfold rePart imPart
      linear_combination (weight k n)^2 * Real.sin_sq_add_cos_sq (angle k j n)
    · refine Finset.sum_congr rfl fun m _ => ?_
      unfold rePart imPart
      rw [Real.cos_sub]
      ring
  unfold mass signed
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem weight_sq {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    weight k n ^ 2 ≤ ((n : ℝ)⁻¹) / (k : ℝ)^2 := by
  have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hexp : Real.exp (-8 * (Real.log n - (k : ℝ)^2)^2 / (k : ℝ)^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have he := mul_le_mul hmu hexp (Real.exp_pos _).le zero_le_one
  rw [one_mul] at he
  have he2 := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs,one_pow] at he2
  unfold weight
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (div_le_div_of_nonneg_right he2 (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem diag_bound {k : ℕ} (hk : 0 < k) : diag k ≤ 3 := by
  let X := Real.exp (3*(k : ℝ)^2 / 2)
  have hx : 1 ≤ X := Real.one_le_exp_iff.mpr (by positivity)
  have hs : support k ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,hr⟩
  calc
    diag k ≤ ∑ n ∈ support k, ((n : ℝ)⁻¹) / (k : ℝ)^2 :=
      Finset.sum_le_sum fun n hn => weight_sq hk (Finset.mem_Icc.mp (hs hn)).1
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ)⁻¹) / (k : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (harmonic ⌊X⌋₊ : ℝ) / (k : ℝ)^2 := by
      rw [← Finset.sum_div,harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ 3 := by
      have ht := harmonic_floor_le_one_add_log X hx
      unfold X at ht
      rw [Real.log_exp] at ht
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ)^2)).mpr
      unfold X
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith

/-- The analytic input from the Gaussian residue computation. At the
left grid point the squared signal is of order k^(4(m-1)). -/
def PeakLaw : Prop :=
  ∀ z : ℂ, IsNontrivialZero z → 0 < z.im →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ)^(4 * (zeroMult z - 1)) ≤ power k ⌊(k : ℝ) * z.im⌋₊

def Saving (H : ℕ) := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ signed H k ≤ (k : ℝ)^3

theorem sample_le {H k j : ℕ} (hj : j ≤ H * k) :
    power k j ≤ mass H k := by
  exact Finset.single_le_sum (f := power k) (fun i _ => by unfold power; positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem saving_test (rh : RiemannHypothesis) (law : PeakLaw)
    {H : ℕ} (hs : Saving H) : test moment (H : ℝ) := by
  have hH : (0 : ℝ) ≤ H := by positivity
  rw [test_iff rh hH,saturated_iff rh hH]
  intro z hz
  obtain ⟨ha,hp,ht⟩ := mem_cutoff.mp hz
  by_contra hm
  obtain ⟨c,hc,hl⟩ := law z ha hp
  obtain ⟨K,hK⟩ := eventually_atTop.1 hl
  obtain ⟨N,hN⟩ := exists_nat_gt ((3*((H : ℝ)+1)+1)/c)
  obtain ⟨k,hk,hk'⟩ := hs (max K (max N 1))
  obtain ⟨hKk,hNk,h1⟩ := (show K ≤ k ∧ N ≤ k ∧ 1 ≤ k from by simpa using hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hk0 : 0 < k := h1
  have hj : ⌊(k : ℝ) * z.im⌋₊ ≤ H * k := by
    apply Nat.floor_le_of_le
    push_cast
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  have hv : 1 ≤ zeroMult z := zetaSeam.one_le_mult z ha
  have hu : c * (k : ℝ)^4 ≤ mass H k := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk1 (show 4 ≤ 4*(zeroMult z - 1) by omega)) hc.le) ?_
    exact (hK k hKk).trans (sample_le hj)
  have hdiag : (H * k+1 : ℝ)*diag k ≤ ((H : ℝ)+1)*(k : ℝ)^3 * 3 := by
    have hh : (k : ℝ) ≤ (k : ℝ)^3 := by
      simpa using pow_le_pow_right₀ hk1 (show 1 ≤ 3 by decide)
    apply mul_le_mul _ (diag_bound hk0)
      (by unfold diag; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H)]
  rw [exact_mass] at hu
  have hhi := (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr hNk))
  have h3 : 0 < (k : ℝ)^3 := by positivity
  linarith [mul_lt_mul_of_pos_right hhi h3]

theorem saving_simple (rh : RiemannHypothesis) (law : PeakLaw)
    (h : ∀ H : ℕ, Saving H) : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  apply (simple_iff_test rh).mpr
  intro A
  obtain ⟨H,hH⟩ := exists_nat_gt A
  exact ⟨H,hH.le,Nat.cast_nonneg _,saving_test rh law (h H)⟩

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_mass

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.diag_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diag_bound

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.saving_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saving_simple

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
