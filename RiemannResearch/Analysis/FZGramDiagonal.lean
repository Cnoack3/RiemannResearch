import RiemannResearch.Analysis.FZNearTwists
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The signed cancellation required by the finite criterion

The raw diagonal of the ungrouped polynomial expansion already costs
at least M log(4 N + 1). Exact ties between distinct indices belong
to the signed remainder.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open scoped ComplexConjugate

def FrequencyList.rawDiagonal {ι : Type} (p : FrequencyList ι) :=
  ∑ i ∈ p.support, ‖p.weight i‖^2

def FrequencyList.nearOffDiagonal {ι : Type} [DecidableEq ι] (p : FrequencyList ι) (a S : ℝ) :=
  (∑ i ∈ p.support, ∑ j ∈ p.support.erase i,
    if (p.freq i - p.freq j)^2 / (4*a) ≤ 9 * Real.log S then
      (p.weight i * conj (p.weight j)) *
        ↑(Real.exp (-((p.freq i - p.freq j)^2 / (4*a)))) else 0).re

theorem FrequencyList.near_split {ι : Type} [DecidableEq ι] (p : FrequencyList ι)
    (a : ℝ) {S : ℝ} (hs : 1 ≤ S) :
    p.nearGram a S = p.rawDiagonal + p.nearOffDiagonal a S := by
  have hl : 0 ≤ 9 * Real.log S := mul_nonneg (by norm_num) (Real.log_nonneg hs)
  rw [nearGram, rawDiagonal, nearOffDiagonal, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase _ _ hi, Complex.add_re]
  simp [hl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem lineAmplitude_sq {n : ℕ} (hn : 1 ≤ n) : ‖lineAmplitude n‖ ^ 2 = (n : ℝ)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [lineAmplitude, Complex.norm_exp, ← Real.exp_nat_mul,
    show ((2:ℕ):ℝ) * (-(1 / 2:ℂ) * (Real.log n : ℂ)).re = -Real.log n by
      rw [show -(1 / 2:ℂ) * (Real.log n : ℂ) = ↑(-Real.log n / 2 : ℝ) by push_cast; ring,
        Complex.ofReal_re]; push_cast; ring, Real.exp_neg, Real.exp_log hn']

theorem euler_diagonal_lower (α : ℝ) (N : ℕ) :
    Real.log (↑(4*N:ℕ) + 1) ≤ (eulerSpectrum α N).rawDiagonal := by
  have hh := log_add_one_le_harmonic (4*N)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  unfold FrequencyList.rawDiagonal
  simp only [eulerSpectrum, Finset.sum_disjSum, Sum.elim_inl]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (Finset.sum_congr rfl
    (fun n hn => lineAmplitude_sq (Finset.mem_Icc.mp hn).1)).ge
  push_cast
  exact hh

theorem taper_diagonal_lower (α : ℝ) {X : ℕ} (hx : 1 < X) :
    1 ≤ (taperSpectrum α X).rawDiagonal := by
  have h1 := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast hx)
  have he : (taperSpectrum α X).weight 1 = 1 := by
    simp only [taperSpectrum, taperEntry, Nat.cast_one, Real.log_one, sub_zero, div_self h1.ne']
    simp [lineAmplitude]
  have hm : 1 ∈ (taperSpectrum α X).support := Finset.mem_Icc.mpr ⟨le_rfl,hx.le⟩
  exact le_trans (by simp [he]) (Finset.single_le_sum
    (f := fun i => ‖(taperSpectrum α X).weight i‖^2) (fun _ _ => sq_nonneg _) hm)

theorem FrequencyList.diagonal_product {ι κ : Type} (p : FrequencyList ι) (q : FrequencyList κ) :
    (p.product q).rawDiagonal = p.rawDiagonal * q.rawDiagonal := by
  simp only [rawDiagonal, product, Finset.sum_product, norm_mul, mul_pow, Finset.sum_mul_sum]

theorem retained_diagonal_lower (α : ℝ) {X : ℕ} (hx : 1 < X) (N : ℕ) (v : ℝ) (M : ℕ) :
    (M : ℝ) * Real.log (↑(4*N:ℕ) + 1) ≤ (retainedSpectrum α X N v M).rawDiagonal := by
  have he : (phaseSpectrum v M).rawDiagonal = (M:ℝ) := by
    simp only [FrequencyList.rawDiagonal, phaseSpectrum, fourier_apply, Circle.norm_coe, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [retainedSpectrum, FrequencyList.diagonal_product, FrequencyList.diagonal_product, he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (euler_diagonal_lower α N).trans (le_mul_of_one_le_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (taper_diagonal_lower α hx))

theorem necessary_signed_saving {S : ℝ} (hs : 1 ≤ S) (α δ : ℝ) {X : ℕ} (hx : 1 < X)
    (v B : ℝ) (h : nearTrace α S δ X v ≤ (⌈δ * Real.log S⌉₊ : ℝ) * B) :
    let M := ⌈δ * Real.log S⌉₊
    let N := sectionLength S
    let p := retainedSpectrum α X N v M
    p.nearOffDiagonal (1 / (α*S)^2) S ≤
      (M:ℝ) * (B - Real.log (↑(4*N:ℕ) + 1)) := by
  dsimp only
  rw [nearTrace, FrequencyList.near_split _ _ hs] at h
  linarith only [h, retained_diagonal_lower α hx (sectionLength S) v ⌈δ * Real.log S⌉₊]

#print axioms necessary_signed_saving


end RiemannResearch.Analysis.FZInterval
