/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.ActualFixedFrequencyLandau
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A shared ordinate average for shifted prime waves

Source: user-provided common ensemble handoff, sections 2 and 3.
The same positive-height cutoff is used for both waves and all columns.
Multiplicity is retained except in the explicit distinct-height identity.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.Common
open ActualZeroOrdinate ZeroOrdinate Zeta23

def entry (T : ℝ) (r s : ℕ) : ℝ :=
  (ordinateSum T (Real.log r - Real.log s)).re / (Ncount 0 T : ℝ)

def wave (A : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ r ∈ A, (a r : ℂ) * phase (Real.log r) t

def score (T : ℝ) (A : Finset ℕ) (s : ℕ) := ∑ r ∈ A, entry T r s

def cross (T : ℝ) (A B : Finset ℕ) := ∑ s ∈ B, score T A s

theorem entry_cos (T : ℝ) (r s : ℕ) :
    entry T r s = (∑ i : Copies T, Real.cos ((Real.log r - Real.log s) * copyOrdinate T i)) /
      (Ncount 0 T : ℝ) := by
  rw [entry,ordinateSum,sum_eq_copies,Complex.re_sum]
  have hh (u t : ℝ) : (phase u t).re = Real.cos (u*t) := by
    simp [phase,Complex.exp_re]
  simp only [hh,copyOrdinate]

theorem entry_symm (T : ℝ) (r s : ℕ) : entry T r s = entry T s r := by
  rw [entry_cos,entry_cos T s r,← neg_sub (Real.log r) (Real.log s)]
  simp only [neg_mul,Real.cos_neg]

theorem entry_self {T : ℝ} (h : 0 < Ncount 0 T) (r : ℕ) : entry T r r = 1 := by
  simp [entry,ordinateSum,div_self (show (Ncount 0 T : ℝ) ≠ 0 by positivity)]

theorem entry_abs_le (T : ℝ) (r s : ℕ) : |entry T r s| ≤ 1 := by
  by_cases h : Ncount 0 T = 0
  · simp [entry,h]
  rw [entry_cos,abs_div,abs_of_nonneg (Nat.cast_nonneg (Ncount 0 T) : (0:ℝ) ≤ _),div_le_iff₀ (by positivity),one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => Real.abs_cos_le_one _)).trans ?_
  rw [sum_const,card_univ,card_copies,nsmul_eq_mul,mul_one]

/-- Under RH and simplicity the unweighted average over the *image*
of the ordinate map agrees with the occurrence average. -/
theorem distinct_entry (rh : RiemannHypothesis) (T : ℝ)
    (simple : ∀ ρ ∈ cutoff T, zeroMult ρ = 1) (r s : ℕ) :
    let H := (univ : Finset (Copies T)).image (copyOrdinate T)
    entry T r s = (∑ t ∈ H, Real.cos ((Real.log r - Real.log s) * t)) / (H.card : ℝ) := by
  intro H
  have hi := (copyOrdinate_injective_iff T).mpr fun ρ hρ =>
    ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1,simple ρ hρ⟩
  unfold H
  rw [entry_cos,card_image_of_injective _ hi,card_univ,card_copies,sum_image hi.injOn]

theorem gram_pairing (T : ℝ) (A B : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ s ∈ B, ∑ r ∈ A, a r * b s * entry T r s) =
      (∑ i : Copies T, (wave A a (copyOrdinate T i) * star (wave B b (copyOrdinate T i))).re) /
        (Ncount 0 T : ℝ) := by
  have h (r s : ℕ) :
      a r * b s * entry T r s =
        (∑ i : Copies T, ((a r : ℂ) * phase (Real.log r) (copyOrdinate T i) *
          star ((b s : ℂ) * phase (Real.log s) (copyOrdinate T i))).re) /
          (Ncount 0 T : ℝ) := by
    rw [entry,ordinateSum,sum_eq_copies,Complex.re_sum,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [phase_sub,star_mul]
    simp only [copyOrdinate,Complex.star_def,Complex.conj_ofReal,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
    ring
  simp_rw [h,← Finset.sum_div]
  congr 1
  rw [show (∑ s ∈ B, ∑ r ∈ A, ∑ i : Copies T,
      ((a r : ℂ) * phase (Real.log r) (copyOrdinate T i) *
        star ((b s : ℂ) * phase (Real.log s) (copyOrdinate T i))).re) = _ from
      sum_congr rfl (fun _ _ => sum_comm),sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [wave,star_sum,mul_sum,sum_mul,Complex.re_sum]

theorem ensemble_gram_energy (T : ℝ) (A : Finset ℕ) (a : ℕ → ℝ) :
    (∑ s ∈ A, ∑ r ∈ A, a r * a s * entry T r s) =
      (∑ i : Copies T, ‖wave A a (copyOrdinate T i)‖^2) / (Ncount 0 T : ℝ) := by
  rw [gram_pairing]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

theorem gram_nonneg (T : ℝ) (A : Finset ℕ) (a : ℕ → ℝ) :
    0 ≤ ∑ s ∈ A, ∑ r ∈ A, a r * a s * entry T r s := by
  rw [ensemble_gram_energy]
  exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem cross_waves (T : ℝ) (A B : Finset ℕ) :
    cross T A B = (∑ i : Copies T,
      (wave A (fun _ => 1) (copyOrdinate T i) * star (wave B (fun _ => 1)
        (copyOrdinate T i))).re) / (Ncount 0 T : ℝ) := by
  simpa only [cross,score,one_mul] using gram_pairing T A B (fun _ => 1) (fun _ => 1)

theorem entry_limit_of_lt (rh : RiemannHypothesis) {r s : ℕ} (hs : 0 < s) (hr : s < r) :
    Tendsto (fun T => entry T r s) atTop (𝓝 0) := by
  have hp : 0 < Real.log r - Real.log s :=
    sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast hr))
  have h := tendsto_landau_div_count_of_pos hp
  have he := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def,Complex.zero_re] at he
  apply he.congr'
  filter_upwards with T
  rw [FMZQuantitativeEndpoint.landau_eq_ordinate_of_cutoff T _ (fun ρ hρ =>
    RH_implies_on_line rh (mem_cutoff.mp hρ).1)]
  have hd (z : ℂ) (d : ℝ) : (z / (d:ℂ)).re = z.re / d := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  simpa only [Complex.ofReal_natCast,entry] using
    hd (ordinateSum T (Real.log r - Real.log s)) (Ncount 0 T : ℝ)

#print axioms distinct_entry
#print axioms ensemble_gram_energy
#print axioms entry_limit_of_lt

end RiemannResearch.Analysis.OneOrdinate.Common
