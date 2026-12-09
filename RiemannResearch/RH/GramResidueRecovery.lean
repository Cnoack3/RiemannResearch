import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recovery of coefficients in the infinite raw residue dictionary

Index `j` denotes conductor `j + 2`.  The physical site `m` starts at one.
The theorems concern the actual modulo features, over either the reals or
the complexes.  They do not presume that the raw dictionary is a frame.
-/

open scoped BigOperators

namespace RiemannResearch.GramResidueRecovery

variable {K : Type*} [RCLike K]

/-- The coefficient at conductor `j+2` carries the raw modulo feature. -/
def rawResidue (K : Type*) [RCLike K] (j m : ℕ) : K :=
  ((m % (j + 2) : ℕ) : K) / ((j + 2 : ℕ) : K)

/-- Value of the infinite coefficient series at the physical site `m`. -/
noncomputable def residueSynthesis (c : ℕ → K) (m : ℕ) : K :=
  ∑' j, c j * rawResidue K j m

private theorem modulus_div_split (m d : ℕ) (hd : d ≠ 0) :
    ((m % d : ℕ) : K) / (d : K) = (m : K) / (d : K) - ((m / d : ℕ) : K) := by
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hcast : ((m % d : ℕ) : K) + (d : K) * ((m / d : ℕ) : K) = (m : K) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : K)) (Nat.mod_add_div m d)
  field_simp [hdK] <;> linear_combination hcast

/-- The coefficient slope converges for every square-summable sequence. -/
theorem summable_slope_of_square (c : ℕ → K)
    (hc : Summable (fun j => ‖c j‖ ^ 2)) :
    Summable (fun j => c j / ((j + 2 : ℕ) : K)) := by
  have hp : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have ht : Summable (fun j : ℕ => (((j + 2 : ℕ) : ℝ)⁻¹) ^ 2) := by
    simpa only [one_div, inv_pow] using (summable_nat_add_iff 2).mpr hp
  apply (hc.add ht).of_norm_bounded
  intro j
  change ‖c j / ((j + 2 : ℕ) : K)‖ ≤ ‖c j‖ ^ 2 + (((j + 2 : ℕ) : ℝ)⁻¹) ^ 2
  rw [norm_div, RCLike.norm_natCast, div_eq_mul_inv]
  nlinarith [sq_nonneg (‖c j‖ - ((j + 2 : ℕ) : ℝ)⁻¹),
    sq_nonneg ‖c j‖, sq_nonneg (((j + 2 : ℕ) : ℝ)⁻¹)]

/-- The infinite physical row equals its linear slope minus a finite floor sum. -/
theorem raw_row_hasSum (c : ℕ → K)
    (hc : Summable (fun j => c j / ((j + 2 : ℕ) : K))) (m : ℕ) :
    HasSum (fun j => c j * rawResidue K j m)
      ((m : K) * (∑' j, c j / ((j + 2 : ℕ) : K)) -
        ∑ j ∈ Finset.range (m - 1), c j * ((m / (j + 2) : ℕ) : K)) := by
  have hf : HasSum (fun j => c j * ((m / (j + 2) : ℕ) : K))
      (∑ j ∈ Finset.range (m - 1), c j * ((m / (j + 2) : ℕ) : K)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hd : m < j + 2 := by
      simp only [Finset.mem_range] at hj
      omega
    simp [Nat.div_eq_of_lt hd]
  have hfun : (fun j => c j * rawResidue K j m) =
      (fun j => (m : K) * (c j / ((j + 2 : ℕ) : K)) -
        c j * ((m / (j + 2) : ℕ) : K)) := by
    funext j
    rw [rawResidue, modulus_div_split m (j + 2) (by omega)]
    simp only [div_eq_mul_inv]
    ring
  rw [hfun]
  exact (HasSum.mul_left (m : K) hc.hasSum).sub hf

/-- The conductor coefficient is recovered from the first site, site `j+2`,
and conductors of lower index. -/
theorem recover_coefficient (c : ℕ → K)
    (hc : Summable (fun j => c j / ((j + 2 : ℕ) : K))) (j : ℕ) :
    c j = ((j + 2 : ℕ) : K) * residueSynthesis c 1 - residueSynthesis c (j + 2) -
      ∑ i ∈ Finset.range j, c i * (((j + 2) / (i + 2) : ℕ) : K) := by
  have hs : residueSynthesis c 1 = ∑' i, c i / ((i + 2 : ℕ) : K) := by
    simpa [residueSynthesis] using (raw_row_hasSum c hc 1).tsum_eq
  have hrow := (raw_row_hasSum c hc (j + 2)).tsum_eq
  change residueSynthesis c (j + 2) = _ at hrow
  have hlen : j + 2 - 1 = j + 1 := by omega
  have hself : (j + 2) / (j + 2) = 1 := Nat.div_self (by omega)
  rw [hlen, Finset.sum_range_succ, hself, Nat.cast_one, mul_one, ← hs] at hrow
  rw [hrow]
  ring

/-- Equality of the infinite raw residue syntheses on all positive sites
forces equality of the coefficient sequences. -/
theorem injective_on_summable_slopes (c b : ℕ → K)
    (hc : Summable (fun j => c j / ((j + 2 : ℕ) : K)))
    (hb : Summable (fun j => b j / ((j + 2 : ℕ) : K)))
    (hsite : ∀ m : ℕ, 0 < m → residueSynthesis c m = residueSynthesis b m) :
    c = b := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hsum : (∑ i ∈ Finset.range j, c i * (((j + 2) / (i + 2) : ℕ) : K)) =
        ∑ i ∈ Finset.range j, b i * (((j + 2) / (i + 2) : ℕ) : K) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    have hrec := recover_coefficient c hc j
    rw [hsum, hsite 1 (by decide), hsite (j + 2) (by omega)] at hrec
    exact hrec.trans (recover_coefficient b hb j).symm

/-- In particular the complex or real square-summable synthesis has trivial kernel. -/
theorem injective_on_square_summable (c b : ℕ → K)
    (hc : Summable (fun j => ‖c j‖ ^ 2)) (hb : Summable (fun j => ‖b j‖ ^ 2))
    (hsite : ∀ m : ℕ, 0 < m → residueSynthesis c m = residueSynthesis b m) :
    c = b :=
  injective_on_summable_slopes c b (summable_slope_of_square c hc)
    (summable_slope_of_square b hb) hsite

end RiemannResearch.GramResidueRecovery
