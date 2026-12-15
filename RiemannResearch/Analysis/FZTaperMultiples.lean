import RiemannResearch.Analysis.FZCoprimeTapers
import Mathlib.Tactic

/-!
# The multiple sums in the rational-frequency coefficients

Equation (12) of RH/FZPhaseSelberg.md, keeping the exact prime exclusion
set. The factorization uses the squarefree argument in MobiusLCMTotientExpansion.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

theorem coefficient_times {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {d : ℕ} (hd : 0 < d)
    (j : ℕ) : coefficient B (d * j) =
      coefficient B d * coefficient (B ∪ d.primeFactors) j := by
  classical
  by_cases hs : ∀ p ∈ B, ¬p ∣ d * j
  · have h₁ : ∀ p ∈ B, ¬p ∣ d := fun p hp h => hs p hp (dvd_mul_of_dvd_left h _)
    have h₂ : ∀ p ∈ B, ¬p ∣ j := fun p hp h => hs p hp (dvd_mul_of_dvd_right h _)
    unfold coefficient
    rw [if_pos hs, if_pos h₁]
    by_cases hu : ∀ p ∈ B ∪ d.primeFactors, ¬p ∣ j
    · have hc : d.Coprime j := by
        by_contra he
        obtain ⟨p, hp, hpd, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
        exact hu p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩)) hpj
      rw [if_pos hu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
      push_cast
      rfl
    · rw [if_neg hu]
      push Not at hu
      obtain ⟨p, hp, hpj⟩ := hu
      have hpd := (Finset.mem_union.mp hp).resolve_left (fun h => h₂ p h hpj)
      obtain ⟨hp', hdiv, _⟩ := Nat.mem_primeFactors.mp hpd
      have he : ¬ Squarefree (d * j) := fun h =>
        (Nat.squarefree_iff_prime_squarefree.mp h) p hp' (Nat.mul_dvd_mul hdiv hpj)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree he]
  · unfold coefficient
    rw [if_neg hs]
    push Not at hs
    obtain ⟨p, hp, h⟩ := hs
    rcases (hB p hp).dvd_mul.mp h with h | h
    · rw [if_neg (fun hh => hh p hp h), zero_mul]
    · rw [if_neg (show ¬(∀ q ∈ B ∪ d.primeFactors, ¬q ∣ j) from
        fun hh => hh p (Finset.mem_union_left _ hp) h), mul_zero]

theorem multiples_eq {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {d : ℕ} (hd : 0 < d)
    (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 n, if d ∣ j then coefficient B j / j * f j else 0) =
      coefficient B d / d * muWeighted (B ∪ d.primeFactors) (n / d) (fun j => f (d * j)) := by
  classical
  induction n with
  | zero => simp [muWeighted]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    by_cases hx : d ∣ n + 1
    · have hv := Nat.succ_div_of_dvd hx
      have hn : n + 1 = d * (n / d + 1) := by rw [← hv, Nat.mul_div_cancel' hx]
      rw [if_pos hx, hv, hn, coefficient_times hB hd, Nat.cast_mul]
      unfold muWeighted
      rw [Finset.sum_range_succ, mul_add (coefficient B d / (d : ℝ))]
      congr 1
      dsimp only
      ring
    · rw [if_neg hx, Nat.succ_div_of_not_dvd hx, add_zero]

def taperRow (B : Finset ℕ) (X : ℝ) (d : ℕ) (g : ℕ → ℝ) :=
  ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, if d ∣ j then
    coefficient B j / j * (g j * (Real.log X - Real.log j)) else 0

theorem taperRows_eq {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {d : ℕ} (hd : 0 < d)
    {X : ℝ} (hx : 0 < X) :
    let U := B ∪ d.primeFactors
    let m := ⌊X⌋₊ / d
    taperRow B X d (fun _ => 1) = coefficient B d / d * muTaper U m (X / d) ∧
    taperRow B X d (fun j => Real.log j) = coefficient B d / d *
      (muTaperLog U m (X / d) + Real.log d * muTaper U m (X / d)) := by
  have hd' : 0 < (d : ℝ) := by positivity
  dsimp only
  unfold taperRow
  rw [multiples_eq hB hd, multiples_eq hB hd]
  constructor
  · congr 1
    unfold muTaper muWeighted
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Nat.cast_mul, Real.log_mul hd'.ne' (by positivity), Real.log_div hx.ne' hd'.ne']
    ring
  · congr 1
    unfold muTaperLog muTaper muWeighted
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Nat.cast_mul, Real.log_mul hd'.ne' (by positivity), Real.log_div hx.ne' hd'.ne']
    ring

theorem taperRows_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) →
    ∀ (d : ℕ) (X : ℝ), 0 < d → (d : ℝ) ≤ X →
      |taperRow B X d (fun _ => 1)| ≤ C * exclusionCost (B ∪ d.primeFactors) / d ∧
      |taperRow B X d (fun j => Real.log j)| ≤
        C * exclusionCost (B ∪ d.primeFactors) / d * Real.log X := by
  obtain ⟨C, hc, hC⟩ := coprime_taper_bounds
  refine ⟨C, hc, ?_⟩
  intro B hB d X hd hx
  have hd' : 0 < (d : ℝ) := by positivity
  have hx' := hd'.trans_le hx
  have h1 : 1 ≤ X / d := (one_le_div hd').mpr hx
  have h2 : ((⌊X⌋₊ / d : ℕ) : ℝ) ≤ X / d := by
    rw [le_div_iff₀ hd']
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ d) (Nat.floor_le hx'.le)
  have h3 : X / d < ((⌊X⌋₊ / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    have hlt : ⌊X⌋₊ + 1 ≤ (⌊X⌋₊ / d + 1) * d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast hlt)
  have hcost := hC (B ∪ d.primeFactors) (by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hB _ h
    · exact Nat.prime_of_mem_primeFactors h) _ _ h1 h2 h3
  have hc' : |coefficient B d| ≤ 1 := by
    unfold coefficient
    split
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · norm_num
  have hf : |coefficient B d / d| ≤ 1 / d := by
    rw [abs_div, abs_of_pos hd']
    exact div_le_div_of_nonneg_right hc' hd'.le
  obtain ⟨h, h'⟩ := taperRows_eq hB hd hx'
  rw [h, h', abs_mul, abs_mul]
  refine ⟨(mul_le_mul hf hcost.1 (abs_nonneg _) (by positivity)).trans_eq (by ring), ?_⟩
  have hl := Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d : ℝ))
  refine (mul_le_mul hf (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left (add_le_add hcost.2
    (mul_le_mul_of_nonneg_left hcost.1 hl)) (by positivity : (0 : ℝ) ≤ 1 / d)).trans_eq ?_
  rw [Real.log_div hx'.ne' hd'.ne']
  ring

#print axioms taperRows_bound

end RiemannResearch.Analysis.FZInterval
