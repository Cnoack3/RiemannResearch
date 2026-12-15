import RiemannResearch.Analysis.FZMobiusTapers
import Mathlib.Tactic

/-!
# Uniform cancellation with the Euler-factor cost

Equation (11) of RH/FZPhaseSelberg.md. The joint bound for the two tapers
keeps the same product in each estimate. The second recurrence spends
log p from the first bound and log(X/p) from the second.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

def exclusionCost (B : Finset ℕ) := ∏ p ∈ B, (1 - (p : ℝ)⁻¹)⁻¹

theorem muWeighted_delete {B : Finset ℕ} {p : ℕ}
    (hB : ∀ q ∈ B, q.Prime) (hp : p.Prime) (hfresh : p ∉ B) (n : ℕ) (f : ℕ → ℝ) :
    muWeighted (insert p B) n f = muWeighted B n f +
      (p : ℝ)⁻¹ * muWeighted (insert p B) (n / p) (fun j => f (p * j)) := by
  classical
  induction n with
  | zero => simp [muWeighted]
  | succ n ih =>
    unfold muWeighted at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n), ih]
    by_cases hd : p ∣ n + 1
    · have hdiv := Nat.succ_div_of_dvd hd
      have hx : n + 1 = p * (n / p + 1) := by rw [← hdiv, Nat.mul_div_cancel' hd]
      have ht : coefficient B (n + 1) = -coefficient (insert p B) (n / p + 1) := by
        rw [hx, coefficient_mul_prime hB hp hfresh]
      have hz : coefficient (insert p B) (n + 1) = 0 := by simp [coefficient, hd]
      rw [hdiv, Finset.sum_range_succ (n := n / p), hz, ht]
      dsimp only
      rw [← hx]
      have hm : ((n + 1 : ℕ) : ℝ) = (p : ℝ) * ((n / p + 1 : ℕ) : ℝ) := by exact_mod_cast hx
      rw [hm]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · have he : coefficient (insert p B) (n + 1) = coefficient B (n + 1) := by
        simp [coefficient, hd]
      rw [Nat.succ_div_of_not_dvd hd, he]
      ring

theorem taper_delete {B : Finset ℕ} {p : ℕ}
    (hB : ∀ q ∈ B, q.Prime) (hp : p.Prime) (hfresh : p ∉ B)
    (n : ℕ) {X : ℝ} (hx : 0 < X) :
    muTaper (insert p B) n X = muTaper B n X +
        (p : ℝ)⁻¹ * muTaper (insert p B) (n / p) (X / p) ∧
    muTaperLog (insert p B) n X = muTaperLog B n X +
        (p : ℝ)⁻¹ * (muTaperLog (insert p B) (n / p) (X / p) +
          Real.log p * muTaper (insert p B) (n / p) (X / p)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  constructor
  · unfold muTaper
    rw [muWeighted_delete hB hp hfresh]
    congr 2
    unfold muWeighted
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Nat.cast_mul, Real.log_mul hp'.ne' (by positivity), Real.log_div hx.ne' hp'.ne']
    ring
  · unfold muTaperLog muTaper
    rw [muWeighted_delete hB hp hfresh]
    congr 2
    unfold muWeighted
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [Nat.cast_mul, Real.log_mul hp'.ne' (by positivity), Real.log_div hx.ne' hp'.ne']
    ring

theorem coprime_taper_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) →
    ∀ (n : ℕ) (X : ℝ), 1 ≤ X → (n : ℝ) ≤ X → X < n + 1 →
      |muTaper B n X| ≤ C * exclusionCost B ∧
      |muTaperLog B n X| ≤ C * exclusionCost B * Real.log X := by
  classical
  obtain ⟨C, hc, hC⟩ := base_tapers
  refine ⟨C, hc, ?_⟩
  intro B
  induction B using Finset.induction_on with
  | empty => simpa [exclusionCost] using hC
  | @insert p B hnew ih =>
    intro hpr
    have hp := hpr p (Finset.mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 := zero_lt_one.trans hp1
    have hi : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ hp0).mpr hp1)
    let K := C * exclusionCost B
    let A := C * exclusionCost (insert p B)
    have he : A = K * (1 - (p : ℝ)⁻¹)⁻¹ := by
      unfold A K exclusionCost
      rw [Finset.prod_insert hnew]
      ring
    have hk : 0 ≤ K := (abs_nonneg _).trans (ih hB 1 1 le_rfl (by norm_num) (by norm_num)).1
    have ha : 0 ≤ A := he.symm ▸ mul_nonneg hk (inv_nonneg.mpr hi.le)
    have hbal : K + (p : ℝ)⁻¹ * A = A := by
      have hv : (1 - (p : ℝ)⁻¹) * A = K := by
        rw [he, mul_left_comm, mul_inv_cancel₀ hi.ne', mul_one]
      linarith
    intro n
    induction n using Nat.strong_induction_on with
    | h n hn =>
      intro X hx hnX hXn
      have hx0 := zero_lt_one.trans_le hx
      have hl := Real.log_nonneg hx
      obtain ⟨h₁, h₂⟩ := ih hB n X hx hnX hXn
      let B' := insert p B
      have hs : |muTaper B' (n / p) (X / p)| ≤ A ∧
          |muTaperLog B' (n / p) (X / p) + Real.log p * muTaper B' (n / p) (X / p)| ≤
            A * Real.log X := by
        rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
        · simpa [h0, muTaper, muTaperLog, muWeighted] using And.intro ha (mul_nonneg ha hl)
        have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
        have hq : ((n / p : ℕ) : ℝ) ≤ X / p := by
          rw [le_div_iff₀ hp0]
          exact le_trans (by exact_mod_cast Nat.div_mul_le_self n p) hnX
        have hq' : X / p < ((n / p : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hp0]
          have hmul : n + 1 ≤ (n / p + 1) * p := by
            have h' : n / p < n / p + 1 := by omega
            exact (Nat.div_lt_iff_lt_mul hp.pos).mp h'
          exact hXn.trans_le (by exact_mod_cast hmul)
        obtain ⟨hr, hs⟩ := hn _ (Nat.div_lt_self hn0 hp.one_lt) _
          (le_trans (by exact_mod_cast hpos) hq) hq hq'
        refine ⟨hr, (abs_add_le _ _).trans ?_⟩
        have hlp := Real.log_nonneg hp1.le
        rw [abs_mul, abs_of_nonneg hlp]
        refine (add_le_add hs (mul_le_mul_of_nonneg_left hr hlp)).trans_eq ?_
        rw [Real.log_div hx0.ne' hp0.ne']
        unfold A
        ring
      obtain ⟨hd, hd'⟩ := taper_delete hB hp hnew n hx0
      have hi0 := inv_nonneg.mpr hp0.le
      rw [hd, hd']
      constructor
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hi0]
        exact (add_le_add h₁ (mul_le_mul_of_nonneg_left hs.1 hi0)).trans_eq hbal
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hi0]
        refine (add_le_add h₂ (mul_le_mul_of_nonneg_left hs.2 hi0)).trans_eq ?_
        change K * Real.log X + _ = A * Real.log X
        linarith only [congrArg (fun u => u * Real.log X) hbal]

/-- Specialize to the forbidden prime divisors of the modulus q. -/
theorem coprime_tapers :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (X : ℝ), 1 ≤ X →
      |muTaper q.primeFactors ⌊X⌋₊ X| ≤ C * exclusionCost q.primeFactors ∧
      |muTaperLog q.primeFactors ⌊X⌋₊ X| ≤ C * exclusionCost q.primeFactors * Real.log X := by
  obtain ⟨C, hc, h⟩ := coprime_taper_bounds
  exact ⟨C, hc, fun q X hx =>
    h _ (fun p hp => Nat.prime_of_mem_primeFactors hp) _ X hx
      (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _)⟩

#print axioms coprime_tapers

end RiemannResearch.Analysis.FZInterval
