import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Configuration events from their factorial differences

Finite labelled samples allow arbitrary positions, including coincident ones.
The Möbius expansion below is pathwise. Its sharp absolute bound spends only
one factor of the one-particle oscillation, which gives the parity constant
in the spatial total-variation estimate.
-/

noncomputable section

namespace RiemannResearch.Probability.ConfigurationDifference

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- The order-`s.card` factorial difference of an observable on labelled subconfigurations. -/
def difference (F : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card-t.card) * F t

theorem difference_insert {a : α} {s : Finset α} (ha : a ∉ s) (F : Finset α → ℝ) :
    difference F (insert a s) = difference (fun t => F (insert a t)-F t) s := by
  unfold difference
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.card_insert_of_notMem ha]
  apply Finset.sum_congr rfl
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hat := Finset.notMem_mono hts ha
  have hcard := Finset.card_le_card hts
  rw [Finset.card_insert_of_notMem hat,show s.card+1-t.card = s.card-t.card+1 by omega,
    show s.card+1-(t.card+1) = s.card-t.card by omega,pow_succ]
  ring

/-- Every sample is recovered by summing its factorial differences over all subconfigurations. -/
theorem sum_difference (s : Finset α) (F : Finset α → ℝ) :
    ∑ t ∈ s.powerset, difference F t = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [difference]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha,ih F]
    have he : (∑ t ∈ s.powerset, difference F (insert a t)) =
        ∑ t ∈ s.powerset, difference (fun u => F (insert a u)-F u) t :=
      Finset.sum_congr rfl fun t ht => difference_insert (Finset.notMem_mono (Finset.mem_powerset.mp ht) ha) F
    rw [he,ih]
    ring

/-- Pair every subset with the subset containing a designated label.
Only the change caused by this label enters the highest-order estimate. -/
theorem abs_difference_insert_le {a : α} {s : Finset α} (ha : a ∉ s)
    (F : Finset α → ℝ) {W : ℝ} (hF : ∀ t ⊆ s, |F (insert a t)-F t| ≤ W) :
    |difference F (insert a s)| ≤ 2^s.card * W := by
  rw [difference_insert ha,difference]
  calc
    _ ≤ ∑ t ∈ s.powerset, |(-1 : ℝ)^(s.card-t.card)*(F (insert a t)-F t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s.powerset, W := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using hF t (Finset.mem_powerset.mp ht)
    _ = _ := by simp [Finset.card_powerset,nsmul_eq_mul]

/-- For an event, or any observable in the unit interval, the order-k
absolute difference is at most 2^(k-1) for k positive. -/
theorem abs_difference_unit {s : Finset α} (hs : s.Nonempty) (F : Finset α → ℝ)
    (hF : ∀ t ⊆ s, F t ∈ Set.Icc (0 : ℝ) 1) : |difference F s| ≤ 2^(s.card-1) := by
  obtain ⟨a,ha⟩ := hs
  let u := s.erase a
  have hau : a ∉ u := Finset.notMem_erase _ _
  have hus : insert a u = s := Finset.insert_erase ha
  have he := abs_difference_insert_le hau F (W := 1) (fun t ht => by
    have h1 := hF t (ht.trans (Finset.erase_subset _ _))
    have h2 := hF (insert a t) (Finset.insert_subset ha (ht.trans (Finset.erase_subset _ _)))
    exact abs_le.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩)
  simpa [hus,u,Finset.card_erase_of_mem ha] using he

/-- The finite product keeps the actual local masses of every mode. It can
give a smaller cutoff error than the exponential in the total local trace. -/
theorem product_cutoff_bound {N M : ℕ} (hNM : N ≤ M) (mass : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ mass j) :
    ((∏ j ∈ Finset.range M, (1+2*mass j)) - ∏ j ∈ Finset.range N, (1+2*mass j))/2 ≤
      Real.exp (2 * ∑ j ∈ Finset.range M, mass j) * ∑ j ∈ Finset.Ico N M, mass j := by
  let P := fun n : ℕ => ∏ j ∈ Finset.range n, (1+2*mass j)
  let E := Real.exp (2*∑ j ∈ Finset.range M, mass j)
  have hP (n : ℕ) (hn : n ≤ M) : P n ≤ E := by
    calc
      _ ≤ ∏ j ∈ Finset.range n, Real.exp (2*mass j) := by
        apply Finset.prod_le_prod (fun j _ => by linarith [hpos j])
        intro j _
        linarith only [Real.add_one_le_exp (2*mass j)]
      _ = Real.exp (2*∑ j ∈ Finset.range n, mass j) := by rw [Finset.mul_sum,Real.exp_sum]
      _ ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun j _ _ => hpos j)) (by norm_num))
  have ht (m : ℕ) (hm : m ≤ M) (hn : N ≤ m) :
      (P m-P N)/2 ≤ E*∑ j ∈ Finset.Ico N m, mass j := by
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have hv := ih (by omega)
      have hx := mul_le_mul_of_nonneg_right (hP m (by omega)) (hpos m)
      have he : P (m+1) = P m*(1+2*mass m) := Finset.prod_range_succ _ _
      rw [he,Finset.sum_Ico_succ_top hnm,mul_add]
      nlinarith only [hv,hx]
  exact ht M le_rfl hNM

end RiemannResearch.Probability.ConfigurationDifference
