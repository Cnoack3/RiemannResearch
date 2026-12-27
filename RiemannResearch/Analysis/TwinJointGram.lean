import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Joint Gram test for shifted prime masks

Source: user-provided joint rigidity question, Mixed TP-06 paper-4325.
A synthesized real column can come from any zero family. The strict estimate
for those columns is a separate arithmetic hypothesis.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.TwinJointGram

def entry (X : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), f n * g n

def mask (h n : ℕ) : ℝ := if (n + h).Prime then 1 else 0

def surplus (X : ℕ) (a b z : ℕ → ℝ) : ℝ :=
  2 * entry X z a + 2 * entry X z b - entry X z z -
    entry X a a - entry X b b

theorem joint_identity (X : ℕ) (a b z : ℕ → ℝ) :
    surplus X a b z + (∑ n ∈ Ioc X (2 * X), (z n - a n - b n)^2) =
      2 * entry X a b := by
  unfold surplus entry
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem entry_pos (X : ℕ) (a b z : ℕ → ℝ) (hz : 0 < surplus X a b z) :
    0 < entry X a b := by
  have he : 0 ≤ ∑ n ∈ Ioc X (2 * X), (z n - a n - b n)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [joint_identity X a b z]

theorem optimal (X : ℕ) (a b : ℕ → ℝ) :
    surplus X a b (fun n => a n + b n) = 2 * entry X a b := by
  simpa [add_sub_cancel_left] using joint_identity X a b (fun n => a n + b n)

theorem prime_entry_iff (X : ℕ) :
    0 < entry X (mask 0) (mask 2) ↔
      ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
  constructor
  · intro h
    by_contra hn
    have he : entry X (mask 0) (mask 2) = 0 := by
      apply Finset.sum_eq_zero
      intro n hmem
      by_cases hp : n.Prime
      · have hq : ¬ (n + 2).Prime := fun hq => hn ⟨n, hmem, hp, hq⟩
        simp [mask, hq]
      · simp [mask, hp]
    exact (ne_of_gt h) he
  · rintro ⟨n, hn, hp, hq⟩
    unfold entry
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : i.Prime <;> by_cases hj : (i + 2).Prime <;> simp [mask, hi, hj]
    · exact ⟨n, hn, by simp [mask, hp, hq]⟩

theorem cofinal {ι : Type*} (Z : ℕ → ι → ℕ → ℝ)
    (h : ∀ N : ℕ, ∃ X ≥ N, ∃ (s : Finset ι) (c : ι → ℝ),
      0 < surplus X (mask 0) (mask 2) (fun n => ∑ i ∈ s, c i * Z X i n)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  intro N
  obtain ⟨X, hX, s, c, hc⟩ := h N
  obtain ⟨p, hp, ht⟩ := (prime_entry_iff X).mp (entry_pos X _ _ _ hc)
  exact ⟨p, lt_of_le_of_lt hX (mem_Ioc.mp hp).1, ht⟩

end RiemannResearch.Analysis.TwinJointGram
