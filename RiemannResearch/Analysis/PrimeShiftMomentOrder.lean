import RiemannResearch.Analysis.PrimeShiftMomentWitness
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A single Mellin order separates the two sides of a cutoff

Source: user-provided inverse Mellin rigidity problem. The order is
uniform in the start cutoff N for a fixed upper endpoint X.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def testOrder (X : ℕ) := X ^ 2 * ((Nat.log 2 X + 1) * 2)

theorem order_amplification {X : ℕ} (hx : 0 < X) :
    (X : ℝ) ^ 2 ≤ (1 + 1 / (X : ℝ) ^ 2) ^ testOrder X := by
  have hx' : 0 < (X : ℝ) := by positivity
  have hb (m : ℕ) : 1 + (m : ℝ) * (1 / (X : ℝ) ^ 2) ≤ (1 + 1 / (X : ℝ) ^ 2) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 + 1 / (X : ℝ) ^ 2) m, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      have step (t : ℝ) : 1 + ((m : ℝ) + 1) * t ≤ (1 + m * t) * (1 + t) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg t)]
      exact step _
  have ht : (2 : ℝ) ≤ (1 + 1 / (X : ℝ) ^ 2) ^ (X ^ 2) := by
    refine le_trans ?_ (hb (X ^ 2))
    rw [Nat.cast_pow]
    field_simp
    <;> norm_num
  have hl : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)
  rw [testOrder, pow_mul, pow_mul]
  exact pow_le_pow_left₀ hx'.le
    (hl.le.trans (pow_le_pow_left₀ (by norm_num) ht _)) 2

theorem ratio_gap {N p X : ℕ} (hn : N < p) (hu : p + 2 ≤ X) :
    ratio N * (1 + 1 / (X : ℝ) ^ 2) ≤ ratio p := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp : (N : ℝ) + 1 ≤ p := by exact_mod_cast hn
  have hy : (p : ℝ) + 2 ≤ X := by exact_mod_cast hu
  have hb : (N : ℝ) * (p + 2) ≤ (X : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) hy (by positivity) hx.le
  rw [ratio,ratio,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (N : ℝ) * (p + 2) + (N : ℝ) * (p + 2) / (X : ℝ) ^ 2 := by ring
    _ ≤ _ := by linarith only [hp,(div_le_one (by positivity : 0 < (X : ℝ) ^ 2)).mpr hb]

theorem order_detects {N p X : ℕ} (hn : N < p) (ht : Twin p) (hu : p + 2 ≤ X) :
    ratio N ^ testOrder X / 2 < moment X (testOrder X) := by
  have hx : 0 < X := by omega
  have hp := ht.1.pos
  have hp' : (p : ℝ) + 2 ≤ X := by exact_mod_cast hu
  have hr : 0 ≤ ratio N := by unfold ratio; positivity
  have hw : 1 ≤ weight p * (X : ℝ) ^ 2 := by
    rw [weight,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,one_mul,sq]
    exact mul_le_mul (by linarith) hp' (by positivity) (by positivity)
  have h : ratio N ^ testOrder X ≤ weight p * ratio p ^ testOrder X := by
    calc
      _ ≤ (weight p * (X : ℝ) ^ 2) * ratio N ^ testOrder X :=
        le_mul_of_one_le_left (by positivity) hw
      _ ≤ weight p * (ratio N * (1 + 1 / (X : ℝ) ^ 2)) ^ testOrder X := by
        rw [mul_pow, mul_comm (ratio N ^ testOrder X), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (order_amplification hx)
            (by unfold weight; positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (ratio_gap hn hu) _) (by unfold weight; positivity)
  have hpos : 0 < weight p * ratio p ^ testOrder X := by unfold weight ratio; positivity
  have hs := single_le_sum (f := fun n => weight n * ratio n ^ testOrder X)
    (fun n _ => by unfold weight ratio; positivity) ((mem_starts X p).mpr ⟨ht,hu⟩)
  exact lt_of_lt_of_le (by linarith only [h,hpos]) hs

theorem single_order_iff (N X : ℕ) :
    (ratio N ^ testOrder X / 2 < moment X (testOrder X)) ↔ ∃ p > N, Twin p ∧ p + 2 ≤ X := by
  constructor
  · intro h
    obtain ⟨p,hp,hn⟩ := moment_witness h
    exact ⟨p,hn,(mem_starts _ _).mp hp⟩
  · rintro ⟨p,hn,ht,hu⟩
    exact order_detects hn ht hu

end RiemannResearch.Analysis.PrimeShift.Reversible
