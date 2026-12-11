import RiemannResearch.RH.ParetoLCMAdaptiveMesh
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace RiemannResearch.RH.DivisorLogMesh

/-- The numerator and denominator representing a mixed log difference. -/
def mixedProducts : List ℕ → ℕ → ℕ × ℕ
  | [], n => (n,1)
  | h::hs, n =>
      let P := mixedProducts hs (n+h)
      let Q := mixedProducts hs n
      (P.1 * Q.2, P.2 * Q.1)

private theorem mixedProducts_pos (hs : List ℕ) (n : ℕ) (hn : 0 < n) :
    0 < (mixedProducts hs n).1 ∧ 0 < (mixedProducts hs n).2 := by
  induction hs generalizing n with
  | nil => simp [mixedProducts,hn]
  | cons h hs ih =>
    have P := ih (n+h) (by omega)
    have Q := ih n hn
    exact ⟨Nat.mul_pos P.1 Q.2, Nat.mul_pos P.2 Q.1⟩

/-- The analytic mixed-difference estimate applies to actual positive
integer products, without interpreting a formal logarithmic sum. -/
theorem mixedDifference_eq_log_products (hs : List ℕ) (n : ℕ) (hn : 0 < n) :
    mixedDifference (List.map (fun a : ℕ => (a : ℝ)) hs) Real.log (n : ℝ) =
       Real.log ((mixedProducts hs n).1 : ℝ) - Real.log ((mixedProducts hs n).2 : ℝ) := by
  induction hs generalizing n with
  | nil => simp [mixedDifference, mixedProducts]
  | cons h hs ih =>
    have P := mixedProducts_pos hs (n+h) (by omega)
    have Q := mixedProducts_pos hs n hn
    simp only [List.map_cons, mixedDifference, mixedProducts, Nat.cast_mul]
    rw [← Nat.cast_add, ih (n+h) (by omega), ih n hn]
    rw [Real.log_mul (by exact_mod_cast P.1.ne') (by exact_mod_cast Q.2.ne'),
        Real.log_mul (by exact_mod_cast P.2.ne') (by exact_mod_cast Q.1.ne')]
    ring

/-- Distinct factors of a mixed-difference block are coprime when the
step is a multiple of every prime up to the block length. -/
theorem coprime_block_factors {H T k i j : ℕ}
    (hH : ∀ p : ℕ, p.Prime → p ≤ T → p ∣ H) (hij : i < j) (hjT : j ≤ T) :
    (1+H*(k+i)).Coprime (1+H*(k+j)) := by
  by_contra hh
  obtain ⟨p,hp,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hd := Nat.dvd_sub hj hi
  rw [Nat.add_sub_add_left, ← Nat.mul_sub, Nat.add_sub_add_left] at hd
  have hdiv : p ∣ H := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact h
    · exact hH p hp ((Nat.le_of_dvd (by omega : 0 < j-i) h).trans (by omega))
  have hbase : p ∣ H*(k+i) := hdiv.trans (Nat.dvd_mul_right H _)
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_left hbase).mpr hi))

/-- A factorial step gives an unconditional arithmetic block. -/
theorem factorial_block_factors_coprime {T k i j : ℕ}
    (hij : i < j) (hjT : j ≤ T) :
    (1+T.factorial*(k+i)).Coprime (1+T.factorial*(k+j)) :=
  coprime_block_factors (fun _ hp hpT => Nat.dvd_factorial hp.pos hpT) hij hjT

end RiemannResearch.RH.DivisorLogMesh
