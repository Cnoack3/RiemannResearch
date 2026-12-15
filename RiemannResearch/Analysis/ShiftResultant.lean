import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Resultants of integer polynomials and their translates

Source: user-provided proposal to use a fixed stride and a resultant.
Root separation is only needed for the fixed polynomial, and there is
no squarefreeness or primitivity assumption.
-/

noncomputable section
open Filter
open Polynomial

namespace Polynomial

/-- Only finitely many integer shifts can identify two roots of a nonzero
polynomial. Repeated roots are allowed. -/
theorem eventually_resultant_shift_ne_zero {P : ℤ[X]} (hP : P ≠ 0) :
    ∀ᶠ h : ℕ in atTop, P.resultant (P.comp (X + C (h : ℤ))) ≠ 0 := by
  classical
  let φ := Int.castRingHom ℂ
  have inj : Function.Injective φ := Int.cast_injective
  let f := P.map φ
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hP
  let R := f.roots.toFinset
  have sep : ∀ᶠ h : ℕ in atTop, ∀ x y : ↥R, x.val + (h : ℂ) ≠ y.val := by
    refine Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun y => ?_
    by_cases e : ∃ n : ℕ, x.val + (n : ℂ) = y.val
    · obtain ⟨n, hn⟩ := e
      filter_upwards [eventually_gt_atTop n] with h hh
      exact fun eq => hh.ne (Nat.cast_injective (add_left_cancel (hn.trans eq.symm)))
    · exact Eventually.of_forall fun n hn => e ⟨n, hn⟩
  filter_upwards [sep] with h hh
  let Q := P.comp (X + C (h : ℤ))
  have cop : IsCoprime f (Q.map φ) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
    intro z
    by_contra! he
    have h₁ : f.eval z = 0 := he.1
    have h₂ : f.eval (z + (h : ℂ)) = 0 := by
      have hz : (Q.map φ).eval z = 0 := he.2
      simpa [Q, φ, f, map_comp, eval_comp] using hz
    have mem (x : ℂ) (hx : f.eval x = 0) : x ∈ R :=
      Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hx)
    exact hh ⟨z, mem _ h₁⟩ ⟨_, mem _ h₂⟩ rfl
  have hne := Polynomial.resultant_ne_zero _ _ cop
  unfold f at hne
  rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
    resultant_map_map] at hne
  intro e
  exact hne (by change φ (P.resultant Q) = 0; rw [show P.resultant Q = 0 from e, map_zero])

/-- The integer Bézout identity survives evaluation before taking absolute values. -/
theorem dvd_resultant_of_dvd_eval {P Q : ℤ[X]} (hP : P.natDegree ≠ 0)
    {r d : ℤ} (hp : d ∣ P.eval r) (hq : d ∣ Q.eval r) :
    d ∣ P.resultant Q := by
  obtain ⟨u,v,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl hP)
  have e := congrArg (eval r) he
  rw [eval_add, eval_mul, eval_mul, eval_C] at e
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)

end Polynomial
