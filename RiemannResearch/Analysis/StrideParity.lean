import RiemannResearch.Analysis.RunProgressions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic separation of odd shifts of the reciprocals of the strides

Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Theorem 4. Clearing an odd
denominator gives a parity argument entirely over the integers. The
frequencies themselves need not be in the quadratic field.
-/
noncomputable section
namespace RiemannResearch.Analysis.PrimeRuns

/-- Odd-denominator dyadic grid in the quadratic field. -/
def strideGrid (v : ℕ) (x : ℝ) : Prop :=
  ∃ k a b : ℤ, Odd k ∧ (k : ℝ) * (2^v*x) = a + (b : ℝ)*Real.sqrt 2

theorem strideGrid_zero (v : ℕ) : strideGrid v 0 :=
  ⟨1,0,0,⟨0, by norm_num⟩,by simp⟩

theorem strideGrid_sub {v : ℕ} {x y : ℝ} (hx : strideGrid v x) (hy : strideGrid v y) :
    strideGrid v (x-y) := by
  obtain ⟨k,a,b,hk,h⟩ := hx
  obtain ⟨l,c,d,hl,g⟩ := hy
  refine ⟨k*l,l*a-k*c,l*b-k*d,hk.mul hl,?_⟩
  push_cast
  linear_combination (l : ℝ)*h - (k : ℝ)*g

theorem strideGrid_mono {v w : ℕ} {x : ℝ} (h : strideGrid w x) (hle : w ≤ v) :
    strideGrid v x := by
  obtain ⟨k,a,b,hk,he⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨k,2^m*a,2^m*b,hk,?_⟩
  push_cast
  rw [pow_add]
  linear_combination (2 : ℝ)^m * he

private theorem rat_part {A B : ℤ} (h : (A : ℝ) + B * Real.sqrt 2 = 0) : A = 0 := by
  have hb : B = 0 := by
    by_contra hn
    have hb' : (B : ℝ) ≠ 0 := by exact_mod_cast hn
    apply irrational_sqrt_two
    refine ⟨-(A : ℚ) / B, ?_⟩
    push_cast
    apply (div_eq_iff hb').mpr
    linarith only [h]
  rw [hb,Int.cast_zero,zero_mul,add_zero] at h
  exact_mod_cast h

/-- An odd step at v enters the grid precisely at v+1. -/
theorem odd_stride_step {v : ℕ} (hv : Odd v) {x : ℝ} {m : ℤ} (hm : Odd m)
    (he : stride v * x = (m : ℝ)) :
    strideGrid (v+1) x ∧ ¬ strideGrid v x := by
  let N : ℤ := v + 2
  have hn : Odd N := by
    obtain ⟨k,hk⟩ := hv
    exact ⟨(k : ℤ)+1, by unfold N; omega⟩
  have hN : (N : ℝ) ≠ 0 := by unfold N; push_cast; positivity
  let D := N^2 - 2
  let A := m*N^2
  let B := -(m*N)
  have hd : Odd D := by
    obtain ⟨k,hk⟩ := (show Odd (N^2) from hn.pow)
    exact ⟨k-1,by unfold D; omega⟩
  have ha : Odd A := hm.mul (hn.pow)
  have h1 : (2 : ℝ)^(v+1) * ((N : ℝ) + Real.sqrt 2) * x = m * (N : ℝ) := by
    rw [stride, show (v : ℝ) + 2 = (N : ℝ) by unfold N; push_cast; rfl] at he
    field_simp at he
    linarith only [he]
  have h2 : (D : ℝ) * (2^(v+1)*x) = (A : ℝ) + (B : ℝ) * Real.sqrt 2 := by
    unfold D A B
    push_cast
    linear_combination ((N : ℝ) - Real.sqrt 2)*h1 +
      (2 : ℝ)^(v+1)*x*(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨⟨D,A,B,hd,h2⟩,?_⟩
  rintro ⟨k,a,b,hk,hk'⟩
  have hh : k*A - 2*D*a = 0 := by
    apply rat_part (B := k*B - 2*D*b)
    push_cast
    rw [pow_succ] at h2
    linear_combination (2 : ℝ)*D*hk' - (k : ℝ)*h2
  have ho := hk.mul ha
  rw [sub_eq_zero.mp hh] at ho
  exact (Int.not_even_iff_odd.mpr ho) ⟨D*a,by ring⟩

/-- Every starting point can move by an odd reciprocal step for each
listed valuation. Repeated splitting doubles the number of points. -/
theorem stride_branching {ι : Type*} (V : Finset ℕ) (X : Finset ι) (f : ι → ℝ)
    (hX : X.Nonempty) (hV : ∀ v ∈ V, Odd v)
    (hp : ∀ v ∈ V, ∀ i ∈ X, ∃ k ∈ X, ∃ m : ℤ, Odd m ∧
      stride v * (f k - f i) = (m : ℝ)) :
    2^V.card ≤ X.card := by
  classical
  induction V using Finset.strongInductionOn generalizing X with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | h
    · simpa using Finset.card_pos.mpr hX
    let v := V.max' h
    have hv : v ∈ V := V.max'_mem h
    obtain ⟨i,hi⟩ := hX
    let P := fun k => strideGrid v (f k - f i)
    have hi' : P i := by unfold P; rw [sub_self]; exact strideGrid_zero v
    obtain ⟨j,hj,m,hm,he⟩ := hp v hv i hi
    have hj' : ¬ P j := (odd_stride_step (hV v hv) hm he).2
    have hsplit (w : ℕ) (hw : w ∈ V.erase v) (k : ι) (hk : k ∈ X) :
        ∃ l ∈ X, (P k ↔ P l) ∧ ∃ a : ℤ, Odd a ∧ stride w * (f l - f k) = (a : ℝ) := by
      obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
      have hlt : w < v := lt_of_le_of_ne (V.le_max' w hw') hne
      obtain ⟨l,hl,a,ha,he'⟩ := hp w hw' k hk
      have hg := strideGrid_mono (odd_stride_step (hV w hw') ha he').1 hlt
      refine ⟨l,hl,⟨fun hpk => ?_,fun hpl => ?_⟩,a,ha,he'⟩
      · unfold P at hpk ⊢
        convert strideGrid_sub hg (strideGrid_sub (strideGrid_zero v) hpk) using 1
        ring
      · unfold P at hpl ⊢
        convert strideGrid_sub hpl hg using 1
        ring
    have hiV := ih (V.erase v) (Finset.erase_ssubset hv)
    have hvo : ∀ w ∈ V.erase v, Odd w := fun w hw => hV w (Finset.mem_erase.mp hw).2
    have hleft : 2^(V.erase v).card ≤ (X.filter P).card := by
      apply hiV _ ⟨i,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩ hvo
      intro w hw k hk
      obtain ⟨hk',hpk⟩ := Finset.mem_filter.mp hk
      obtain ⟨l,hl,heq,ha⟩ := hsplit w hw k hk'
      exact ⟨l,Finset.mem_filter.mpr ⟨hl,heq.mp hpk⟩,ha⟩
    have hright : 2^(V.erase v).card ≤ (X.filter (fun k => ¬ P k)).card := by
      apply hiV _ ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩ hvo
      intro w hw k hk
      obtain ⟨hk',hpk⟩ := Finset.mem_filter.mp hk
      obtain ⟨l,hl,heq,ha⟩ := hsplit w hw k hk'
      exact ⟨l,Finset.mem_filter.mpr ⟨hl,fun hh => hpk (heq.mpr hh)⟩,ha⟩
    have hsum := add_le_add hleft hright
    rw [Finset.card_filter_add_card_filter_not] at hsum
    rw [← Finset.card_erase_add_one hv, pow_succ, mul_two]
    exact hsum

#print axioms stride_branching
end RiemannResearch.Analysis.PrimeRuns
