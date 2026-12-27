import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# The prime compression of the two-step shift

Source: user-provided unsquared zeta Gram and log-generator commutator.
We work on a common finite section 0,...,X with 0 a dummy coordinate
annihilated by the prime projection. The upper endpoint of a pair is at most X.
The zero-frequency question concerns the ranks as X increases.
-/

noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace RiemannResearch.Analysis.PrimeShift

abbrev Site (X : ℕ) := Fin (X+1)
abbrev Block (X : ℕ) := Matrix (Site X) (Site X) ℂ
abbrev Twin (n : ℕ) := n.Prime ∧ (n+2).Prime

def starts (X : ℕ) := (range (X+1)).filter fun n => Twin n ∧ n+2 ≤ X

theorem mem_starts (X n : ℕ) : n ∈ starts X ↔ Twin n ∧ n+2 ≤ X := by
  simp only [starts, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by omega,h⟩⟩

def P (X : ℕ) : Block X := diagonal fun j => if j.val.Prime then 1 else 0
def D (X : ℕ) : Block X := diagonal fun j => (Real.log j.val : ℂ)
def S2 (X : ℕ) : Block X := Matrix.of fun i j => if i.val = j.val+2 then 1 else 0
def T (X : ℕ) : Block X := P X * S2 X * P X
def C (X : ℕ) : Block X := D X * T X - T X * D X

def gap (n : ℕ) := Real.log ((n:ℝ)+2) - Real.log n

theorem gap_eq {n : ℕ} (hn : 0 < n) :
    gap n = Real.log (((n:ℝ)+2)/n) := by
  rw [Real.log_div (by positivity) (by positivity)]
  rfl

theorem gap_pos {n : ℕ} (hn : 0 < n) : 0 < gap n :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

def column (X : ℕ) (w : ℕ → ℂ) (j : Site X) : ℂ :=
  if j.val ∈ starts X then w j.val else 0

def weighted (X : ℕ) (w : ℕ → ℂ) : Block X :=
  Matrix.of fun i j => if i.val = j.val+2 then column X w j else 0

theorem shift_eq (X : ℕ) : T X = weighted X (fun _ => 1) := by
  ext i j
  simp only [T, P, diagonal_mul, mul_diagonal, S2, of_apply, weighted, column, mem_starts]
  by_cases h : i.val = j.val+2
  · have hx : j.val+2 ≤ X := by omega
    by_cases hj : j.val.Prime <;> simp [h, hx, Twin, hj]
  · simp [h]

theorem commutator_eq (X : ℕ) :
    C X = weighted X (fun n => (gap n : ℂ)) := by
  ext i j
  simp only [C, D, shift_eq, Matrix.sub_apply, diagonal_mul, mul_diagonal, weighted, of_apply,
    column]
  by_cases h : i.val = j.val+2
  · by_cases h' : j.val ∈ starts X <;> simp [h, h', gap]
  · simp [h]

theorem commutator_compress (X : ℕ) :
    C X = P X * (D X * S2 X - S2 X * D X) * P X := by
  ext i j
  simp only [C, T, P, D, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- Orthogonality of the shifted columns including the endpoint cutoff. -/
theorem normal_eq (X : ℕ) (w : ℕ → ℂ) :
    (weighted X w)ᴴ * weighted X w =
      diagonal (fun j => star (column X w j) * column X w j) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, weighted, of_apply]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    by_cases h : i.val+2 ≤ X
    · let r : Site X := ⟨i.val+2, by omega⟩
      rw [sum_eq_single r]
      · simp [r]
      · intro b _ hbr
        have hb : b.val ≠ i.val+2 := fun e => hbr (Fin.ext e)
        simp [hb]
      · simp
    · have hh (b : Site X) : b.val ≠ i.val+2 := by omega
      simp [hh, column, mem_starts, h]
  · rw [diagonal_apply_ne _ hij]
    apply sum_eq_zero
    intro b _
    by_cases h : b.val = i.val+2
    · have hb : b.val ≠ j.val+2 := fun e => hij (Fin.ext (by omega))
      simp [hb]
    · simp [h]

theorem rank_weighted (X : ℕ) (w : ℕ → ℂ) (hw : ∀ n ∈ starts X, w n ≠ 0) :
    (weighted X w).rank = (starts X).card := by
  classical
  rw [← rank_conjTranspose_mul_self, normal_eq, rank_diagonal, Fintype.card_subtype]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    by_contra h
    simp [column, h] at hi
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro n hn
    have h := (mem_starts X n).mp hn
    refine ⟨⟨n, by omega⟩, ?_, rfl⟩
    simp [column, hn, hw n hn]

theorem rank_shift (X : ℕ) : (T X).rank = (starts X).card := by
  rw [shift_eq]
  exact rank_weighted _ _ fun _ _ => one_ne_zero

theorem rank_commutator (X : ℕ) : (C X).rank = (T X).rank := by
  rw [rank_shift, commutator_eq]
  refine rank_weighted _ _ fun n hn => ?_
  exact Complex.ofReal_ne_zero.mpr (gap_pos ((mem_starts X n).mp hn).1.1.pos).ne'

theorem unbounded_iff :
    (∀ k : ℕ, ∃ X : ℕ, k < (T X).rank) ↔ (∀ N : ℕ, ∃ p > N, Twin p) := by
  simp only [rank_shift]
  constructor
  · intro h N
    obtain ⟨X,hX⟩ := h (N+1)
    by_contra! hno
    apply (not_le_of_gt hX)
    rw [← card_range (N+1)]
    apply card_le_card
    intro p hp
    rw [mem_range]
    exact Nat.lt_succ_of_le (le_of_not_gt (fun he => hno p he ((mem_starts X p).mp hp).1))
  · intro h k
    induction k with
    | zero =>
      obtain ⟨p,_,hp⟩ := h 0
      exact ⟨p+2, card_pos.mpr ⟨p, (mem_starts _ _).mpr ⟨hp, le_rfl⟩⟩⟩
    | succ k ih =>
      obtain ⟨X,hX⟩ := ih
      obtain ⟨p,hp,ht⟩ := h X
      have he : starts X ⊂ starts (p+2) := by
        constructor
        · intro n hn
          obtain ⟨ht',hn'⟩ := (mem_starts _ _).mp hn
          exact (mem_starts _ _).mpr ⟨ht', by omega⟩
        · intro hsub
          have ha := (mem_starts X p).mp (hsub ((mem_starts _ _).mpr ⟨ht, le_rfl⟩))
          omega
      exact ⟨p+2, lt_of_le_of_lt hX (card_lt_card he)⟩

end RiemannResearch.Analysis.PrimeShift
