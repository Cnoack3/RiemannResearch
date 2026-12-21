import RiemannResearch.Analysis.FZShiftLags
import Mathlib.Tactic

/-!
# A finite cosine square with integer coefficients

The coefficient at lag k is a dot product with the k-fold shift.
Both the coefficient computation and the real nonnegativity argument
work with zero padding. There is no restriction on the signs of the taps.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.CosineCertificate
open CosinePacket

def tapDot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a::u, b::v => a*b + tapDot u v

def lag (u : List ℤ) (k : ℕ) : ℤ := tapDot u (u.drop k)

def copies (k : ℕ) : ℤ := if k = 0 then 1 else 2

private theorem lin_range (u : List ℤ) (m : ℕ)
    (hm : u.length ≤ m) (f : ℕ → ℝ) :
    ∑ k ∈ range m, ((u.drop k).headD 0 : ℤ) * f k = lin u f := by
  induction u generalizing m f with
  | nil => simp [lin,List.headD]
  | cons a u ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [sum_range_succ']
      simp only [List.drop_succ_cons,List.drop_zero,List.headD_cons]
      rw [ih m (by simpa using hm) (fun k => f (k+1)),lin,add_comm]

private theorem lag_cons (a : ℤ) (u : List ℤ) (k : ℕ) :
    lag (a::u) (k+1) = a * (u.drop k).headD 0 + lag u (k+1) := by
  rw [lag,lag,List.drop_succ_cons, ← List.drop_drop]
  have hz : tapDot u [] = 0 := by cases u <;> rfl
  cases u.drop k <;> simp [tapDot,List.headD,hz]

/-- The lag list of the shifted-packet construction can be evaluated
one dot product at a time. This also permits independent integer checks
of disjoint groups of lags. -/
theorem lags_by_index (u : List ℤ) (m : ℕ) (hm : u.length ≤ m) (f : ℕ → ℝ) :
    ∑ k ∈ range m, (copies k : ℝ) * lag u k * f k = lin (lags u) f := by
  induction u with
  | nil => simp [lag,tapDot,lags,lin]
  | cons a u ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have hu : u.length ≤ m := by simpa using hm
      have h0 : lag (a::u) 0 = a*a + lag u 0 := by simp [lag,tapDot]
      rw [lags,lin_merge,lin,lin_map,← ih (by omega),
        ← lin_range u m hu (fun k => f (k+1)), Finset.mul_sum,
        sum_range_succ',sum_range_succ']
      simp only [h0,lag_cons,copies,Nat.succ_ne_zero,if_false,if_true,Int.cast_add,
        Int.cast_mul,Int.cast_ofNat,Int.cast_one,one_mul]
      have hs (k : ℕ) : 2 * ((a:ℝ) * (u.drop k).headD 0 + lag u (k+1)) * f (k+1) =
          2 * (lag u (k+1):ℝ) * f (k+1) + 2*a*((u.drop k).headD 0 * f (k+1)) := by
        ring
      simp_rw [hs]
      rw [sum_add_distrib]
      ring

end RiemannResearch.Analysis.CosineCertificate
