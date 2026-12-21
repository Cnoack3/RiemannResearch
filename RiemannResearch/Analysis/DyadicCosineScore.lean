import RiemannResearch.Analysis.CosineAutocorrelation
import Mathlib.Tactic

/-!
# Integer score for the dyadic cosine test

The zeroth and positive low lags have different limiting weights.
For an unknown high lag, a negative coefficient is charged at the
full zeroth weight. A positive coefficient contributes a lower bound
of zero. Rounding a proposed vector can therefore never hide a deficit.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.CosineCertificate

def dyad (n k : ℕ) : ℤ := 4 * ((n-k : ℕ) : ℤ) - ((2*n-k : ℕ) : ℤ)

def remainder (n : ℕ) (D : ℤ) (u : List ℤ) (k : ℕ) : ℤ :=
  copies k * (D^2 * dyad n k - lag u k)

def weight (n k : ℕ) : ℤ := if k = 0 then 3*(n:ℤ)^2 + 1 else 3*(k:ℤ)

def gain (n : ℕ) (D : ℤ) (u : List ℤ) (k : ℕ) : ℤ :=
  let a := remainder n D u k
  if k < n then a * weight n k else min a 0 * weight n 0

def score (n : ℕ) (D : ℤ) (u : List ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => score n D u k + gain n D u k

def sectionScore (n : ℕ) (D : ℤ) (u : List ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | b+1 => sectionScore n D u a b + gain n D u (a+b)

theorem score_add (n : ℕ) (D : ℤ) (u : List ℤ) (a b : ℕ) :
    score n D u (a+b) = score n D u a + sectionScore n D u a b := by
  induction b with
  | zero => simp [sectionScore]
  | succ b ih =>
    rw [Nat.add_succ,score,ih,sectionScore,add_assoc]

theorem score_eq (n m : ℕ) (D : ℤ) (u : List ℤ) :
    score n D u m = ∑ k ∈ range m, gain n D u k := by
  induction m with
  | zero => simp [score]
  | succ k ih => rw [score,ih,sum_range_succ]

end RiemannResearch.Analysis.CosineCertificate
