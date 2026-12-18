import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Real.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-! # Vandermonde orientation and joint parity

Source: user discussion of the sign of the concatenated Vandermonde.
The two blocks are sorted separately. Sorting the concatenation would
erase exactly the sign of interest.
-/

noncomputable section
open Matrix Finset
namespace RiemannResearch.Analysis.VandermondeParity

variable {m n : ℕ}

private theorem triangular (v : Fin n → ℝ) :
    (vandermonde v).det = ∏ i, ∏ j, if i < j then v j - v i else 1 := by
  rw [det_vandermonde]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  congr 1
  ext j
  simp

/-- Exact block factorization, including the sign of every cross factor. -/
theorem det_append (A : Fin m → ℝ) (X : Fin n → ℝ) :
    (vandermonde (Fin.append A X)).det =
      (vandermonde A).det * (vandermonde X).det * ∏ i, ∏ j, (X j - A i) := by
  have h₁ (i : Fin m) (j : Fin n) : i.castAdd n < Fin.natAdd m j := by
    change i.val < m + j.val
    omega
  have h₂ (i j : Fin m) : i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl
  rw [triangular, triangular, triangular, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add (a := m) (b := n), h₂, Fin.natAdd_lt_natAdd_iff,
    h₁, fun (i : Fin n) (j : Fin m) => not_lt_of_ge (h₁ j i).le,
    Fin.append_left, Fin.append_right, if_true, if_false, prod_const_one, one_mul]
  rw [prod_mul_distrib]
  ring

theorem det_pos {X : Fin n → ℝ} (hx : StrictMono X) : 0 < (vandermonde X).det := by
  rw [det_vandermonde]
  exact prod_pos fun _ _ => prod_pos fun _ h => sub_pos.mpr (hx (mem_Ioi.mp h))

def orient : ℝ →* ℝ where
  toFun x := x / |x|
  map_one' := by simp
  map_mul' a b := by rw [abs_mul, div_mul_div_comm]

theorem orient_eq (x : ℝ) : orient x = Real.sign x := by
  change x / |x| = _
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

def leftEnd (A : Fin (m * 2) → ℝ) (i : Fin m) := A (finProdFinEquiv (i, (0 : Fin 2)))
def rightEnd (A : Fin (m * 2) → ℝ) (i : Fin m) := A (finProdFinEquiv (i, (1 : Fin 2)))

theorem ends_lt {A : Fin (m * 2) → ℝ} (ha : StrictMono A) (i : Fin m) :
    leftEnd A i < rightEnd A i := by
  apply ha
  simp [Fin.lt_def, finProdFinEquiv]

theorem pair_sign {a b x : ℝ} (hab : a < b) (hxa : x ≠ a) (hxb : x ≠ b) :
    orient ((x-a)*(x-b)) = if a < x ∧ x ≤ b then -1 else 1 := by
  rw [orient_eq]
  rcases lt_or_gt_of_ne hxa with h | h
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (sub_neg.mpr (h.trans hab))), if_neg (fun he => h.not_gt he.1)]
  rcases lt_or_gt_of_ne hxb with k | k
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h)
      (sub_neg.mpr k)), if_pos ⟨h, k.le⟩]
  · rw [Real.sign_of_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr k)),
      if_neg (fun he => k.not_ge he.2)]

/-- One sign for each observed point. -/
def weight (A : Fin (m * 2) → ℝ) (x : ℝ) : ℝ :=
  ∏ i, if leftEnd A i < x ∧ x ≤ rightEnd A i then (-1 : ℝ) else 1

theorem orientation {A : Fin (m * 2) → ℝ} {X : Fin n → ℝ}
    (ha : StrictMono A) (hx : StrictMono X) (hne : ∀ j i, X j ≠ A i) :
    Real.sign (vandermonde (Fin.append A X)).det = ∏ j, weight A (X j) := by
  rw [← orient_eq, det_append, map_mul, map_mul, orient_eq, orient_eq,
    Real.sign_of_pos (det_pos ha), Real.sign_of_pos (det_pos hx), one_mul, one_mul,
    prod_comm, map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp (finProdFinEquiv (m := m) (n := 2)) (fun i => X j - A i),
    Fintype.prod_prod_type, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_two]
  exact pair_sign (ends_lt ha i) (hne j _) (hne j _)

/-- The exact joint parity of half-open intervals, including empty blocks. -/
theorem sign_append {A : Fin (m * 2) → ℝ} {X : Fin n → ℝ}
    (ha : StrictMono A) (hx : StrictMono X) (hne : ∀ j i, X j ≠ A i) :
    Real.sign (vandermonde (Fin.append A X)).det =
      (-1 : ℝ) ^ (∑ i, (univ.filter (fun j => leftEnd A i < X j ∧ X j ≤ rightEnd A i)).card) := by
  rw [orientation ha hx hne]
  unfold weight
  rw [prod_comm, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter, prod_const]

def ordered (s : Finset ℝ) : Fin s.card → ℝ := s.orderEmbOfFin rfl

theorem ordered_card (s : Finset ℝ) (a b : ℝ) :
    (univ.filter (fun j => a < ordered s j ∧ ordered s j ≤ b)).card =
      (s.filter (fun x => a < x ∧ x ≤ b)).card := by
  have he : univ.image (ordered s) = s := by
    simp [ordered]
  have hin : Function.Injective (ordered s) := (s.orderEmbOfFin rfl).injective
  rw [← card_image_of_injective _ hin, ← Finset.filter_image (p := fun x => a < x ∧ x ≤ b), he]

end RiemannResearch.Analysis.VandermondeParity
