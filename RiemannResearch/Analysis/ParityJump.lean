import RiemannResearch.Analysis.AlternatingGaps
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Stieltjes jumps of a finite parity path

The path starts at +1 and is right continuous. Its half-increments
are a signed measure with unit atoms. The total variation is Mathlib's
signed-measure total variation, computed by the Jordan decomposition.
-/

noncomputable section
open Finset MeasureTheory
namespace RiemannResearch.Analysis.AlternatingGaps

def atoms (s : Finset ℝ) : Measure ℝ := ∑ x ∈ s, Measure.dirac x

instance (s : Finset ℝ) : IsFiniteMeasure (atoms s) := by
  constructor
  rw [atoms, Measure.finsetSum_apply]
  simp

theorem atoms_apply (s : Finset ℝ) (B : Set ℝ) [DecidablePred (· ∈ B)] :
    atoms s B = ((s.filter (· ∈ B)).card : ENNReal) := by
  rw [atoms, Measure.finsetSum_apply]
  simp [Measure.dirac_apply, Set.indicator]

theorem atoms_real (s : Finset ℝ) (B : Set ℝ) [DecidablePred (· ∈ B)] :
    (atoms s).real B = ∑ x ∈ s, if x ∈ B then (1 : ℝ) else 0 := by
  rw [Measure.real, atoms_apply, ← sum_filter]
  simp

theorem atoms_integral (s : Finset ℝ) (f : ℝ → ℂ) :
    (∫ x, f x ∂atoms s) = ∑ x ∈ s, f x := by
  rw [atoms, integral_finsetSum_measure (fun i _ => integrable_dirac (a := i) (by finiteness))]
  simp

def path (s : Finset ℝ) (t : ℝ) := (-1 : ℝ) ^ (s.filter (· ≤ t)).card

def mark (s : Finset ℝ) (x : ℝ) := -((-1 : ℝ) ^ (s.filter (· < x)).card)

theorem mark_cases (s : Finset ℝ) (x : ℝ) : mark s x = 1 ∨ mark s x = -1 := by
  unfold mark
  generalize (s.filter (· < x)).card = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h <;> simp only [neg_eq_iff_eq_neg] at h <;> simp [h]

def jumpParts (s : Finset ℝ) : JordanDecomposition ℝ where
  posPart := atoms (s.filter (fun x => mark s x = 1))
  negPart := atoms (s.filter (fun x => ¬mark s x = 1))
  mutuallySingular := by
    classical
    let B := s.filter (fun x => ¬mark s x = 1)
    refine ⟨(B : Set ℝ), B.measurableSet, ?_, ?_⟩
    · rw [atoms_apply]
      simp only [SetLike.mem_coe, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff,
        mem_filter, and_imp]
      intro x _ hx hB
      exact (mem_filter.mp hB).2 hx
    · change atoms B (B : Set ℝ)ᶜ = 0
      rw [atoms_apply]
      simp

def halfJump (s : Finset ℝ) := (jumpParts s).toSignedMeasure

theorem variation (s : Finset ℝ) : (halfJump s).totalVariation = atoms s := by
  rw [halfJump, SignedMeasure.totalVariation,
    JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  exact sum_filter_add_sum_filter_not s (fun x => mark s x = 1) Measure.dirac

theorem halfJump_apply (s : Finset ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    [DecidablePred (· ∈ B)] :
    halfJump s B = ∑ x ∈ s, if x ∈ B then mark s x else 0 := by
  rw [halfJump, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hB]
  · dsimp only [jumpParts]
    rw [atoms_real, atoms_real, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases mark_cases s x with h | h <;> by_cases hx : x ∈ B <;> norm_num [h, hx]

theorem path_prefix (s : Finset ℝ) (t : ℝ) :
    path s t - 1 = 2 * halfJump s (Set.Iic t) := by
  rw [halfJump_apply s measurableSet_Iic]
  simp only [Set.mem_Iic]
  rw [← sum_filter, mul_sum]
  have he := last_site (s.filter (· ≤ t)) (fun _ => -1)
  rw [prod_const] at he
  refine he.trans (sum_congr rfl fun x hx => ?_)
  have hfil : (s.filter (· ≤ t)).filter (· < x) = s.filter (· < x) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans (mem_filter.mp hx).2⟩, h.2⟩⟩
  rw [hfil, prod_const, mark]
  ring

/-- Stieltjes characterization on every half-open interval, including when
either endpoint itself is an atom. -/
theorem increment (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b) :
    path s b - path s a = 2 * halfJump s (Set.Ioc a b) := by
  have he : halfJump s (Set.Iic b) - halfJump s (Set.Iic a) =
      halfJump s (Set.Ioc a b) := by
    rw [halfJump_apply s measurableSet_Iic, halfJump_apply s measurableSet_Iic,
      halfJump_apply s measurableSet_Ioc, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases ha : x ≤ a
    · simp [ha, ha.trans hab, ha.not_gt]
    · simp [ha, lt_of_not_ge ha]
  rw [← he, mul_sub, ← path_prefix, ← path_prefix]
  ring

theorem rectangle (s : Finset ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    path s b * path s d - path s b * path s c -
    path s a * path s d + path s a * path s c =
      4 * halfJump s (Set.Ioc a b) * halfJump s (Set.Ioc c d) := by
  calc
    _ = (path s b - path s a) * (path s d - path s c) := by ring
    _ = _ := by rw [increment _ hab, increment _ hcd]; ring

theorem oriented_pair (s : Finset ℝ) {x y : ℝ} (hx : x ∈ s) (hxy : x < y) :
    mark s x * mark s y = -((-1 : ℝ)^(middle s x y).card) := by
  have hd : Disjoint (s.filter (· < x)) (middle s x y) := by
    apply disjoint_left.mpr
    intro z hz hw
    exact (mem_filter.mp hz).2.not_gt (mem_filter.mp hw).2.1
  have hf : s.filter (· < y) = insert x (s.filter (· < x) ∪ middle s x y) := by
    ext z
    simp only [mem_filter, mem_insert, mem_union, middle]
    constructor
    · rintro ⟨h,hzy⟩
      rcases lt_trichotomy z x with hz|hz|hz
      · exact Or.inr (Or.inl ⟨h,hz⟩)
      · exact Or.inl hz
      · exact Or.inr (Or.inr ⟨h,hz,hzy⟩)
    · rintro (rfl | ⟨h,hz⟩ | ⟨h,_,hz⟩)
      · exact ⟨hx,hxy⟩
      · exact ⟨h,hz.trans hxy⟩
      · exact ⟨h,hz⟩
  have he : ((-1 : ℝ)^(s.filter (· < x)).card)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [mark, mark, hf, card_insert_of_notMem (by simp [middle]), card_union_of_disjoint hd,
    pow_succ, pow_add]
  linear_combination -((-1 : ℝ)^(middle s x y).card) * he

end RiemannResearch.Analysis.AlternatingGaps
