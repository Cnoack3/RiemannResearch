import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A projected Gram estimate for missed critical-line signs

The off-line span compression is motivated by Lamzouri, arXiv:2609.02882.
We use one charge per critical copy in a cell, averaging over the *other*
critical copies there. All the data here are finite real coordinates.
See SPARSE_SIGN_BAND.md for their realization in the Fourier space.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.SignCompression

variable {ι : Type*} [Fintype ι] {D : ℝ}

/-- D counts the whole block. The labels index the critical copies only.
The upper compression has r diagonal entries b. The projected critical
vectors have m real coordinates, allowing complex coordinates to be split. -/
structure Frame (ι : Type*) [Fintype ι] (D : ℝ) where
  r : ℕ
  m : ℕ
  K : ι → ι → ℝ
  u : ι → Fin m → ℝ
  b : Fin r → ℝ
  diag : ∀ i, K i i = 1
  rank : 2 * (r:ℝ) ≤ D - Fintype.card ι
  trace : ∑ l, b l = D - Fintype.card ι + ∑ i, ∑ l, u i l * u i l

namespace Frame
variable (F : Frame ι D)

def p (i j : ι) := ∑ l, F.u i l * F.u j l

def a (i : ι) := F.p i i

def g (i j : ι) := (F.K i j - F.p i j)^2

def energy := (∑ l, F.b l ^ 2) + ∑ i, ∑ j, F.g i j

/-- Remainder from the rank bound, upper diagonal, and projected lengths. -/
def remainder := 2 * (D - Fintype.card ι - 2 * F.r) +
  (∑ l, (F.b l - 2)^2) + ∑ i, F.a i ^ 2

theorem a_nonneg (i : ι) : 0 ≤ F.a i := by
  unfold a p
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem remainder_nonneg : 0 ≤ F.remainder := by
  have hr := sub_nonneg.mpr F.rank
  unfold remainder
  positivity

variable [DecidableEq ι]

def near (x : ι → ℝ) (h : ℝ) (i : ι) :=
  (Finset.univ.erase i).filter fun j => |x i - x j| ≤ h

def charge (x : ι → ℝ) (h : ℝ) (i : ι) :=
  2 * F.a i + ∑ j ∈ near x h i, F.g i j

def far (x : ι → ℝ) (h : ℝ) :=
  ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ |x i - x j| ≤ h), F.g i j

theorem charge_nonneg (x : ι → ℝ) (h : ℝ) (i : ι) : 0 ≤ F.charge x h i :=
  add_nonneg (mul_nonneg (by norm_num) (F.a_nonneg i))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem far_nonneg (x : ι → ℝ) (h : ℝ) : 0 ≤ F.far x h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- No discarded signs or norm terms in the compressed energy. -/
theorem energy_eq (x : ι → ℝ) (h : ℝ) :
    F.energy = D + (D - Fintype.card ι) + (∑ i, F.charge x h i) +
      F.far x h + F.remainder := by
  have ht : (∑ l, F.b l) = D - Fintype.card ι + ∑ i, F.a i := F.trace
  have hb : ∑ l, (F.b l - 2)^2 = (∑ l, F.b l^2) - 4*(∑ l, F.b l) + 4*F.r := by
    simp_rw [show ∀ l, (F.b l - 2)^2 = F.b l^2 - 4*F.b l + 4 from fun l => by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  have hi (i : ι) : ∑ j, F.g i j =
      1 - 4 * F.a i + F.a i ^ 2 + F.charge x h i +
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ |x i - x j| ≤ h), F.g i j := by
    have he : F.g i i = (1 - F.a i)^2 := by rw [g, F.diag]; rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he, charge, near,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
          (fun j => |x i - x j| ≤ h) (F.g i)]
    ring
  unfold energy remainder far
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hb, ht]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

omit [DecidableEq ι] in
/-- Linearization at the lower kernel value c. -/
theorem pair_le {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {i j : ι} (hk : c ≤ F.K i j) :
    c^2 ≤ F.g i j + F.a i + F.a j := by
  have hp : 2 * F.p i j ≤ F.a i + F.a j := by
    unfold a p
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => by nlinarith [sq_nonneg (F.u i l - F.u j l)]
  have hu := mul_le_of_le_one_left (add_nonneg (F.a_nonneg i) (F.a_nonneg j)) hc'
  unfold g
  linarith only [mul_le_mul_of_nonneg_left hp hc, hu, mul_le_mul_of_nonneg_left hk hc,
    sq_nonneg (F.K i j - F.p i j - c)]

/-- At least two critical copies in one cell. Each row is used at most
once, even when there are arbitrarily many copies in the cell. -/
theorem cluster_le {x : ι → ℝ} {h c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hk : ∀ i j, |x i - x j| ≤ h → c ≤ F.K i j)
    (S : Finset ι) (hs : 1 < S.card) (hS : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ h) :
    c^2 * S.card ≤ ∑ i ∈ S, F.charge x h i := by
  have hpos : 0 < (S.card:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hs)
  have hrow (i : ι) (hi : i ∈ S) :
      ((S.card:ℝ)-1)*c^2 + (S.card:ℝ)*F.a i - (∑ j ∈ S, F.a j) ≤
        ((S.card:ℝ)-1) * F.charge x h i := by
    have hsub : S.erase i ⊆ near x h i := by
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,hS i hi j hj'⟩
    have ha := Finset.sum_le_sum (s := S.erase i) fun j hj =>
      F.pair_le hc hc' (hk i j (hS i hi j (Finset.mem_of_mem_erase hj)))
    have he := Finset.add_sum_erase S F.a hi
    have hb : ∑ j ∈ S.erase i, F.g i j ≤
        ((S.card:ℝ)-1) * ∑ j ∈ near x h i, F.g i j := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by have hh : (2:ℝ) ≤ S.card := by exact_mod_cast hs
            linarith)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hi, Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one] at ha
    unfold charge
    linarith only [ha,he,hb]
  have hh := Finset.sum_le_sum hrow
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hh]

/-- info: 'RiemannResearch.Analysis.SignCompression.Frame.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_eq

/-- info: 'RiemannResearch.Analysis.SignCompression.Frame.cluster_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_le

end Frame
end RiemannResearch.Analysis.SignCompression
