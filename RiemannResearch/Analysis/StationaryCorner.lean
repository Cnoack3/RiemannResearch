import RiemannResearch.Analysis.StationarySupport
import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.StationaryPrimeGap
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The near-two corner on sparse spectral supports

Source: the growing stationary recovery argument. At ordered indices n ≤ m
the two distances n - X and 2X + 1 - m each fit below 2n - m. Assign each pair
to the larger of these distances and sum the resulting reciprocal costs.
-/

noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.SharpStationary
open TwinPowerTransfer StationaryTwinAnchors SelectedRecovery

private def charge (i j : ℕ) : ℝ := if j ≤ i then 1 / (i:ℝ) else 0

private theorem charge_nonneg (i j : ℕ) : 0 ≤ charge i j := by
  unfold charge
  split <;> positivity

private theorem charge_sum {S : Finset ℕ} (f : ℕ → ℕ)
    (hp : ∀ n ∈ S, 1 ≤ f n) (hf : Set.InjOn f (↑S : Set ℕ)) (i : ℕ) :
    (∑ m ∈ S, charge i (f m)) ≤ 1 := by
  let A := S.filter (fun m => f m ≤ i)
  have hsub : A.image f ⊆ Icc 1 i := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    obtain ⟨hs, hi⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨hp m hs, hi⟩
  have hinj : Set.InjOn f (↑A : Set ℕ) := by
    intro a ha b hb
    exact hf (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (A.card:ℝ) * (1 / (i:ℝ)) ≤ 1
  by_cases hi : i = 0
  · simp [hi]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0:ℝ) < i), one_mul]
  exact_mod_cast hc

private def low (X n : ℕ) := n - X
private def high (X n : ℕ) := 2 * X + 1 - n

private def chargeTo (X n m : ℕ) :=
  charge (low X n) (high X m) + charge (high X n) (low X m)

private theorem chargeTo_sum {X : ℕ} {S : Finset ℕ} (hs : S ⊆ block X) (n : ℕ) :
    (∑ m ∈ S, chargeTo X n m) ≤ 2 := by
  have hb (m) (hm : m ∈ S) := mem_Ioc.mp (hs hm)
  have h₁ : ∀ m ∈ S, 1 ≤ low X m := by
    intro m hm
    have h := hb m hm
    unfold low
    omega
  have h₂ : ∀ m ∈ S, 1 ≤ high X m := by
    intro m hm
    have h := hb m hm
    unfold high
    omega
  have hi₁ : Set.InjOn (low X) (↑S : Set ℕ) := by
    intro a ha b hb' he
    have ha' := hb a ha
    have hb'' := hb b hb'
    unfold low at he
    omega
  have hi₂ : Set.InjOn (high X) (↑S : Set ℕ) := by
    intro a ha b hb' he
    have ha' := hb a ha
    have hb'' := hb b hb'
    unfold high at he
    omega
  unfold chargeTo
  rw [sum_add_distrib]
  exact (add_le_add (charge_sum (high X) h₂ hi₂ (low X n))
    (charge_sum (low X) h₁ hi₁ (high X n))).trans_eq (by norm_num)

private theorem ordered_corner {X n m : ℕ}
    (hn : n ∈ block X) (hm : m ∈ block X) (hnm : n ≤ m) :
    1 / corner n m ≤ chargeTo X n m + chargeTo X m n := by
  have hn' := mem_Ioc.mp hn
  have hm' := mem_Ioc.mp hm
  have hl : 0 < (low X n : ℝ) := by
    exact_mod_cast (show 0 < low X n by unfold low; omega)
  have hh : 0 < (high X m : ℝ) := by
    exact_mod_cast (show 0 < high X m by unfold high; omega)
  have he : corner n m = (↑(2 * n - m:ℕ) : ℝ) := by
    rw [corner, min_eq_left hnm, max_eq_right hnm, Nat.cast_sub (by omega : m ≤ 2 * n),
      Nat.cast_mul, Nat.cast_ofNat]
  have hl' : (low X n:ℝ) ≤ corner n m := by
    rw [he]
    exact_mod_cast (show low X n ≤ 2 * n - m by unfold low; omega)
  have hh' : (high X m:ℝ) ≤ corner n m := by
    rw [he]
    exact_mod_cast (show high X m ≤ 2 * n - m by unfold high; omega)
  unfold chargeTo
  rcases le_total (high X m) (low X n) with h | h
  · have ht : 1 / corner n m ≤ charge (low X n) (high X m) := by
      rw [charge, if_pos h]
      exact one_div_le_one_div_of_le hl hl'
    exact ht.trans ((le_add_of_nonneg_right (charge_nonneg _ _)).trans
      (le_add_of_nonneg_right (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _))))
  · have ht : 1 / corner n m ≤ charge (high X m) (low X n) := by
      rw [charge, if_pos h]
      exact one_div_le_one_div_of_le hh hh'
    exact ht.trans ((le_add_of_nonneg_left (charge_nonneg _ _)).trans
      (le_add_of_nonneg_left (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _))))

/-- A bound linear in the combined support sizes, with both orientations
and all diagonal terms retained. -/
theorem corner_sum {X : ℕ} {V W : Finset ℕ} (hv : V ⊆ block X) (hw : W ⊆ block X) :
    (∑ n ∈ V, ∑ m ∈ W, 1 / corner n m) ≤ 2 * ((V.card:ℝ) + W.card) := by
  have he (n m : ℕ) (hn : n ∈ V) (hm : m ∈ W) :
      1 / corner n m ≤ chargeTo X n m + chargeTo X m n := by
    rcases le_total n m with h | h
    · exact ordered_corner (hv hn) (hw hm) h
    · have hsym : corner n m = corner m n := by rw [corner, corner, min_comm, max_comm]
      rw [hsym, add_comm]
      exact ordered_corner (hw hm) (hv hn) h
  have row_cost (S U : Finset ℕ) (hu : U ⊆ block X) :
      (∑ n ∈ S, ∑ m ∈ U, chargeTo X n m) ≤ (S.card:ℝ) * 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n _ => chargeTo_sum hu n
  have hback := row_cost W V hv
  rw [sum_comm] at hback
  refine (sum_le_sum fun n hn => sum_le_sum fun m hm => he n m hn hm).trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add (row_cost V W hw) hback).trans_eq (by ring)

/-- A single linear scale covers the three cardinalities and both gap sums. -/
theorem common_support :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      ((row X).card:ℝ) ≤ B * size X ∧
      ((starts X).card:ℝ) ≤ B * size X ∧
      ((powers X).card:ℝ) ≤ B * size X ∧
      (∑ n ∈ row X, ∑ m ∈ starts X, 1 / |(n:ℝ) - m|) ≤ B * size X ∧
      (∑ n ∈ powers X, ∑ m ∈ powers X, 1 / |(n:ℝ) - m|) ≤ B * size X := by
  obtain ⟨C, hC, hg⟩ := StationaryPrimeGap.shift_gap
  obtain ⟨K, hK, hp⟩ := support_bounds
  have hP := P_pos
  let B := 1 + P + C + K
  refine ⟨B, by unfold B; linarith, ?_⟩
  filter_upwards [hg, hp, eventually_ge_atTop (3:ℕ)] with X hgap hs hx
  have hsz : 0 ≤ size X := (scale_pos hx).le
  have h₁ : P * size X ≤ B * size X := mul_le_mul_of_nonneg_right
    (by unfold B; linarith) hsz
  have h₂ : C * size X ≤ B * size X := mul_le_mul_of_nonneg_right
    (by unfold B; linarith) hsz
  have h₃ : K * size X ≤ B * size X := mul_le_mul_of_nonneg_right
    (by unfold B; linarith) hsz
  have hshift : (∑ n ∈ row X, ∑ m ∈ starts X, 1 / |(n:ℝ) - m|) ≤ C * size X := by
    rw [size, ← mul_div_assoc]
    exact hgap
  exact ⟨(row_card hx).trans h₁, (starts_card hx).trans h₁, hs.1.trans h₃,
    hshift.trans h₂, hs.2.trans h₃⟩

private theorem assemble_support {X : ℕ} (hx : 3 ≤ X) {V W : Finset ℕ}
    (hv : V ⊆ block X) (hw : W ⊆ block X) {B : ℝ} (hb : 1 ≤ B)
    (hv' : (V.card:ℝ) ≤ B * size X) (hw' : (W.card:ℝ) ≤ B * size X)
    (hg : (∑ n ∈ V, ∑ m ∈ W, 1 / |(n:ℝ) - m|) ≤ B * size X) :
    SupportBounds (B^2 + 4 * B) X V W := by
  have hs : 0 < size X := scale_pos hx
  have hb' : 0 < B := by linarith
  refine ⟨?_, hg.trans (mul_le_mul_of_nonneg_right (by nlinarith) hs.le),?_⟩
  · calc
      _ ≤ B * size X * (B * size X) :=
        mul_le_mul hv' hw' (Nat.cast_nonneg _) (by positivity)
      _ = B^2 * (size X)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine (corner_sum hv hw).trans ?_
    linarith only [hv', hw', mul_nonneg (sq_nonneg B) hs.le]

/-- The same bound handles translated prime starts and both full
prime-power supports in the square–cube measurement. -/
theorem both_support :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop,
      SupportBounds A X (row X) (starts X) ∧ SupportBounds A X (powers X) (powers X) := by
  obtain ⟨B, hb, h⟩ := common_support
  refine ⟨B^2 + 4 * B, by nlinarith,?_⟩
  filter_upwards [h, eventually_ge_atTop (3:ℕ)] with X hs hx
  obtain ⟨hr, hp, hq, hg, hg'⟩ := hs
  exact ⟨assemble_support hx (filter_subset _ _) (filter_subset _ _) hb hr hp hg,
    assemble_support hx (filter_subset _ _) (filter_subset _ _) hb hq hq hg'⟩

end RiemannResearch.Analysis.SharpStationary
