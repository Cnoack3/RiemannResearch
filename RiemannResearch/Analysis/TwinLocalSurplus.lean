/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinMobiusThree
import RiemannResearch.Analysis.TwinMobiusMoving
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# Local signed sums for the depth-three screen

At least one endpoint of every allowed positive edge has zero excess.
A diagonal entry is allowed outside the cubic candidates. The resulting
lower bound is finite. Positivity on unbounded windows remains open.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {m p q : ℕ} {y : ℕ → ℝ}

/-- Only the positive part needs a support restriction. -/
def allowedEdge (m p q : ℕ) : Prop :=
  p ∉ singleRows m ∨ q ∉ singleRows m ∨
    (p ≠ q ∧ p ≤ q + 3*m^2 ∧ q ≤ p + 3*m^2)

theorem allowedEdge_zero (hm : 13 ≤ m)
    (hp : p ∈ primeRows (cubeWindow m)) (hq : q ∈ primeRows (cubeWindow m))
    (hyp : y p ≤ 1) (hyq : y q ≤ 1) (h : allowedEdge m p q) :
    excess (moving m 3 y) p = 0 ∨ excess (moving m 3 y) q = 0 := by
  by_cases ep : excess (moving m 3 y) p = 0
  · exact Or.inl ep
  right
  by_contra eq
  rcases h with h | h | ⟨hne,h₁,h₂⟩
  · exact h (mem_filter.mpr ⟨hp,mem_image.mpr (three_single_support hm hp hyp ep)⟩)
  · exact h (mem_filter.mpr ⟨hq,mem_image.mpr (three_single_support hm hq hyq eq)⟩)
  · rcases lt_or_gt_of_ne hne with hl | hl
    · exact (not_lt_of_ge h₂) (three_leak_gap hm hp hq hyp hyq ep eq hl)
    · exact (not_lt_of_ge h₁) (three_leak_gap hm hq hp hyq hyp eq ep hl)

private theorem edge_sum_le (P : Finset ℕ) (F z v : ℕ → ℕ → ℝ)
    (u : ℕ → ℝ)
    (h : ∀ p ∈ P, ∀ q ∈ P, F p q ≤ z p q + v q p)
    (hu : ∀ p ∈ P, ∑ q ∈ P, (z p q + v p q) ≤ 2 * u p) :
    ∑ p ∈ P, ∑ q ∈ P, F p q ≤ 2 * ∑ p ∈ P, u p := by
  refine (sum_le_sum fun p hp => sum_le_sum (h p hp)).trans ?_
  have hswap : (∑ p ∈ P, ∑ q ∈ P, v q p) = ∑ q ∈ P, ∑ p ∈ P, v q p := sum_comm
  have hb := sum_le_sum hu
  simp only [sum_add_distrib] at hb ⊢
  rw [hswap, mul_sum]
  exact hb

private theorem moving_unit (m : ℕ) (hy : 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ moving m 3 y p ∧ moving m 3 y p ≤ 1 := by
  unfold moving rough negWeight
  split_ifs <;> first | exact hy | exact ⟨le_rfl, zero_le_one⟩

/-- Directed signed flows may be chosen after observing the readings.
A loop uses both incoming and outgoing capacity at its single endpoint. -/
theorem local_flow_surplus (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1)
    (F : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ primeRows (cubeWindow m), ∀ q ∈ primeRows (cubeWindow m),
      0 < F p q → allowedEdge m p q)
    (hb : ∀ p ∈ primeRows (cubeWindow m),
      ∑ q ∈ primeRows (cubeWindow m), (max (F p q) 0 + max (F q p) 0) ≤
        2 * moving m 3 y p) :
    ∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m), F p q ≤
      2 * (credit (cubeWindow m) y - cost (cubeWindow m) y) := by
  let P := primeRows (cubeWindow m)
  let w := moving m 3 y
  let z := fun p q => if excess w p = 0 then max (F p q) 0 else (0 : ℝ)
  have hz (p q : ℕ) : 0 ≤ z p q := by
    unfold z
    split <;> first | exact le_max_right _ _ | exact le_rfl
  have hedge (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
      F p q ≤ z p q + (if excess w q = 0 then max (F p q) 0 else 0) := by
    by_cases h : 0 < F p q
    · rcases allowedEdge_zero hm hp hq (hy p hp).2 (hy q hq).2 (hs p hp q hq h) with ep | eq
      · change excess w p = 0 at ep
        unfold z
        rw [if_pos ep]
        exact (le_max_left _ _).trans (le_add_of_nonneg_right (by
          split <;> first | exact le_max_right _ _ | exact le_rfl))
      · change excess w q = 0 at eq
        rw [if_pos eq]
        exact (le_max_left _ _).trans (le_add_of_nonneg_left (hz p q))
    exact (le_of_not_gt h).trans (add_nonneg (hz p q) (by
      split <;> first | exact le_max_right _ _ | exact le_rfl))
  have hgap : credit (cubeWindow m) y - cost (cubeWindow m) y =
      credit (cubeWindow m) w - cost (cubeWindow m) w := by
    change _ = credit (cubeWindow m) (moving m 3 y) - cost (cubeWindow m) (moving m 3 y)
    linarith only [moving_gap (by omega : 2 ≤ m) 3 hy]
  rw [hgap, surplus_exact]
  refine edge_sum_le P F z (fun p q => if excess w p = 0 then max (F q p) 0 else 0)
    (fun p => min (w p) (primeBit (p+2))) hedge ?_
  intro p hp
  by_cases ep : excess w p = 0
  · have hw : w p ≤ primeBit (p+2) := by
      have h : w p - primeBit (p+2) ≤ excess w p := le_max_left _ _
      rw [ep] at h
      exact sub_nonpos.mp h
    simp only [z, if_pos ep, min_eq_left hw]
    exact hb p hp
  · simp only [z, if_neg ep, add_zero, sum_const_zero]
    have hw : 0 ≤ w p := (moving_unit m (hy p hp)).1
    have hbit : 0 ≤ primeBit (p+2) := by
      unfold primeBit
      split <;> first | exact zero_le_one | exact le_rfl
    exact mul_nonneg (by norm_num) (le_min hw hbit)

/-- Weighted row and column sums suffice. Negative coefficients can be
nonlocal, and the coefficient matrix need not be symmetric. -/
theorem local_quadratic_surplus (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1)
    (A : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ primeRows (cubeWindow m), ∀ q ∈ primeRows (cubeWindow m),
      0 < A p q → allowedEdge m p q)
    (hb : ∀ p ∈ primeRows (cubeWindow m),
      ∑ q ∈ primeRows (cubeWindow m),
        (max (A p q) 0 + max (A q p) 0) * moving m 3 y q ≤ 2) :
    ∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m),
      A p q * moving m 3 y p * moving m 3 y q ≤
      2 * (credit (cubeWindow m) y - cost (cubeWindow m) y) := by
  let w := moving m 3 y
  have hw (p) (hp : p ∈ primeRows (cubeWindow m)) : 0 ≤ w p :=
    (moving_unit m (hy p hp)).1
  refine local_flow_surplus hm hy (fun p q => A p q * w p * w q) ?_ ?_
  · intro p hp q hq h
    apply hs p hp q hq
    apply lt_of_not_ge
    intro ha
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha (hw p hp)) (hw q hq))) h
  · intro p hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb p hp) (hw p hp))
    rw [sum_mul]
    apply sum_le_sum
    intro q hq
    have hmax (a b c : ℝ) (hb' : 0 ≤ b) (hc : 0 ≤ c) :
        max (a*b*c) 0 ≤ max a 0*b*c :=
      max_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb') hc)
        (mul_nonneg (mul_nonneg (le_max_right _ _) hb') hc)
    refine (add_le_add (hmax (A p q) _ _ (hw p hp) (hw q hq))
      (hmax (A q p) _ _ (hw q hq) (hw p hp))).trans ?_
    change _ ≤ (max (A p q) 0 + max (A q p) 0) * w q * w p
    exact le_of_eq (by ring)

/-- A positive signed test on actual clipped tower readings forces strict
surplus on this very window. The positivity premise is open. -/
theorem screened_local_strict (hm : 13 ≤ m) (r : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (t : ℝ) (A : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ primeRows (cubeWindow m), ∀ q ∈ primeRows (cubeWindow m),
      0 < A p q → allowedEdge m p q)
    (hb : ∀ p ∈ primeRows (cubeWindow m),
      ∑ q ∈ primeRows (cubeWindow m),
        (max (A p q) 0 + max (A q p) 0) * moving m 3 (screened r f t) q ≤ 2)
    (hpos : 0 < ∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m),
      A p q * moving m 3 (screened r f t) p * moving m 3 (screened r f t) q) :
    cost (cubeWindow m) (screened r f t) < credit (cubeWindow m) (screened r f t) := by
  have hy : ∀ p ∈ primeRows (cubeWindow m),
      0 ≤ screened r f t p ∧ screened r f t p ≤ 1 := by
    intro p _
    unfold screened capRow
    split
    · exact ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩
    · exact ⟨le_rfl,zero_le_one⟩
  linarith only [hpos, local_quadratic_surplus hm hy A hs hb]

/-! ## Signed cancellation before estimating the approximation error -/

/-- Prime rows outside the cubic image. -/
def outsideCubic (m : ℕ) : Finset ℕ :=
  primeRows (cubeWindow m) \ singleRows m

/-- Keep the full outgoing row, plus incoming entries from cubic candidates.
Every term outside the candidate square is then counted exactly once. -/
def signedLoad (m : ℕ) (F : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ q ∈ primeRows (cubeWindow m), F p q) + ∑ q ∈ singleRows m, F q p

theorem signed_load_split (m : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m), F p q) =
      (∑ p ∈ outsideCubic m, signedLoad m F p) +
        ∑ p ∈ singleRows m, ∑ q ∈ singleRows m, F p q := by
  let P := primeRows (cubeWindow m)
  let S := singleRows m
  let U := outsideCubic m
  have hs : S ⊆ P := filter_subset _ _
  have splitSum (g : ℕ → ℝ) : (∑ i ∈ U, g i) + ∑ i ∈ S, g i = ∑ i ∈ P, g i :=
    sum_sdiff hs
  have hc : (∑ i ∈ U, ∑ j ∈ S, F j i) = ∑ j ∈ S, ∑ i ∈ U, F j i := sum_comm
  unfold signedLoad
  rw [sum_add_distrib, hc, add_assoc, ← sum_add_distrib]
  exact (splitSum (fun p => ∑ q ∈ P, F p q)).symm.trans
    (congrArg ((∑ p ∈ U, ∑ q ∈ P, F p q) + ·)
      (sum_congr rfl (fun p _ => (splitSum (F p)).symm)))

theorem outsideCubic_credit (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1) :
    ∑ p ∈ outsideCubic m, moving m 3 y p = credit (cubeWindow m) y - cost (cubeWindow m) y := by
  have hs : singleRows m ⊆ primeRows (cubeWindow m) := filter_subset _ _
  have hsplit : (∑ p ∈ outsideCubic m, moving m 3 y p) +
      ∑ p ∈ singleRows m, moving m 3 y p = credit (cubeWindow m) (moving m 3 y) :=
    sum_sdiff hs
  have hcost : cost (cubeWindow m) (moving m 3 y) =
      ∑ p ∈ singleRows m, moving m 3 y p := by
    rw [three_single_cost hm (fun p hp => (hy p hp).2)]
    exact sum_congr rfl fun p hp => max_eq_left (moving_unit m (hy p (hs hp))).1
  linarith only [hsplit, hcost, moving_gap (by omega : 2 ≤ m) 3 hy]

/-- Use the net signed load before taking a positive part. The signed
candidate square is retained, including any cancellation within it. -/
theorem signed_load_surplus (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1)
    (F : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (hv : ∀ p ∈ outsideCubic m, signedLoad m F p ≤ v p) :
    (∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m), F p q) ≤
      credit (cubeWindow m) y - cost (cubeWindow m) y +
      (∑ p ∈ outsideCubic m, max (v p - moving m 3 y p) 0) +
      ∑ p ∈ singleRows m, ∑ q ∈ singleRows m, F p q := by
  rw [signed_load_split, ← outsideCubic_credit hm hy, ← sum_add_distrib]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro p hp
  linarith only [hv p hp, le_max_left (v p - moving m 3 y p) (0 : ℝ)]

/-- Distinct cubic candidates are separated even when both readings vanish. -/
theorem singleRows_gap (hp : p ∈ singleRows m) (hq : q ∈ singleRows m)
    (hpq : p < q) : p + 3*m^2 < q := by
  obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_filter.mp hp).2
  obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_filter.mp hq).2
  have hma := (mem_Ioc.mp (mem_filter.mp ha).1).1
  have hmb := (mem_Ioc.mp (mem_filter.mp hb).1).1
  rcases lt_trichotomy a b with h | h | h
  · rw [← ea, ← eb]
    exact cubicSix_gap hma h
  · subst b
    omega
  · have := cubicSix_gap hmb h
    omega

/-- A local positive part costs at most the signed diagonal on the cubic set. -/
theorem cubic_square_le_diagonal (F : ℕ → ℕ → ℝ)
    (hloc : ∀ p ∈ singleRows m, ∀ q ∈ singleRows m,
      0 < F p q → p ≤ q + 3*m^2 ∧ q ≤ p + 3*m^2) :
    (∑ p ∈ singleRows m, ∑ q ∈ singleRows m, F p q) ≤
      ∑ p ∈ singleRows m, F p p := by
  apply sum_le_sum
  intro p hp
  calc
    _ ≤ ∑ q ∈ singleRows m, if q = p then F p p else 0 := by
      apply sum_le_sum
      intro q hq
      by_cases he : q = p
      · subst q
        rw [if_pos rfl]
      rw [if_neg he]
      apply le_of_not_gt
      intro h
      obtain ⟨h₁,h₂⟩ := hloc p hp q hq h
      rcases lt_or_gt_of_ne he with hq' | hq'
      · exact (not_lt_of_ge h₁) (singleRows_gap hq hp hq')
      · exact (not_lt_of_ge h₂) (singleRows_gap hp hq hq')
    _ = F p p := by simp [hp]

/-- Keep the full negative part when transferring to an uncapped input. -/
theorem screen_negative_loss (x : ℝ) (r : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    credit x (screened r f t) - cost x (screened r f t) ≤
      credit x r - cost x r + ∑ p ∈ primeRows x, max (-r p) 0 := by
  rw [surplus_exact, surplus_exact, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hr : screened r f t p ≤ r p + max (-r p) 0 := by
    have h₀ : 0 ≤ r p + max (-r p) 0 := by linarith only [le_max_left (-r p) (0 : ℝ)]
    unfold screened capRow
    split
    · exact max_le ((min_le_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))) h₀
    · exact h₀
  rcases le_total (r p) (primeBit (p+2)) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hr
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_max_right _ _))

/-- Conditional reduction for signed prime-word inputs, permitting both
overestimates of the moving reading and a nonzero diagonal. -/
theorem signed_local_strict (hm : 13 ≤ m) (r : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ)
    (F : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (hv : ∀ p ∈ outsideCubic m, signedLoad m F p ≤ v p)
    (hloc : ∀ p ∈ singleRows m, ∀ q ∈ singleRows m,
      0 < F p q → p ≤ q + 3*m^2 ∧ q ≤ p + 3*m^2)
    (hmargin : (∑ p ∈ singleRows m, F p p) +
        (∑ p ∈ outsideCubic m, max (v p - moving m 3 (screened r f t) p) 0) +
        (∑ p ∈ primeRows (cubeWindow m), max (-r p) 0) <
        ∑ p ∈ primeRows (cubeWindow m), ∑ q ∈ primeRows (cubeWindow m), F p q) :
    cost (cubeWindow m) r < credit (cubeWindow m) r := by
  have hy : ∀ p ∈ primeRows (cubeWindow m),
      0 ≤ screened r f t p ∧ screened r f t p ≤ 1 := by
    intro p _
    unfold screened capRow
    split
    · exact ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩
    · exact ⟨le_rfl,zero_le_one⟩
  linarith only [hmargin, signed_load_surplus hm hy F v hv,
    cubic_square_le_diagonal F hloc, screen_negative_loss (cubeWindow m) r f t]

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
