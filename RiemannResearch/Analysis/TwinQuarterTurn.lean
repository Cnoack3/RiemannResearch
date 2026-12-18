/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A fixed frequency for the clipped shift-two screen

The same positive frequency, anchor and weight work on every pair in a
window. Quarter rotation leaves an antisymmetric matrix. The raw moment
vanishes, but clipping discards the reverse term. This is a free choice
of masks and reuses a frequency across labels. No distribution of zeros
or positivity of the resulting credit is asserted.
-/

noncomputable section
open Finset Real
namespace RiemannResearch.Analysis.OneOrdinate.QuarterTurn
open PrimeWordSampling

def probe (g w : ℝ) (hw : 0 ≤ w) (p : ℕ) : Reading where
  sites := {p, p + 2}
  gamma := g
  anchor := 4 * g / π
  weight := w
  row := 1
  other := 0
  before := primeBit
  after := fun _ => 0
  nonneg := hw
  win := fun _ => zero_lt_one
  cut := by
    intro s _
    by_cases h : s.Prime <;> simp [primeBit,h]

def gain (g w : ℝ) (p : ℕ) : ℝ :=
  w * sin (g * (log ((p + 2 : ℕ) : ℝ) - log p))

variable {g w x : ℝ} {p r : ℕ}

theorem angle_eq (hg : 0 < g) (hw : 0 ≤ w) (p : ℕ) :
    (probe g w hw p).angle = π / 2 := by
  change 2 * g / (4 * g / π) = π / 2
  have hp := Real.pi_pos
  field_simp
  ring

theorem row_eq (hg : 0 < g) (hw : 0 ≤ w) (p r : ℕ) :
    (probe g w hw p).rowValue r =
      if r = p then gain g w p * primeBit (p + 2)
      else if r = p + 2 then -(gain g w p * primeBit p) else 0 := by
  have hn : p ≠ p + 2 := by omega
  have he : (probe g w hw p).sites = {p, p + 2} := rfl
  rw [Reading.rowValue, angle_eq hg hw, he]
  simp only [mem_insert, mem_singleton, sum_insert (mt mem_singleton.mp hn), sum_singleton,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub]
  change (if r = p ∨ r = p + 2 then
    w * primeBit p * -sin (g * log r - g * log p) +
      w * primeBit (p + 2) * -sin (g * log r - g * log ((p + 2 : ℕ) : ℝ)) else 0) = _
  by_cases h : r = p
  · subst r
    simp only [true_or, if_true, sub_self, Real.sin_zero, gain, mul_sub]
    rw [← neg_sub (g * log ((p + 2 : ℕ) : ℝ)) (g * log p), Real.sin_neg]
    ring
  · by_cases k : r = p + 2
    · subst r
      simp only [or_true, if_true, if_neg h, sub_self, Real.sin_zero, gain, mul_sub]
      ring
    · simp [h,k]

/-- A common weight for all pairs, independent of the prime bits. -/
theorem gain_one (hg : 0 < g) (hx : 2 * g ≤ x)
    (hw : π * x / (2 * g) ≤ w) (hp : p ∈ window x) (hq : p + 2 ∈ window x) :
    1 ≤ gain g w p := by
  have xp : x < (p : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hp).1
  have xx : 0 < x := by linarith
  have pp := xx.trans xp
  let q : ℝ := (p + 2 : ℕ)
  have eq : q = (p : ℝ) + 2 := by simp [q]
  have qp : 0 < q := by linarith
  have qu : q ≤ 2 * x := (Nat.le_floor_iff (by linarith : 0 ≤ 2 * x)).mp (mem_Ioc.mp hq).2
  have lo := Real.log_le_sub_one_of_pos (div_pos pp qp)
  have up := Real.log_le_sub_one_of_pos (div_pos qp pp)
  rw [Real.log_div pp.ne' qp.ne'] at lo
  rw [Real.log_div qp.ne' pp.ne'] at up
  have hl : 1 / x ≤ log q - log p := by
    have h : (p : ℝ) / q ≤ 1 - 1 / x := by
      field_simp
      nlinarith [congrArg (fun t : ℝ => t * x) eq]
    linarith
  have hu : log q - log p ≤ 2 / (p : ℝ) := by
    have h : q / (p : ℝ) ≤ 1 + 2 / (p : ℝ) := by
      field_simp
      linarith
    linarith
  have low : g / x ≤ g * (log q - log p) := by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hl hg.le
  have high : g * (log q - log p) ≤ π / 2 := by
    refine (mul_le_mul_of_nonneg_left hu hg.le).trans ?_
    rw [← mul_div_assoc]
    exact le_trans ((div_le_one pp).mpr (by linarith)) (by linarith [Real.pi_gt_three])
  have hπ := Real.pi_pos
  have lin := (mul_le_mul_of_nonneg_left low (div_pos zero_lt_two hπ).le).trans
    (Real.mul_le_sin ((div_pos hg xx).le.trans low) high)
  calc
    1 = π * x / (2 * g) * (2 / π * (g / x)) := by field_simp
    _ ≤ gain g w p := mul_le_mul hw lin
      (mul_pos (div_pos zero_lt_two hπ) (div_pos hg xx)).le
      ((div_pos (mul_pos hπ xx) (mul_pos zero_lt_two hg)).le.trans hw)

def design (g w : ℝ) (hw : 0 ≤ w) : Experiment := fun _ p => probe g w hw p

def rows (g w : ℝ) (hw : 0 ≤ w) (x : ℝ) (E : Finset ℕ) :=
  readRow (design g w hw) (fun _ => E) x

theorem moment_zero (hg : 0 < g) (hw : 0 ≤ w) (x : ℝ) (E : Finset ℕ) :
    moment (design g w hw) (fun _ => E) x = 0 := by
  apply sum_eq_zero
  intro p _
  rw [design, angle_eq hg hw, Real.cos_pi_div_two, mul_zero]

variable {E : Finset ℕ}

theorem rows_off (hg : 0 < g) (hw : 0 ≤ w)
    (hn : ∀ p ∈ E, 0 ≤ gain g w p) (x : ℝ) (hr : ¬ (r ∈ E ∧ (r + 2).Prime)) :
    rows g w hw x E r ≤ 0 := by
  apply sum_nonpos
  intro p hp
  change (probe g w hw p).rowValue r ≤ 0
  rw [row_eq hg hw]
  split
  · rename_i he
    subst r
    have ha : ¬ (p + 2).Prime := fun h => hr ⟨hp,h⟩
    simp [primeBit,ha]
  · split
    · exact neg_nonpos.mpr (mul_nonneg (hn p hp) (by
        unfold primeBit
        split <;> norm_num))
    · exact le_rfl

/-- Even overlapping pairs cannot create a positive false reading. -/
theorem cost_zero (hg : 0 < g) (hw : 0 ≤ w)
    (hn : ∀ p ∈ E, 0 ≤ gain g w p) (x : ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    cost x (screened (rows g w hw x E) f t) = 0 := by
  apply sum_eq_zero
  intro r _
  apply max_eq_right
  apply sub_nonpos.mpr
  by_cases h : (r + 2).Prime
  · rw [show primeBit (r + 2) = 1 by simp [primeBit,h]]
    unfold screened capRow
    split
    · exact max_le (min_le_right _ _) zero_le_one
    · exact zero_le_one
  · rw [show primeBit (r + 2) = 0 by simp [primeBit,h]]
    unfold screened capRow
    split
    · exact max_le ((min_le_left _ _).trans (rows_off hg hw hn x (fun k => h k.2))) le_rfl
    · exact le_rfl

theorem rows_start (hg : 0 < g) (hw : 0 ≤ w) (x : ℝ)
    (hi : ∀ p ∈ E, r = p + 2 → ¬ p.Prime) (hr : r ∈ E) :
    rows g w hw x E r = gain g w r * primeBit (r + 2) := by
  unfold rows readRow design
  rw [sum_eq_single_of_mem r hr]
  · rw [row_eq hg hw, if_pos rfl]
  · intro p hp h
    rw [row_eq hg hw, if_neg (Ne.symm h)]
    by_cases he : r = p + 2
    · simp [he,primeBit,hi p hp he]
    · exact if_neg he

private theorem no_predecessor (hp : 3 < p) (hr : (p + 2).Prime)
    (hs : (p + 2 + 2).Prime) : ¬ p.Prime := by
  intro h
  have ht (n : ℕ) (ha : 3 < n) (hb : n.Prime) : ¬ 3 ∣ n := by
    intro hd
    rcases hb.eq_one_or_self_of_dvd 3 hd with h'|h' <;> omega
  have a := ht p hp h
  have b := ht (p + 2) (by omega) hr
  have c := ht (p + 2 + 2) (by omega) hs
  omega

/-- Every retained pair contributes one after clipping. Above three, overlapping
pairs are allowed. The screen itself may discard genuine pairs. No lower bound on their number is assumed. -/
theorem fixed_screen (hg : 0 < g) (hx : 2 * g ≤ x)
    (hw : 0 ≤ w) (hb : π * x / (2 * g) ≤ w)
    (he : ∀ p ∈ E, p ∈ window x ∧ p + 2 ∈ window x)
    (hi : 3 ≤ x ∨ ∀ p ∈ E, p + 2 ∉ E) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    cost x (screened (rows g w hw x E) f t) = 0 ∧
    credit x (screened (rows g w hw x E) f t) =
      (((primeRows x).filter fun r => (r ∈ E ∧ (r + 2).Prime) ∧
        t < towerReading f (r + 2)).card : ℝ) := by
  have h1 (p : ℕ) (hp : p ∈ E) := gain_one hg hx hb (he p hp).1 (he p hp).2
  have hn (p : ℕ) (hp : p ∈ E) := zero_le_one.trans (h1 p hp)
  refine ⟨cost_zero hg hw hn x f t, ?_⟩
  rw [credit, ← sum_boole]
  apply sum_congr rfl
  intro r hr
  by_cases h : r ∈ E ∧ (r + 2).Prime
  · have hn' : ∀ p ∈ E, r = p + 2 → ¬ p.Prime := by
      intro p hp heq
      rcases hi with hx'|hd
      · have hp' : x < (p : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (he p hp).1).1
        have h3 : (3 : ℝ) < p := hx'.trans_lt hp'
        subst r
        exact no_predecessor (by exact_mod_cast h3) (mem_filter.mp hr).2 h.2
      · exact False.elim (hd p hp (heq ▸ h.1))
    have hu : 1 ≤ rows g w hw x E r := by
      rw [rows_start hg hw x hn' h.1, show primeBit (r + 2) = 1 by simp [primeBit,h.2], mul_one]
      exact h1 r h.1
    simp [screened,capRow,min_eq_right hu,h]
  · have hu := rows_off hg hw hn x h
    simp [screened,capRow,max_eq_right ((min_le_left _ 1).trans hu),h]

#print axioms gain_one
#print axioms cost_zero
#print axioms fixed_screen
#print axioms moment_zero

end RiemannResearch.Analysis.OneOrdinate.QuarterTurn
