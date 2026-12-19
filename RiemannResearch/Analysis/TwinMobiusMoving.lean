/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinWeightedLeakage
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# A moving cutoff below the cube root for the negative Möbius screen

Any remaining leak is encoded by its least prime factor and two short
offsets. No separation of the signed credit from zero is assumed here.
-/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

def moving (m h : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if (∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+h)^3) then rough m y p else 0

variable {m h p : ℕ} {y : ℕ → ℝ}

theorem moving_gap (hm : 2 ≤ m) (h : ℕ)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1) :
    credit (cubeWindow m) (moving m h y) -
      (credit (cubeWindow m) y - cost (cubeWindow m) y) =
      cost (cubeWindow m) (moving m h y) := by
  let x := cubeWindow m
  have hw : ∀ p ∈ primeRows x, 0 ≤ moving m h y p ∧ moving m h y p ≤ 1 := by
    intro p hp
    unfold moving rough negWeight
    split_ifs <;> first | exact hy p hp | exact ⟨le_rfl, zero_le_one⟩
  have he : credit x (moving m h y) - cost x (moving m h y) = credit x y - cost x y := by
    rw [screen_bit_sum x _ hw, screen_bit_sum x y hy]
    apply sum_congr rfl
    intro p hp
    by_cases hn : (p+2).Prime
    · have hs : ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+h)^3 := by
        intro q hq hd
        have hq2 := (mem_filter.mp hq).2.two_le
        rcases hn.eq_one_or_self_of_dvd q hd with heq | heq
        · omega
        · rw [← heq]
          have hu : 2 ≤ q+h := by omega
          have hv : 4 ≤ (q+h)^2 := by nlinarith
          nlinarith [Nat.mul_le_mul_left (q+h) hv]
      rw [moving, if_pos hs, rough, if_pos (hits_zero (cubeWindow_rows hm hp).1 hn),
        negWeight, if_pos (moebius_apply_prime hn)]
    · simp [primeBit, hn]
  change credit x (moving m h y) - (credit x y - cost x y) = cost x (moving m h y)
  rw [← he]
  ring

/-- Fold the strictly ordered positive half-offsets into a square. -/
def offsetPair (h i j : ℕ) : ℕ × ℕ :=
  if i ≤ j then (i+1, j+2) else (j+1, 2*h-(i+1))

theorem offsetPair_cover {u v : ℕ} (hu : 0 < u) (hv : u < v) (hs : u+v < 2*h) :
    ∃ i < h-1, ∃ j < h-1, offsetPair h i j = (u,v) := by
  by_cases he : v ≤ h
  · refine ⟨u-1, by omega, v-2, by omega, ?_⟩
    rw [offsetPair, if_pos (by omega)]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · refine ⟨2*h-v-1, by omega, u-1, by omega, ?_⟩
    rw [offsetPair, if_neg (by omega)]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem moving_offsets (hm : 2 ≤ m) (hh : 4*h ≤ m)
    (hp : p ∈ primeRows (cubeWindow m)) (hn : ¬ (p+2).Prime)
    (hw : moving m h y p ≠ 0) :
    ∃ a ∈ band m (2*m), ∃ u v : ℕ, 0 < u ∧ u < v ∧ u+v < 2*h ∧
      p+2 = a * ((a+2*u) * (a+2*v)) := by
  have hs : ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+h)^3 := by
    by_contra hbad
    exact hw (by rw [moving, if_neg hbad])
  have hk : hits m p = 0 := by
    by_contra hk
    exact hw (by rw [moving, if_pos hs, rough, if_neg hk])
  have hmu : μ (p+2) = -1 := by
    by_contra hmu
    exact hw (by rw [moving, if_pos hs, rough, if_pos hk, negWeight, if_neg hmu])
  let a := (p+2).minFac
  have ha : a.Prime := Nat.minFac_prime (show p+2 ≠ 1 by omega)
  have hma : m < a := by
    by_contra! hle
    have hpos : 0 < hits m p := card_pos.mpr ⟨a, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨ha.two_le, hle⟩, ha, Nat.minFac_dvd _⟩⟩
    omega
  have hau : a ≤ 2*m := by
    have hc : a^3 ≤ m^2 * (2*m) :=
      (Nat.minFac_cube_le_of_moebius_neg (by omega) hn hmu).trans (cubeWindow_rows hm hp).2
    by_contra! hu
    have hlt := Nat.pow_lt_pow_left hu (by decide : (3 : ℕ) ≠ 0)
    nlinarith [Nat.zero_le (m^3)]
  have hbnd : a ∈ band m (2*m) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hma,hau⟩, ha⟩
  obtain ⟨b,c,hb,_,hab,hbc,he⟩ := Nat.factors_of_moebius_neg_composite (by omega) hn hmu
  change a ≤ b at hab
  change p+2 = a * (b*c) at he
  have h4 : 4*h ≤ a := by omega
  have hquad : 3*a*h + h^2 ≤ a^2 := by
    nlinarith [Nat.mul_le_mul_left a h4, Nat.mul_le_mul_left h h4]
  have hcube : a*(b*c) < a^2*(a+4*h) := by
    calc
      a*(b*c) = p+2 := he.symm
      _ < (a+h)^3 := hs a hbnd (Nat.minFac_dvd _)
      _ ≤ a^2*(a+4*h) := by nlinarith only [Nat.mul_le_mul_right h hquad]
  have hadd : b+c < a+a+4*h := by
    have hprod : a*b + a*c ≤ b*c + a*a := by
      have ht := Nat.mul_le_mul_left (b-a) (hab.trans hbc)
      have hid : a+(b-a) = b := Nat.add_sub_of_le hab
      nlinarith only [ht, congrArg (fun k => k*c) hid, congrArg (fun k => a*k) hid]
    by_contra! hge
    nlinarith only [hcube, Nat.mul_le_mul_left a hprod, Nat.mul_le_mul_left (a^2) hge]
  have hsf := Nat.squarefree_iff_prime_squarefree.mp
    (moebius_ne_zero_iff_squarefree.mp (show μ (p+2) ≠ 0 by rw [hmu]; norm_num))
  have hne : a ≠ b := by
    intro e
    apply hsf a ha
    rw [he, ← e, ← mul_assoc]
    exact dvd_mul_right _ _
  have hne' : b ≠ c := by
    intro e
    apply hsf b hb
    rw [he, ← e]
    exact dvd_mul_left _ _
  have ha2 := ha.eq_two_or_odd.resolve_left (by omega)
  have hb2 := hb.eq_two_or_odd.resolve_left (by omega)
  have hc2 : c % 2 = 1 := by
    by_contra hbad
    have hd : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
    have hd' : 2 ∣ p+2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd b) a
    have hle : a ≤ 2 := Nat.minFac_le_of_dvd (by decide) hd'
    omega
  refine ⟨a,hbnd,(b-a)/2,(c-a)/2,by omega,by omega,by omega,?_⟩
  rw [show a+2*((b-a)/2) = b by omega, show a+2*((c-a)/2) = c by omega]
  exact he

theorem moving_cost (hm : 2 ≤ m) (hh : 4*h ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m h y) ≤
      ((band m (2*m)).card : ℝ) * ((h-1 : ℕ) : ℝ)^2 := by
  let S := band m (2*m)
  let R := range (h-1)
  let T := (S ×ˢ (R ×ˢ R)).image
    (fun t => t.1 * ((t.1 + 2*(offsetPair h t.2.1 t.2.2).1) *
      (t.1 + 2*(offsetPair h t.2.1 t.2.2).2)) - 2)
  have ht : T.card ≤ S.card * (h-1)^2 := by
    apply card_image_le.trans
    rw [card_product, card_product]
    simp [R, pow_two]
  have hc : ((primeRows (cubeWindow m)).filter fun p => p ∈ T).card ≤ S.card * (h-1)^2 :=
    (card_le_card (fun _ hp => (mem_filter.mp hp).2)).trans ht
  have hc' : (((primeRows (cubeWindow m)).filter fun p => p ∈ T).card : ℝ) ≤
      (S.card : ℝ) * ((h-1 : ℕ) : ℝ)^2 := by exact_mod_cast hc
  refine le_trans ?_ hc'
  rw [cost, ← sum_boole]
  apply sum_le_sum
  intro p hp
  have hw : moving m h y p ≤ 1 := by
    unfold moving rough negWeight
    split_ifs <;> first | exact hy p hp | exact zero_le_one
  by_cases hn : (p+2).Prime
  · rw [excess, primeBit, if_pos hn, max_eq_right (sub_nonpos.mpr hw)]
    split <;> norm_num
  rw [excess, primeBit, if_neg hn, sub_zero]
  by_cases he : moving m h y p = 0
  · rw [he, max_self]
    split <;> norm_num
  obtain ⟨a,ha,u,v,hu,hv,hs,hp'⟩ := moving_offsets hm hh hp hn he
  obtain ⟨i,hi,j,hj,hij⟩ := offsetPair_cover hu hv hs
  have ht' : p ∈ T := by
    refine mem_image.mpr ⟨(a,i,j), mem_product.mpr
      ⟨ha, mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩⟩, ?_⟩
    change a * ((a+2*(offsetPair h i j).1) * (a+2*(offsetPair h i j).2)) - 2 = p
    rw [hij]
    change a * ((a+2*u) * (a+2*v)) - 2 = p
    omega
  rw [if_pos ht']
  exact max_le hw zero_le_one

theorem moving_cost_log (hm : 2 ≤ m) (hh : 4*h ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m h y) * Real.log m ≤
      (m:ℝ) * Real.log 4 * ((h-1 : ℕ) : ℝ)^2 := by
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  refine (mul_le_mul_of_nonneg_right (moving_cost hm hh hy) hl).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (band_log_le hm) (sq_nonneg _)

theorem moving_sqrt_log (hm : 16 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m m.sqrt y) * Real.log m ≤
      Real.log 4 * (m:ℝ)^2 := by
  have hh : 4*m.sqrt ≤ m := by
    by_cases hu : m.sqrt ≤ 4
    · omega
    · exact (Nat.mul_le_mul_right m.sqrt (show 4 ≤ m.sqrt by omega)).trans (Nat.sqrt_le m)
  have hs : (m.sqrt-1)^2 ≤ m := by
    rw [pow_two]
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (Nat.sqrt_le m)
  have hr : ((m.sqrt-1 : ℕ) : ℝ)^2 ≤ (m:ℝ) := by exact_mod_cast hs
  have hpos : 0 ≤ (m:ℝ) * Real.log 4 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  refine (moving_cost_log (by omega : 2 ≤ m) hh hy).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hr hpos]

theorem moving_cost_limit (y : ℕ → ℕ → ℝ)
    (hy : ∀ m ≥ 16, ∀ p ∈ primeRows (cubeWindow m), y m p ≤ 1) :
    Tendsto (fun m : ℕ => cost (cubeWindow m) (moving m m.sqrt (y m)) /
      (m : ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => Real.log 4 / Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with m
    exact div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with m hm
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hl := Real.log_pos hm'
    rw [div_le_div_iff₀ (by positivity) hl]
    exact moving_sqrt_log hm (hy m hm)

/-- The tower, threshold and original signed readings may all vary with m. -/
theorem moving_screened_limit (y : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    let w := fun m => screened (y m) (f m) (t m)
    Tendsto (fun m : ℕ => (credit (cubeWindow m) (moving m m.sqrt (w m)) -
      (credit (cubeWindow m) (w m) - cost (cubeWindow m) (w m))) /
        (m : ℝ) ^ 2) atTop (𝓝 0) := by
  let w := fun m => screened (y m) (f m) (t m)
  have hw (m p : ℕ) : 0 ≤ w m p ∧ w m p ≤ 1 := by
    unfold w screened
    split
    · exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  change Tendsto (fun m : ℕ => (credit (cubeWindow m) (moving m m.sqrt (w m)) -
    (credit (cubeWindow m) (w m) - cost (cubeWindow m) (w m))) /
      (m : ℝ) ^ 2) atTop (𝓝 0)
  apply (moving_cost_limit w (fun m _ p _ => (hw m p).2)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  rw [moving_gap hm m.sqrt (y := w m) (fun p _ => hw m p)]

/-- At width two the only possible triple contains a multiple of three.
The roughness condition already rules it out, independently of the reading. -/
theorem moving_two_zero (hm : 8 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hn : ¬ (p+2).Prime) : moving m 2 y p = 0 := by
  by_contra hw
  obtain ⟨a,_,u,v,hu,hv,hs,he⟩ :=
    moving_offsets (by omega : 2 ≤ m) (by omega : 4*2 ≤ m) hp hn hw
  have hd : 3 ∣ p+2 := by
    rw [he]
    have hu1 : u = 1 := by omega
    have hv2 : v = 2 := by omega
    have cover : 3 ∣ a ∨ 3 ∣ a + 2 * u ∨ 3 ∣ a + 2 * v := by
      rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h
      · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
      · exact Or.inr (Or.inl ⟨a / 3 + 1, by omega⟩)
      · exact Or.inr (Or.inr ⟨a / 3 + 2, by omega⟩)
    rcases cover with h | h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have hk : 0 < hits m p := card_pos.mpr ⟨3, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by decide, hd⟩⟩
  apply hw
  unfold moving rough
  simp [hk.ne']

theorem moving_two_exact (hm : 8 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1) :
    credit (cubeWindow m) (moving m 2 y) = credit (cubeWindow m) y - cost (cubeWindow m) y := by
  apply sub_eq_zero.mp
  rw [moving_gap (by omega) 2 hy, cost]
  apply sum_eq_zero
  intro p hp
  by_cases hn : (p+2).Prime
  · have hw : moving m 2 y p ≤ 1 := by
      unfold moving rough negWeight
      split_ifs <;> first | exact (hy p hp).2 | exact zero_le_one
    rw [excess, primeBit, if_pos hn, max_eq_right (sub_nonpos.mpr hw)]
  · rw [excess, primeBit, if_neg hn, moving_two_zero hm hp hn, sub_zero, max_self]

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
