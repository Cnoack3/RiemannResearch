import RiemannResearch.Analysis.MellinWheel
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Tilted smooth mass in the rough Möbius expansion

Source: Note 487 of the private research notebook for the choice of
smooth numbers. We only need a shift of reciprocal log z. A finite
geometric recursion avoids any summability requirement on all integers.
-/
noncomputable section
open Filter Finset

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def smooth (P : Finset ℕ) (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P

def smoothWeight (Z : ℝ) (a : ℕ) : ℝ :=
  Real.exp (Real.log a / Z) / a

theorem smoothWeight_nonneg (Z : ℝ) (a : ℕ) : 0 ≤ smoothWeight Z a := by
  unfold smoothWeight
  positivity

theorem smoothWeight_mul (Z : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    smoothWeight Z (a * b) = smoothWeight Z a * smoothWeight Z b := by
  unfold smoothWeight
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div,
    Real.exp_add, div_mul_div_comm]

private theorem smooth_local {p : ℕ} {Z : ℝ}
    (hp : p.Prime) (hZ : 12 ≤ Z) (hz : Real.log p ≤ Z) :
    smoothWeight Z p < 1 ∧
    (1 - smoothWeight Z p)⁻¹ ≤ Real.exp (12 * (Real.log p / p) / Z) *
      (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hZ0 : 0 < Z := by linarith
  let u := Real.log p / Z
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg (by linarith)) hZ0.le
  have hu1 : u ≤ 1 := (div_le_one hZ0).mpr hz
  have he : Real.exp u ≤ 1 + 3 * u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have h3 : Real.exp u ≤ 3 :=
      (Real.exp_le_exp.mpr hu1).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith [mul_le_mul_of_nonneg_right h3 hu]
  have h4 : 12 * u ≤ p - 1 := by
    have hh := mul_le_mul_of_nonneg_right hZ hu
    have heq : Z * u = Real.log p := mul_div_cancel₀ _ hZ0.ne'
    linarith [Real.log_le_sub_one_of_pos hp0]
  have h5 : smoothWeight Z p ≤ 3 / 4 := by
    unfold smoothWeight
    rw [div_le_iff₀ hp0]
    change Real.exp u ≤ _
    linarith
  have hb : 0 < 1 - smoothWeight Z p := by linarith
  have hi : 0 < 1 - (p : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  refine ⟨by linarith, ?_⟩
  have hd : smoothWeight Z p - (p : ℝ)⁻¹ ≤ 3 * u / p := by
    rw [smoothWeight, ← one_div, ← sub_div]
    exact div_le_div_of_nonneg_right (show Real.exp u - 1 ≤ 3 * u by linarith) hp0.le
  rw [← div_eq_mul_inv, le_div_iff₀ hi, inv_mul_le_iff₀ hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hb.le)
  rw [show 12 * (Real.log p / p) / Z = 4 * (3 * u / p) by unfold u; ring]
  nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ 3 * u / p by positivity)]

theorem smooth_product (P : Finset ℕ) {Z : ℝ} (hZ : 12 ≤ Z)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Z) :
    ∏ p ∈ P, (1 - smoothWeight Z p)⁻¹ ≤ Real.exp 96 *
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := fun p h => smooth_local (hp p h) hZ (hz p h)
  have hw := log_weight P (by linarith) hp hz
  refine le_trans (prod_le_prod (fun p h' => inv_nonneg.mpr
    (sub_nonneg.mpr (h p h').1.le)) (fun p h' => (h p h').2)) ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((div_le_iff₀ (by linarith)).mpr (by linarith)))
  exact prod_nonneg fun p h' => inv_nonneg.mpr (sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h').one_le)))

open Classical in
theorem smooth_sum_le_product (N : ℕ) (P : Finset ℕ) {Z : ℝ} (hZ : 12 ≤ Z)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, Real.log p ≤ Z) :
    ∑ a ∈ (Icc 1 N).filter (smooth P), smoothWeight Z a ≤
      ∏ p ∈ P, (1 - smoothWeight Z p)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    have h : (Icc 1 N).filter (smooth ∅) ⊆ ({1} : Finset ℕ) := by
      intro n hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hn
      rw [mem_singleton]
      by_contra he
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd he
      exact notMem_empty _ (h2 p hp' hd)
    refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => smoothWeight_nonneg _ _)).trans ?_
    simp [smoothWeight]
  | @insert p P hnot ih =>
    have pp := hp p (mem_insert_self _ _)
    have hlt := (smooth_local pp hZ (hz p (mem_insert_self _ _))).1
    have hprev := ih (fun q h => hp q (mem_insert_of_mem h))
      (fun q h => hz q (mem_insert_of_mem h))
    let S := (Icc 1 N).filter (smooth (insert p P))
    let T := (Icc 1 N).filter (smooth P)
    have sub : S ⊆ T ∪ S.image (fun n => p*n) := by
      intro n hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hn
      obtain ⟨h3,h4⟩ := mem_Icc.mp h1
      by_cases h : p ∣ n
      · apply mem_union.mpr
        right
        refine mem_image.mpr ⟨n/p, mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd h3 h) pp.pos, (Nat.div_le_self n p).trans h4⟩, ?_⟩,
          Nat.mul_div_cancel' h⟩
        exact fun q hq hd => h2 q hq (dvd_trans hd (Nat.div_dvd_of_dvd h))
      · refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨h1, ?_⟩))
        intro q hq hd
        exact (mem_insert.mp (h2 q hq hd)).resolve_left (by rintro rfl; contradiction)
    have hmul : ∑ n ∈ S.image (fun n => p*n), smoothWeight Z n =
        smoothWeight Z p * ∑ n ∈ S, smoothWeight Z n := by
      rw [sum_image (show Set.InjOn (fun n => p*n) ↑S from fun _ _ _ _ h =>
        Nat.eq_of_mul_eq_mul_left pp.pos h), mul_sum]
      exact sum_congr rfl fun _ hn =>
        smoothWeight_mul _ pp.pos (mem_Icc.mp (mem_filter.mp hn).1).1
    have hsum := sum_le_sum_of_subset_of_nonneg (f := smoothWeight Z) sub
      (fun n _ _ => smoothWeight_nonneg Z n)
    have hU :
        (∑ n ∈ T ∪ S.image (fun n => p*n), smoothWeight Z n) +
          (∑ n ∈ T ∩ S.image (fun n => p*n), smoothWeight Z n) =
        (∑ n ∈ T, smoothWeight Z n) +
          (∑ n ∈ S.image (fun n => p*n), smoothWeight Z n) := sum_union_inter
    have hn : 0 ≤ ∑ n ∈ T ∩ S.image (fun n => p*n), smoothWeight Z n :=
      sum_nonneg fun _ _ => smoothWeight_nonneg _ _
    rw [hmul] at hU
    rw [prod_insert hnot, mul_comm (1 - smoothWeight Z p)⁻¹, ← div_eq_mul_inv,
      le_div_iff₀ (sub_pos.mpr hlt)]
    change (∑ n ∈ S, smoothWeight Z n) * (1 - smoothWeight Z p) ≤ _
    change ∑ n ∈ T, smoothWeight Z n ≤ _ at hprev
    linarith

open Classical in
theorem smooth_estimate : ∀ᶠ X : ℕ in atTop, ∀ N : ℕ,
    ∑ a ∈ (Icc 1 N).filter (smooth (wheelPrimes X)),
      smoothWeight (Real.log X / small X ^ 2) a ≤ Real.exp 96 * Real.log X := by
  filter_upwards [wheel_lower, small_atTop.eventually (eventually_ge_atTop 6250),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hW hs hx
  intro N
  let s := small X
  let Z := Real.log X / s ^ 2
  change 6250 ≤ s at hs
  change 0 < Real.log X at hx
  have hs0 : 0 < s := by linarith
  have hZ : 12 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity), ← show Real.exp s = Real.log X from Real.exp_log hx]
    refine le_trans ?_ (exp_dom_four hs)
    have hsq : 6 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg s)]
  have hp : ∀ p ∈ wheelPrimes X, Nat.Prime p := fun _ h => (mem_filter.mp h).2.1
  have hz : ∀ p ∈ wheelPrimes X, Real.log p ≤ Z := fun p h =>
    (Real.log_le_iff_le_exp (by exact_mod_cast (hp p h).pos : 0 < (p : ℝ))).mpr
      (mem_filter.mp h).2.2
  refine (smooth_sum_le_product N _ hZ hp hz).trans
    ((smooth_product _ hZ hp hz).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
  let W := wheel X (zetaCut X)
  have hpos : 0 < W := prod_pos (fun p h => (hp p h).pos)
  have he : W.primeFactors = wheelPrimes X := Nat.primeFactors_prod hp
  have htot : (Nat.totient W : ℝ) / (W : ℝ) =
      ∏ p ∈ wheelPrimes X, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ (by positivity), he]
  rw [prod_inv_distrib, ← htot]
  have h := (inv_mul_le_iff₀ hW.1).mpr hW.2
  simpa only [mul_one] using h

open Classical in
/-- The bound is uniform over the upper cutoff. In particular a smooth
factor above X^(1/8) can be dropped with any fixed logarithmic loss. -/
theorem smooth_tail_rapid (N : ℕ → ℕ) : Rapid fun X =>
    ∑ a ∈ ((Icc 1 (N X)).filter (smooth (wheelPrimes X))).filter
      (fun a : ℕ => Real.log X / 8 ≤ Real.log a), (1 : ℝ) / a := by
  apply rapid_by_exp
  intro k
  filter_upwards [smooth_estimate, small_atTop.eventually
    (eventually_ge_atTop (8 * (k + 3 : ℝ) + 96)),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X h hs hx
  let s := small X
  let Z := Real.log X / s ^ 2
  change 0 < Real.log X at hx
  change 8 * (k + 3 : ℝ) + 96 ≤ s at hs
  have hs0 : 0 < s := by linarith
  have hZ : 0 < Z := by unfold Z; positivity
  let F := (Icc 1 (N X)).filter (smooth (wheelPrimes X))
  let G := F.filter (fun a : ℕ => Real.log X / 8 ≤ Real.log a)
  rw [abs_of_nonneg (show 0 ≤ ∑ a ∈ G, (1 : ℝ) / a by positivity)]
  calc
    _ ≤ Real.exp (-(s^2/8)) * ∑ a ∈ G, smoothWeight Z a := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have hb : s ^ 2 / 8 ≤ Real.log a / Z := by
        rw [le_div_iff₀ hZ]
        refine le_trans ?_ (mem_filter.mp ha).2
        unfold Z
        apply le_of_eq
        field_simp
      unfold smoothWeight
      rw [← mul_div_assoc, ← Real.exp_add]
      exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (by linarith))
        (Nat.cast_nonneg _)
    _ ≤ Real.exp (-(s^2/8)) * (Real.exp 96 * Real.log X) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (sum_le_sum_of_subset_of_nonneg (f := smoothWeight Z) (filter_subset _ _)
        (fun _ _ _ => smoothWeight_nonneg _ _)).trans (h (N X))
    _ ≤ _ := by
      have he : Real.log X = Real.exp s := (Real.exp_log hx).symm
      rw [he, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      change -(s^2/8) + (96 + s) ≤ -((k : ℝ) + 1) * s
      nlinarith [mul_le_mul_of_nonneg_right hs hs0.le]

end RiemannResearch.Analysis.CompositeMellinTransfer
