/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Harmonic mass for the two-form upper sieve

Count odd pairs weighted by reciprocal product. A union bound for prime
squares leaves at least a quarter of this mass. Grouping by the product
gives a lower bound for the sum of divisor counts divided by the index
on odd squarefree support. This is the mass for local surviving weights
2/p, smaller than the usual 2/(p-2) at each odd prime p.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

private def odds (K : ℕ) := (Icc 1 K).filter fun n => ¬ 2 ∣ n

private def hit (b n : ℕ) : ℝ := if b ∣ n then (n : ℝ)⁻¹ else 0

private lemma hit_nn (b n : ℕ) : 0 ≤ hit b n := by
  unfold hit
  split <;> positivity

private lemma hit_sum (S : Finset ℕ) {b : ℕ} (hb : 0 < b)
    (hs : ∀ n, b*n ∈ S → n ∈ S) :
    ∑ n ∈ S, hit b n ≤ (b : ℝ)⁻¹ * ∑ n ∈ S, (n : ℝ)⁻¹ := by
  have hi : S.filter (fun n => b ∣ n) ⊆ S.image (fun n => b*n) := by
    intro m hm
    obtain ⟨hm', n, rfl⟩ := mem_filter.mp hm
    exact mem_image.mpr ⟨n, hs n hm', rfl⟩
  unfold hit
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  rw [sum_image, mul_sum]
  · simp only [Nat.cast_mul, mul_inv_rev, mul_comm]
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_left hb h

private lemma odd_hit (K : ℕ) {b : ℕ} (hb : 0 < b) :
    ∑ n ∈ odds K, hit b n ≤ (b : ℝ)⁻¹ * ∑ n ∈ odds K, (n : ℝ)⁻¹ := by
  apply hit_sum _ hb
  intro n hn
  obtain ⟨h, ho⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero (fun hz => by simp [hz] at h1)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn', (Nat.le_mul_of_pos_left n hb).trans h2⟩,
    fun he => ho (dvd_mul_of_dvd_right he b)⟩

private lemma odd_log (K : ℕ) :
    Real.log (↑(K+1) : ℝ) ≤ 2 * ∑ n ∈ odds K, (n : ℝ)⁻¹ := by
  have h := hit_sum (Icc 1 K) (by decide : 0 < 2) (by
    intro n hn
    rw [mem_Icc] at hn ⊢
    omega)
  norm_num only [Nat.cast_ofNat] at h
  have hl := log_add_one_le_harmonic K
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hl
  have he : (∑ n ∈ odds K, (n : ℝ)⁻¹) + ∑ n ∈ Icc 1 K, hit 2 n =
      ∑ n ∈ Icc 1 K, (n : ℝ)⁻¹ := by
    rw [odds, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hd : 2 ∣ n <;> simp [hit, hd]
  linarith

private def index (j : ℕ) := 2 * (j+1) + 1

private lemma reciprocal_sum (K : ℕ) :
    ∑ j ∈ range K, ((index j : ℝ)⁻¹)^2 ≤ 1/4 := by
  suffices h : ∑ j ∈ range K, ((index j : ℝ)⁻¹)^2 ≤ 1/4 - 1/(4*((K : ℝ)+1)) from
    h.trans (sub_le_self _ (by positivity))
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    refine (add_le_add ih (le_refl _)).trans ?_
    unfold index
    push_cast
    field_simp
    nlinarith

private def loss (b r s : ℕ) :=
  hit (b*b) r * (s : ℝ)⁻¹ + (r : ℝ)⁻¹ * hit (b*b) s + hit b r * hit b s

private lemma loss_nn (b r s : ℕ) : 0 ≤ loss b r s :=
  add_nonneg (add_nonneg (mul_nonneg (hit_nn _ _) (by positivity))
    (mul_nonneg (by positivity) (hit_nn _ _))) (mul_nonneg (hit_nn _ _) (hit_nn _ _))

private lemma loss_bound (K b : ℕ) (hb : 0 < b) :
    ∑ r ∈ odds K, ∑ s ∈ odds K, loss b r s ≤
      ((b : ℝ)⁻¹)^2 * (3 * (∑ n ∈ odds K, (n : ℝ)⁻¹)^2) := by
  let S := ∑ n ∈ odds K, (n : ℝ)⁻¹
  have hs : 0 ≤ S := sum_nonneg fun n _ => by positivity
  have h := odd_hit K hb
  have h2 := odd_hit K (Nat.mul_pos hb hb)
  have hn : 0 ≤ ∑ n ∈ odds K, hit b n := sum_nonneg fun n _ => hit_nn _ _
  simp only [Nat.cast_mul, mul_inv_rev] at h2
  simp only [loss, sum_add_distrib, ← mul_sum, ← sum_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2 hs)
    (mul_le_mul_of_nonneg_left h2 hs)) (mul_self_le_mul_self hn h)).trans_eq ?_
  dsimp only [S]
  ring

private lemma split_square {p r s : ℕ} (hp : p.Prime) (h : p*p ∣ r*s) :
    p*p ∣ r ∨ p*p ∣ s ∨ p ∣ r ∧ p ∣ s := by
  rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) h) with hr | hs
  · obtain ⟨k, rfl⟩ := hr
    rw [mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
    rcases hp.dvd_mul.mp h with hk | hs
    · exact Or.inl (mul_dvd_mul_left _ hk)
    · exact Or.inr (Or.inr ⟨dvd_mul_right _ _, hs⟩)
  · obtain ⟨k, rfl⟩ := hs
    rw [mul_comm r, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
    rcases hp.dvd_mul.mp h with hk | hr
    · exact Or.inr (Or.inl (mul_dvd_mul_left _ hk))
    · exact Or.inr (Or.inr ⟨hr, dvd_mul_right _ _⟩)

private lemma cover {K r s : ℕ} (hr : r ∈ odds K) (hs : s ∈ odds K) :
    (r : ℝ)⁻¹ * (s : ℝ)⁻¹ ≤
      (if Squarefree (r*s) then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0) +
        ∑ j ∈ range K, loss (index j) r s := by
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => loss_nn _ _ _)
  rename_i h
  rw [zero_add]
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  obtain ⟨hr', hor⟩ := mem_filter.mp hr
  obtain ⟨hs', hos⟩ := mem_filter.mp hs
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr'
  obtain ⟨hs1, hs2⟩ := mem_Icc.mp hs'
  have hpo : ¬ 2 ∣ p := by
    intro he
    exact (Nat.prime_two.dvd_mul.mp (dvd_trans he (dvd_trans (dvd_mul_right p p) hd))).elim hor hos
  have hpk : p ≤ K := by
    rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) hd) with hrp | hsp
    · exact (Nat.le_of_dvd hr1 hrp).trans hr2
    · exact (Nat.le_of_dvd hs1 hsp).trans hs2
  have hp2 := hp.two_le
  obtain ⟨j, hj, hjp⟩ : ∃ j ∈ range K, index j = p :=
    ⟨p/2-1, mem_range.mpr (by omega), by unfold index; omega⟩
  refine le_trans ?_ (single_le_sum (f := fun j => loss (index j) r s)
    (fun _ _ => loss_nn _ _ _) hj)
  rw [hjp, loss]
  have ha := mul_nonneg (hit_nn (p*p) r) (show 0 ≤ (s : ℝ)⁻¹ by positivity)
  have hb := mul_nonneg (show 0 ≤ (r : ℝ)⁻¹ by positivity) (hit_nn (p*p) s)
  have hc := mul_nonneg (hit_nn p r) (hit_nn p s)
  rcases split_square hp hd with h1 | h2 | ⟨h1,h2⟩
  · rw [show hit (p*p) r = (r : ℝ)⁻¹ from if_pos h1]
    exact le_trans (le_add_of_nonneg_right hb) (le_add_of_nonneg_right hc)
  · rw [show hit (p*p) s = (s : ℝ)⁻¹ from if_pos h2]
    exact le_trans (le_add_of_nonneg_left ha) (le_add_of_nonneg_right hc)
  · rw [show hit p r = (r : ℝ)⁻¹ from if_pos h1, show hit p s = (s : ℝ)⁻¹ from if_pos h2]
    exact le_add_of_nonneg_left (add_nonneg ha hb)

/-- Reciprocal product mass of odd pairs with squarefree product. -/
def oddPairMass (K : ℕ) : ℝ :=
  ∑ r ∈ odds K, ∑ s ∈ odds K, if Squarefree (r*s) then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0

/-- At least a quarter of the harmonic mass of the odd box survives. -/
theorem squarefree_pair_quarter (K : ℕ) :
    (∑ n ∈ (Icc 1 K).filter (fun n => ¬ 2 ∣ n), (n : ℝ)⁻¹)^2 ≤ 4 * oddPairMass K := by
  let S := ∑ n ∈ odds K, (n : ℝ)⁻¹
  have h := sum_le_sum (s := odds K) fun r hr =>
    sum_le_sum (s := odds K) fun s hs => cover hr hs
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  have hb : (∑ r ∈ odds K, ∑ s ∈ odds K, ∑ j ∈ range K, loss (index j) r s) ≤
      (1/4 : ℝ) * (3 * S^2) := by
    simp_rw [sum_comm (s := odds K) (t := range K)]
    refine le_trans (sum_le_sum fun j _ => loss_bound K (index j) (by unfold index; omega)) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (reciprocal_sum K) (by positivity)
  change S * S ≤ oddPairMass K + _ at h
  change S^2 ≤ _
  linarith

/-- A lower envelope for the mass on odd squarefree sieve indices. -/
def sieveMass (R : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 R).filter (fun d => (¬ 2 ∣ d) ∧ Squarefree d),
    (d.divisors.card : ℝ) * (d : ℝ)⁻¹

private lemma group_pairs {K R : ℕ} (hk : K*K ≤ R) : oddPairMass K ≤ sieveMass R := by
  let A := ((odds K) ×ˢ (odds K)).filter fun z => Squarefree (z.1*z.2)
  let D := (Icc 1 R).filter fun d => (¬ 2 ∣ d) ∧ Squarefree d
  let g : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have maps : ∀ z ∈ A, g z ∈ D := by
    rintro ⟨r,s⟩ h
    obtain ⟨hp,hf⟩ := mem_filter.mp h
    obtain ⟨hr,hs⟩ := mem_product.mp hp
    obtain ⟨hr',ho⟩ := mem_filter.mp hr
    obtain ⟨hs',ho'⟩ := mem_filter.mp hs
    obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr'
    obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1, (Nat.mul_le_mul hr2 hs2).trans hk⟩,
      fun h2 => (Nat.prime_two.dvd_mul.mp h2).elim ho ho', hf⟩
  have he : oddPairMass K = ∑ z ∈ A, (g z : ℝ)⁻¹ := by
    dsimp only [A, g]
    rw [sum_filter, sum_product]
    simp only [oddPairMass, Nat.cast_mul, mul_inv_rev, mul_comm]
  rw [he, ← sum_fiberwise_of_maps_to' maps (fun n => (n : ℝ)⁻¹)]
  apply sum_le_sum
  intro d hd
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    have he' : g z = d := (mem_filter.mp hz).2
    exact Nat.mem_divisors.mpr ⟨he' ▸ (show z.1 ∣ g z from dvd_mul_right _ _), by omega⟩
  · rintro ⟨r,s⟩ hx ⟨a,b⟩ hy (h : r = a)
    subst a
    have h1 : r*s = d := (mem_filter.mp hx).2
    have h2 : r*b = d := (mem_filter.mp hy).2
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hz => by simp [hz] at h1; omega)
    rw [Nat.eq_of_mul_eq_mul_left hr (h1.trans h2.symm)]

/-- A uniform lower bound with no prime distribution hypothesis. -/
theorem sieveMass_lower {R : ℕ} (hr : 1 ≤ R) :
    (Real.log R)^2 / 64 ≤ sieveMass R := by
  let K := Nat.sqrt R
  have hlog : Real.log R ≤ 2 * Real.log (↑(K+1) : ℝ) := by
    have h0 : 0 < (R : ℝ) := by positivity
    have h1 : (R : ℝ) ≤ (↑(K+1) : ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' R).le
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log h0 h1
  have h0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hr)
  have hl : Real.log R ≤ 4 * ∑ n ∈ odds K, (n : ℝ)⁻¹ := by linarith [odd_log K]
  have hq := squarefree_pair_quarter K
  change (∑ n ∈ odds K, (n : ℝ)⁻¹)^2 ≤ _ at hq
  have hg : oddPairMass K ≤ sieveMass R := group_pairs (Nat.sqrt_le R)
  linarith [mul_self_le_mul_self h0 hl]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squarefree_pair_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squarefree_pair_quarter

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sieveMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sieveMass_lower

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
