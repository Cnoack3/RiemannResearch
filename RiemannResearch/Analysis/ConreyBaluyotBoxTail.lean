/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotBoxAbel
import RiemannResearch.Analysis.ConreyBaluyotBoxMass
import RiemannResearch.Analysis.ConreyBaluyotMovingCore
import RiemannResearch.Analysis.ConreyBaluyotProductSplit
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotFreezeShifts
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square-root bound and a shorter signed test for moving energy

The tail above T H costs at most a constant times N²/(T H) up to
four harmonic factors, in units of exp(-2k). The upper bound on
the remaining signed prefix is a separate arithmetic question.

Source: the moving detector problem and the finite identities in the imported modules.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

def boxCost (T : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * (1 + reciprocalMass (2 * (9 * N))) ^ 4 / T

theorem residueRows_box {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hy : 0 < y)
    (N : ℕ) {H X : ℕ} (hH : 1 ≤ H)
    (hx : ⌊T * H⌋₊ ≤ X) (hx' : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ)) :
    |residueRows T σ y N (9 * N) X - residueRows T σ y N (9 * N) ⌊T * H⌋₊| ≤
      400 * (T * H) ^ (-(2 * σ)) * (N : ℝ) ^ 2 *
        (1 + reciprocalMass (2 * (9 * N))) ^ 4 := by
  let J := 9 * N
  let C := 20 * (T * H) ^ (-(2 * σ)) * reciprocalMass (2 * J)
  have hR := reciprocalMass_nonneg (2 * J)
  have hC : 0 ≤ C := by unfold C; positivity
  have ha (n : ℕ) (hn : 0 < n) : |mellinRealCoeff σ y n| ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_mellinRealCoeff_le_one hs hy hn
  apply le_trans _ ((mul_le_mul_of_nonneg_left (gridMass_total N) hC).trans ?_)
  · unfold residueRows
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    have hd0 := (Finset.mem_Icc.mp hd).1
    have he0 := (Finset.mem_Icc.mp he).1
    rw [← mul_sub, abs_mul, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (ha d hd0) (abs_nonneg _) (ha e he0))).trans
    exact residueError_box ht (by linarith) hd0 he0 hH hx hx'
  · have hR' := reciprocalMass_nonneg N
    have hh : reciprocalMass N ≤ reciprocalMass (2 * J) := by
      unfold reciprocalMass
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc le_rfl (show N ≤ 2 * J by unfold J; omega)) (by intros; positivity)
    have hh' : 1 + reciprocalMass N ≤ 1 + reciprocalMass (2 * J) := add_le_add le_rfl hh
    have h1 : reciprocalMass (2 * J) * (1 + reciprocalMass N) ^ 3 ≤
        (1 + reciprocalMass (2 * J)) * (1 + reciprocalMass (2 * J)) ^ 3 :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (pow_le_pow_left₀ (by positivity) hh' 3) (by positivity) (by positivity)
    unfold C
    change _ ≤ 400 * (T * H) ^ (-(2 * σ)) * (N : ℝ)^2 * (1 + reciprocalMass (2 * J))^4
    linarith only [mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (T * H) ^ (-(2 * σ)) * (N : ℝ)^2)]

def movingPrefix (T : ℝ) (k H : ℕ) : ℝ :=
  let N := movingLength T k
  residueRows T (movingSigma T k) (movingScale T k) N (9 * N)
    (min (eulerProductCut T N) ⌊T * H⌋₊)

def movingBoxCost (T : ℝ) (k : ℕ) := boxCost T (movingLength T k)

theorem movingPrefix_tail {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ H : ℕ, 1 ≤ H →
      |movingResidueRows T k - movingPrefix T k H| ≤
        400 * (movingBoxCost T k / H) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingSharp_lengths hB] with T ht hl
  intro k hk hb H hH
  obtain ⟨hs, _, _, hy, _, _, hx⟩ := hl k hk hb
  have ht0 := zero_lt_one.trans ht
  have hh : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hh0 := zero_lt_one.trans_le hh
  unfold movingResidueRows movingPrefix movingBoxCost boxCost
  dsimp only
  rcases le_total ⌊T * H⌋₊ (eulerProductCut T (movingLength T k)) with he|he
  · rw [min_eq_right he]
    apply (residueRows_box ht0 hs hy _ hH he hx).trans
    rw [Real.mul_rpow ht0.le hh0.le, ← moving_exponential_power ht]
    have hpow := Real.rpow_le_rpow_of_exponent_le hh
      (by linarith only [hs] : -(2 * movingSigma T k) ≤ -1)
    rw [Real.rpow_neg hh0.le (1 : ℝ), Real.rpow_one] at hpow
    apply le_trans (b := 400 * (T ^ (-(2 * movingSigma T k)) * (H : ℝ)⁻¹) *
      (movingLength T k : ℝ)^2 * (1 + reciprocalMass (2 * (9 * movingLength T k))) ^ 4)
    · gcongr
    · exact le_of_eq (by field_simp <;> ring)
  · rw [min_eq_left he, sub_self, abs_zero]
    positivity


theorem movingPrefix_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ H : ℕ, |movingPrefix T k H| ≤
      4 * H * ((8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ))) +
      2 * poleZeta (movingSigma T k) * reciprocalMass (movingLength T k) ^ 3 := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), movingSharp_lengths hB,
    moving_firstPole_bound hB] with T ht hl hp
  intro k hk hb H
  obtain ⟨hs, hs1, hn, hy, _, _, hx⟩ := hl k hk hb
  have ht0 : 0 < T := by linarith
  let N := movingLength T k
  let M := min (eulerProductCut T N) ⌊T * H⌋₊
  have hM : (M : ℝ) ≤ T * H :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hj : (M : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans hx
  have hf : firstPoleFactor (movingSigma T k) (movingScale T k) N - 1 ≤
      (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    have ha := hp k hk hb
    unfold movingFirstPole at ha
    unfold N
    linarith only [ha]
  change |residueRows T (movingSigma T k) (movingScale T k) N (9 * N) M| ≤ _
  rw [← sub_eq_iff_eq_add'.mpr (divisorShifts_decomp (by linarith : 2 ≤ T)
    (movingSigma T k) (movingScale T k) N hj)]
  apply (abs_sub _ _).trans
  exact add_le_add ((divisorShifts_prefix (J := 9 * N) ht hs hs1.le hy hn hM).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))) (principalRows_prefix ht0 hs hy N hj)

theorem movingSeparated_split {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ H : ℕ, 1 ≤ H →
      |movingSeparated T k - movingPrefix T k H| ≤
        (15384 + 400 * (movingBoxCost T k / H)) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingSeparated_error hB, movingPrefix_tail hB] with T hs hp
  intro k hk hb H hH
  have h1 := abs_le.mp (hs k hk hb)
  have h2 := abs_le.mp (hp k hk hb H hH)
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

private theorem ceil_bounds {x : ℝ} (h : 0 ≤ x) :
    1 ≤ ⌈x⌉₊ + 1 ∧ x ≤ ((⌈x⌉₊ + 1 : ℕ) : ℝ) ∧ ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ x + 2 := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · push_cast
    linarith [Nat.le_ceil x]
  · push_cast
    linarith [Nat.ceil_lt_add_one h]

def boxLoss (T : ℝ) (k : ℕ) : ℝ :=
  (15384 + 400 * Real.sqrt (movingBoxCost T k) +
    4 * (Real.sqrt (movingBoxCost T k) + 2) * (8 * Real.exp 2 + 8)) *
      Real.exp (-2 * (k : ℝ)) +
    2 * poleZeta (movingSigma T k) * reciprocalMass (movingLength T k) ^ 3

theorem movingSeparated_box_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingSeparated T k| ≤ boxLoss T k := by
  filter_upwards [movingSeparated_split hB, movingPrefix_bound hB, eventually_gt_atTop (0 : ℝ)]
    with T hs hp ht
  intro k hk hb
  have hk2 : 2 ≤ k := by omega
  let x := Real.sqrt (movingBoxCost T k)
  let H := ⌈x⌉₊ + 1
  have hcost : 0 ≤ movingBoxCost T k := by unfold movingBoxCost boxCost; positivity
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  obtain ⟨hH, hlo, hhi⟩ := ceil_bounds hx
  have hh : movingBoxCost T k / H ≤ x := by
    rw [div_le_iff₀ (by unfold H; positivity)]
    exact (Real.sq_sqrt hcost).symm.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hlo hx)
  have h1 := abs_le.mp (hs k hk2 hb H hH)
  have h2 := abs_le.mp (hp k hk2 hb H)
  have h3 := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-2 * (k : ℝ))).le
  have h4 := mul_le_mul_of_nonneg_right (show (H : ℝ) ≤ x + 2 from hhi)
    (by positivity : 0 ≤ (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)))
  change |movingSeparated T k| ≤ (15384 + 400 * x + 4 * (x + 2) * (8 * Real.exp 2 + 8)) *
    Real.exp (-2 * (k : ℝ)) + 2 * poleZeta (movingSigma T k) * reciprocalMass (movingLength T k)^3
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, h4]

theorem movingEnergy_box_bound {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ 1024 * Real.pi * T * boxLoss T k +
        C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C, hC, h⟩ := movingEnergy_le_separated hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, movingSeparated_box_bound hB, eventually_gt_atTop (0 : ℝ)] with T he hs ht
  intro k hk hb
  exact (he k (by omega) hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp (hs k hk hb)).2 (by positivity)) le_rfl)


/-- Retain only products up to T times one plus the ceiling of the squared loss. -/
def movingBoxPrefix (T : ℝ) (k : ℕ) : ℝ :=
  movingPrefix T k (⌈movingBoxCost T k⌉₊ + 1)

theorem movingSeparated_boxPrefix {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingSeparated T k - movingBoxPrefix T k| ≤
        15784 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingSeparated_split hB, eventually_gt_atTop (0 : ℝ)] with T hs ht
  intro k hk hb
  have hc : 0 ≤ movingBoxCost T k := by unfold movingBoxCost boxCost; positivity
  obtain ⟨hH, hlo, _⟩ := ceil_bounds hc
  apply (hs k (by omega) hb _ hH).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [(div_le_one (by positivity : 0 < ((⌈movingBoxCost T k⌉₊ + 1 : ℕ) : ℝ))).mpr hlo]

def MovingBoxPrefixUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingBoxPrefix T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_separated_iff_boxPrefix {B : ℝ} (hB : 0 < B) :
    MovingSeparatedUpper B ↔ MovingBoxPrefixUpper B := by
  obtain ⟨V, hv⟩ := eventually_atTop.mp (movingSeparated_boxPrefix hB)
  constructor
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + 15784, max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨h1, h2⟩ := max_le_iff.mp ht
    linarith only [hh T h1 hd k hk hb, (abs_le.mp (hv T h2 k hk hb)).1]
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + 15784, max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨h1, h2⟩ := max_le_iff.mp ht
    linarith only [hh T h1 hd k hk hb, (abs_le.mp (hv T h2 k hk hb)).2]

theorem moving_energy_of_boxPrefix {B : ℝ} (hB : 0 < B) (hp : MovingBoxPrefixUpper B) :
    MovingEnergyUpper B :=
  moving_energy_of_separated hB ((moving_separated_iff_boxPrefix hB).mpr hp)

#print axioms movingSeparated_box_bound
#print axioms movingEnergy_box_bound
#print axioms movingSeparated_boxPrefix
#print axioms moving_separated_iff_boxPrefix
#print axioms moving_energy_of_boxPrefix

end RiemannResearch.Analysis.ConreyBaluyot
