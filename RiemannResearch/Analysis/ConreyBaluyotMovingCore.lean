/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingRowCost
import RiemannResearch.Analysis.ConreyBaluyotReducedPartners

/-!
# Uniform restriction of the moving energy to separated reduced pairs

The main estimate is uniform for real heights and every positive fixed width.
From the large reduced products one may discard the whole large-gcd tail
and a bounded number of partners per reduced divisor in either orientation.
Both deletions are controlled absolutely. The bound on the signed sum that
remains is a sufficient open arithmetic condition for the full energy bound.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def retainedRows (T σ y Y : ℝ) (N J X G : ℕ) (R : PartnerSets) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    if (reducedProduct d e : ℝ) ≤ Y then 0 else
    if keepPair R G (Nat.gcd d e) (d / Nat.gcd d e) (e / Nat.gcd d e) then
      residueCell T σ y J X d e else 0

theorem largeModuli_retained_error {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ)
    (hs' : σ ≤ 1) (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re)
    (Y : ℝ) (N J X : ℕ) {G : ℕ} (hG : 1 ≤ G) (R : PartnerSets)
    {S : ℝ} (hS : 0 ≤ S) (hr : ∀ g D, ((R g D).card : ℝ) ≤ S) :
    |largeModuli T σ y Y N J X - retainedRows T σ y Y N J X G R| ≤
    24 * T ^ (-(2 * σ)) * (64 * y * S + 512 * y ^ 2 * (2 * σ - 1) / (G : ℝ) ^ 2) := by
  rw [← sub_eq_iff_eq_add'.mpr (residueRows_split T σ y Y N J X)]
  apply le_trans _ (removed_cells_bound ht hs hs' hy hw N J X hG R hS hr)
  unfold residueRows smallResidues retainedRows residueCell
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp <;> positivity

def movingGcdCut (T : ℝ) (k : ℕ) : ℕ := max 1 ⌈Real.sqrt (movingCost T k)⌉₊

theorem movingCost_le_gcdCut_sq (T : ℝ) (k : ℕ) :
    movingCost T k ≤ (movingGcdCut T k : ℝ) ^ 2 := by
  have h : Real.sqrt (movingCost T k) ≤ (movingGcdCut T k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  by_cases hc : 0 ≤ movingCost T k
  · exact (Real.sq_sqrt hc).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  exact (le_of_not_ge hc).trans (sq_nonneg _)

def movingCore (T : ℝ) (k : ℕ) (R : PartnerSets) : ℝ :=
  let N := movingLength T k
  let σ := movingSigma T k
  retainedRows T σ (movingScale T k) (reducedCut T (2 * σ) N (9 * N))
    N (9 * N) (eulerProductCut T N) (movingGcdCut T k) R

theorem movingCore_error {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ R : PartnerSets, (∀ g D, ((R g D).card : ℝ) ≤ L * (T / movingScale T k)) →
      |movingLargeModuli T k - movingCore T k R| ≤
        24 * (64 * L + 512) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingSharp_lengths hB, movingLength_bounds hB]
    with T ht hl hy
  intro k hk hb R hr
  obtain ⟨hs, hs1, _, hy0, _, _, _⟩ := hl k hk hb
  have hw := moving_weight_half ht hk (hy k hk hb).1
  have ht0 := zero_lt_one.trans ht
  have hG : 1 ≤ movingGcdCut T k := le_max_left _ _
  have hg : 0 < (movingGcdCut T k : ℝ) := Nat.cast_pos.mpr hG
  have hc : movingScale T k ^ 2 * (2 * movingSigma T k - 1) / (movingGcdCut T k : ℝ) ^ 2 ≤ T := by
    rw [div_le_iff₀ (by positivity), mul_comm T]
    exact (div_le_iff₀ ht0).mp (movingCost_le_gcdCut_sq T k)
  unfold movingLargeModuli movingCore
  dsimp only
  apply (largeModuli_retained_error ht0 hs hs1.le hy0 hw _ _ _ _ hG R (by positivity) hr).trans
  rw [← moving_exponential_power ht,
    show 64 * movingScale T k * (L * (T / movingScale T k)) = 64 * L * T by field_simp]
  rw [show 512 * movingScale T k ^ 2 * (2 * movingSigma T k - 1) / (movingGcdCut T k : ℝ) ^ 2 =
    512 * (movingScale T k ^ 2 * (2 * movingSigma T k - 1) / (movingGcdCut T k : ℝ) ^ 2) by ring]
  apply le_trans _ (show 24 * T ^ (-(2 * movingSigma T k)) * (64 * L * T + 512 * T) ≤ _
    by apply le_of_eq; ring)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 512)))
    (by positivity)

/-- Remove small reduced divisors and close pairs together. The two
orientations in keepPair avoid having to count both sides of D. -/
def shortPartners (T : ℝ) (k : ℕ) : PartnerSets := fun _ D =>
  let r := ⌊T / movingScale T k⌋₊
  Finset.Icc 1 r ∪ Finset.Icc (D + 1) (D + r)

theorem shortPartners_card {T : ℝ} (ht : 0 < T) (k g D : ℕ) :
    ((shortPartners T k g D).card : ℝ) ≤ 2 * (T / movingScale T k) := by
  have hy : 0 < movingScale T k := Real.exp_pos _
  let r := ⌊T / movingScale T k⌋₊
  have h : (shortPartners T k g D).card ≤ r + r := by
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  apply (Nat.cast_le.mpr h : ((shortPartners T k g D).card : ℝ) ≤ ((r + r : ℕ) : ℝ)).trans
  rw [Nat.cast_add, two_mul]
  exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

theorem keep_shortPartners_iff (T : ℝ) (k g D E : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hne : D ≠ E) :
    let r := ⌊T / movingScale T k⌋₊
    keepPair (shortPartners T k) (movingGcdCut T k) g D E ↔
      g ≤ movingGcdCut T k ∧ r < D ∧ r < E ∧ (D + r < E ∨ E + r < D) := by
  simp only [keepPair, shortPartners, Finset.mem_union, Finset.mem_Icc]
  omega

def movingSeparated (T : ℝ) (k : ℕ) : ℝ := movingCore T k (shortPartners T k)

theorem movingSeparated_error {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingResidueRows T k - movingSeparated T k| ≤ 15384 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingResidueRows_error hB, movingCore_error hB (by norm_num : (0 : ℝ) ≤ 2),
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 ht
  intro k hk hb
  have ha := abs_le.mp (h1 k hk hb)
  have hc := abs_le.mp (h2 k hk hb (shortPartners T k) (shortPartners_card ht k))
  unfold movingSeparated
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2]

/-- Uniform one-sided comparison at the target scale with no arithmetic hypothesis. -/
theorem movingEnergy_le_separated {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ 1024 * Real.pi * T * movingSeparated T k +
        C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := movingRowRemainder_upper hB
  refine ⟨A + 1024 * Real.pi * 15384, by positivity, ?_⟩
  filter_upwards [ha, movingSeparated_error hB, eventually_gt_atTop (0 : ℝ)] with T h1 h2 ht
  intro k hk hb
  have h := h1 k hk hb
  unfold movingRowRemainder at h
  linarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp (h2 k hk hb)).2
    (by positivity : 0 ≤ Real.pi * T)]

theorem movingSeparated_lower {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      -(C * Real.exp (-2 * (k : ℝ))) ≤ movingSeparated T k := by
  obtain ⟨A, hA, ha⟩ := movingResidueRows_lower hB
  refine ⟨A + 15384, by positivity, ?_⟩
  filter_upwards [ha, movingSeparated_error hB] with T h1 h2
  intro k hk hb
  linarith only [h1 k hk hb, (abs_le.mp (h2 k hk hb)).2]

/-- The outstanding upper estimate begins at depth three. -/
def MovingSeparatedUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingSeparated T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_separated_iff_largeModuli {B : ℝ} (hB : 0 < B) :
    MovingSeparatedUpper B ↔ MovingLargeModuliUpper B := by
  obtain ⟨V, hV⟩ := eventually_atTop.mp ((movingSeparated_error hB).and
    ((movingResidueRows_error hB).and (movingResidueRows_two.and
      (Real.tendsto_log_atTop.eventually_ge_atTop 24576))))
  constructor
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + 15409, max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    obtain ⟨h1, h2, h3, hl⟩ := hV T hv
    have ha := (abs_le.mp (h2 k hk hb)).1
    by_cases hk3 : 3 ≤ k
    · linarith only [ha, (abs_le.mp (h1 k hk hb)).2, hh T hu hd k hk3 hb,
        Real.exp_pos (-2 * (k : ℝ))]
    have hk2 : k = 2 := by omega
    subst k
    have he : |movingResidueRows T 2| ≤ Real.exp (-4) := by
      apply h3.trans
      rw [div_le_iff₀ (by linarith : 0 < Real.log T)]
      linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos (-4)).le]
    norm_num at ha ⊢
    linarith only [ha, (abs_le.mp he).2, Real.exp_pos (-4),
      mul_nonneg hK (Real.exp_pos (-4)).le]
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + 15408, max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    obtain ⟨h1, h2, _, _⟩ := hV T hv
    have hk2 : 2 ≤ k := by omega
    linarith only [hh T hu hd k hk2 hb, (abs_le.mp (h1 k hk2 hb)).1, (abs_le.mp (h2 k hk2 hb)).2]

theorem moving_energy_of_separated {B : ℝ} (hB : 0 < B) (hu : MovingSeparatedUpper B) :
    MovingEnergyUpper B := by
  obtain ⟨K, U, hK, hh⟩ := (moving_separated_iff_largeModuli hB).mp hu
  obtain ⟨V, hV⟩ := eventually_atTop.mp (movingResidueRows_error hB)
  apply moving_energy_of_residue_upper hB (H := max U V) (K := K + 24) (by positivity)
  intro T ht hd k hk hb
  obtain ⟨hu', hv⟩ := max_le_iff.mp ht
  linarith only [hh T hu' hd k hk hb, (abs_le.mp (hV T hv k hk hb)).2]

theorem moving_energy_one_of_separated (hu : MovingSeparatedUpper 1) :
    MovingEnergyUpper 1 :=
  moving_energy_of_separated zero_lt_one hu

theorem moving_energy_three_sevenths_of_separated (hu : MovingSeparatedUpper (3 / 7)) :
    MovingEnergyUpper (3 / 7) :=
  moving_energy_of_separated (by norm_num) hu

end RiemannResearch.Analysis.ConreyBaluyot
