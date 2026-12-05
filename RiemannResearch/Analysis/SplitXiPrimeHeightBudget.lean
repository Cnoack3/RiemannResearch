/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiSixPrimeBudget

/-!
# A two-height prime budget for nested zero windows

Each positive occurrence contributes at least the lower weight for its window.
Its negative companion has the same charge. Splitting at an intermediate
height keeps the larger lower bound for the inner occurrences.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators
namespace RiemannResearch.Analysis.SplitXiPrimeHeightBudget

open ActualZeroOrdinate ActualZeroHorizontalEnergy
open ShiftedXiKernel RealXiPrimeCountBudget XiSixPrimeBudget
open RiemannResearch.RH.WeilExplicitFormula

private def cutoffEmbedding (T : ℝ) : ↥(cutoff T) ↪ ActualZero where
  toFun z := ⟨z.1, (mem_cutoff.mp z.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)

private def positiveZeros (T : ℝ) : Finset ActualZero :=
  (Finset.univ : Finset ↥(cutoff T)).map (cutoffEmbedding T)

private theorem mem_positiveZeros {T : ℝ} {z : ActualZero} :
    z ∈ positiveZeros T ↔ (z : ℂ) ∈ cutoff T := by
  unfold positiveZeros
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact i.property
  · intro hz
    exact Finset.mem_map.mpr ⟨⟨(z : ℂ), hz⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private theorem cutoff_subset {U T : ℝ} (hUT : U ≤ T) : cutoff U ⊆ cutoff T := by
  intro z hz
  obtain ⟨h, hp, hu⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨h, hp, hu.trans hUT⟩

private theorem sum_multiplicities (T : ℝ) :
    (∑ z ∈ positiveZeros T, (zeroMult (z : ℂ) : ℝ)) = (Zeta23.Ncount 0 T : ℝ) := by
  rw [positiveZeros, Finset.sum_map]
  change (∑ i : ↥(cutoff T), (zeroMult i.1 : ℝ)) = (Zeta23.Ncount 0 T : ℝ)
  exact cutoff_multiplicity_sum_real T

/-- The retained positive zeros and their negative partners fit inside the full xi reading. -/
private theorem positive_charges_le {q r : ℝ} (hq : 1 / 2 ≤ q)
    (hgap : 1 ≤ r - q) (T : ℝ) :
    2 * (∑ z ∈ positiveZeros T, pairCharge q r z) ≤ xiReading q - xiReading r := by
  classical
  have hr : 1 / 2 ≤ r := by linarith
  let P := positiveZeros T
  let Q : Finset ActualZero := P.map oneSubEquiv.toEmbedding
  have hpos (z : ActualZero) (hz : z ∈ P) : 0 < (z : ℂ).im :=
    (mem_cutoff.mp (mem_positiveZeros.mp hz)).2.1
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun z hz hqz => by
    obtain ⟨w, hw, e⟩ := Finset.mem_map.mp hqz
    have hw' := hpos w hw
    have hz' := hpos z hz
    have he := congrArg (fun v : ActualZero => (v : ℂ).im) e
    change (1 - (w : ℂ)).im = (z : ℂ).im at he
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at he
    linarith
  have hs := (pairCharge_summable hq hr).sum_le_tsum (P ∪ Q)
    (fun z _ => pairCharge_nonneg hq hgap z)
  rw [Finset.sum_union hdis, pairCharge_tsum hq hr] at hs
  have hmap : (∑ z ∈ Q, pairCharge q r z) = ∑ z ∈ P, pairCharge q r z := by
    calc
      (∑ z ∈ Q, pairCharge q r z) = ∑ z ∈ P, pairCharge q r (oneSubEquiv z) :=
        Finset.sum_map P oneSubEquiv.toEmbedding (pairCharge q r)
      _ = _ := Finset.sum_congr rfl (fun z _ => charge_oneSub q r z)
  rw [hmap] at hs
  change 2 * (∑ z ∈ P, pairCharge q r z) ≤ _
  linarith only [hs]

def lowerWeight (q r H : ℝ) : ℝ :=
  (r ^ 2 - q ^ 2) / ((H ^ 2 + (q + 1 / 2) ^ 2) * (H ^ 2 + (r + 1 / 2) ^ 2))

private theorem weight_le_charge {q r H : ℝ} (hq : 1 / 2 ≤ q) (hgap : 1 ≤ r - q)
    {z : ActualZero} (hz : z ∈ positiveZeros H) :
    (zeroMult (z : ℂ) : ℝ) * lowerWeight q r H ≤ pairCharge q r z := by
  obtain ⟨_, hi, hH⟩ := mem_cutoff.mp (mem_positiveZeros.mp hz)
  have him := pow_le_pow_left₀ hi.le hH 2
  have hq' : 0 < q := by linarith
  have hr' : 0 < r := by linarith
  have hqr : q ≤ r := by linarith
  have hp := sub_nonneg.mpr (pow_le_pow_left₀ hq'.le hqr 2)
  have hrad : lowerWeight q r H ≤ (r ^ 2 - q ^ 2) /
      (((z : ℂ).im ^ 2 + (q + 1 / 2) ^ 2) * ((z : ℂ).im ^ 2 + (r + 1 / 2) ^ 2)) := by
    unfold lowerWeight
    apply div_le_div_of_nonneg_left hp (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg _)).trans (pairCharge_lower hq hgap z)

/-- Two nested finite windows contribute their own lower weights to the same prime reading. -/
theorem split_count_budget {q r U T : ℝ} (hq : 1 / 2 ≤ q) (hgap : 1 ≤ r - q)
    (hUT : U ≤ T) :
    2 * ((Zeta23.Ncount 0 U : ℝ) * lowerWeight q r U +
      ((Zeta23.Ncount 0 T : ℝ) - (Zeta23.Ncount 0 U : ℝ)) * lowerWeight q r T) ≤ xiReading q - xiReading r := by
  classical
  have hsub : positiveZeros U ⊆ positiveZeros T := by
    intro z hz
    exact mem_positiveZeros.mpr (cutoff_subset hUT (mem_positiveZeros.mp hz))
  have hlow := Finset.sum_le_sum
    (s := positiveZeros U) (fun z hz => weight_le_charge hq hgap hz)
  rw [← Finset.sum_mul, sum_multiplicities] at hlow
  have hhigh := Finset.sum_le_sum
    (s := positiveZeros T \ positiveZeros U) (fun z hz => weight_le_charge hq hgap (Finset.mem_sdiff.mp hz).1)
  rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub hsub, sum_multiplicities, sum_multiplicities] at hhigh
  have hfull := positive_charges_le hq hgap T
  rw [← Finset.sum_sdiff hsub] at hfull
  linarith only [hlow, hhigh, hfull]

/-- A third occurrence contradicts the prime-side upper bound when the contributions
of one inner and two outer occurrences already exceed it. -/
theorem count_le_two_of_split_cost {H : ℝ} (hH : 15 ≤ H) (hfirst : 0 < Zeta23.Ncount 0 15)
    (hcost : 2033 / 1000000 < 2 * (lowerWeight (1 / 2) (11 / 2) 15 +
      2 * lowerWeight (1 / 2) (11 / 2) H)) : Zeta23.Ncount 0 H ≤ 2 := by
  have h := split_count_budget (q := 1 / 2) (r := 11 / 2) (U := 15) (T := H)
    (by norm_num) (by norm_num) hH
  have weight (t : ℝ) : lowerWeight (1 / 2) (11 / 2) t = 30 / ((t ^ 2 + 1) * (t ^ 2 + 36)) := by
    norm_num [lowerWeight]
  have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (15 : ℝ)) hH 2
  have hb : 0 ≤ lowerWeight (1 / 2) (11 / 2) H := by rw [weight]; positivity
  have hab : lowerWeight (1 / 2) (11 / 2) H ≤ lowerWeight (1 / 2) (11 / 2) 15 := by
    rw [weight H, weight 15]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  by_contra! hthird
  have hlo : (1 : ℝ) ≤ (Zeta23.Ncount 0 15 : ℝ) :=
    by exact_mod_cast (by omega : 1 ≤ Zeta23.Ncount 0 15)
  have hhi : (3 : ℝ) ≤ (Zeta23.Ncount 0 H : ℝ) :=
    by exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 H)
  have hinner := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hab)
  have htotal := mul_le_mul_of_nonneg_right hhi hb
  nlinarith only [h, hcost, hinner, htotal, readings_one_six_lt]

/-- A first positive occurrence through fifteen rules out a third one through eighteen. -/
theorem count_le_two_through_eighteen_of_count_pos (hfirst : 0 < Zeta23.Ncount 0 15) :
    Zeta23.Ncount 0 18 ≤ 2 :=
  count_le_two_of_split_cost (by norm_num) hfirst (by norm_num [lowerWeight])

/-- The same rational split still rules out a third occurrence through 451/25. -/
theorem count_le_two_through_451_div_25_of_count_pos (hfirst : 0 < Zeta23.Ncount 0 15) :
    Zeta23.Ncount 0 (451 / 25) ≤ 2 :=
  count_le_two_of_split_cost (by norm_num) hfirst (by norm_num [lowerWeight])

private theorem simple_in_positive_window {H : ℝ} (hH : 15 ≤ H)
    (hfirst : 0 < Zeta23.Ncount 0 15) (hcount : Zeta23.Ncount 0 H ≤ 2)
    {ρ : ℂ} (hρ : ρ ∈ cutoff H) : zeroMult ρ = 1 ∧ ρ.re = 1 / 2 := by
  classical
  by_cases hlo : ρ ∈ cutoff 15
  · exact simple_on_line_through_fifteen (T := 15) le_rfl hlo
  have hsub : cutoff 15 ⊆ cutoff H := cutoff_subset hH
  have hs := Finset.sum_sdiff (f := zeroMult) hsub
  rw [← count_eq_sum 15, ← count_eq_sum H] at hs
  let S := cutoff H \ cutoff 15
  have hS : (∑ z ∈ S, zeroMult z) ≤ 1 := by dsimp [S]; omega
  have hz : ρ ∈ S := Finset.mem_sdiff.mpr ⟨hρ, hlo⟩
  have hheight : 15 < ρ.im := by
    by_contra! he
    obtain ⟨hzero, hp, _⟩ := mem_cutoff.mp hρ
    exact hlo (mem_cutoff.mpr ⟨hzero, hp, he⟩)
  have hr : reflect ρ ∈ S := Finset.mem_sdiff.mpr ⟨reflect_mem hρ, fun he => by
    have hu := (mem_cutoff.mp he).2.2
    rw [Zeta23.reflect_im] at hu
    linarith⟩
  have hm := Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hz
  have hp := multiplicity_pos hρ
  constructor
  · omega
  · by_contra hn
    have hne : reflect ρ ≠ ρ := fun he => hn (by
      have he' := congrArg Complex.re he
      rw [reflect_re] at he'
      linarith)
    have hpair : ({reflect ρ, ρ} : Finset ℂ) ⊆ S := by
      intro z he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hr
      · exact hz
    have htwo := Finset.sum_le_sum_of_subset_of_nonneg (f := zeroMult) hpair (fun _ _ _ => Nat.zero_le _)
    simp [hne] at htwo
    have hrp := multiplicity_pos (reflect_mem hρ)
    omega

/-- All positive zeros through eighteen lie on the critical line with analytic order one
when the fifteen-window contains an occurrence. -/
theorem simple_on_line_through_eighteen_of_count_pos (hfirst : 0 < Zeta23.Ncount 0 15)
    {ρ : ℂ} (hρ : ρ ∈ cutoff 18) : zeroMult ρ = 1 ∧ ρ.re = 1 / 2 :=
  simple_in_positive_window (by norm_num) hfirst (count_le_two_through_eighteen_of_count_pos hfirst) hρ

theorem simple_on_line_through_451_div_25_of_count_pos (hfirst : 0 < Zeta23.Ncount 0 15)
    {ρ : ℂ} (hρ : ρ ∈ cutoff (451 / 25)) : zeroMult ρ = 1 ∧ ρ.re = 1 / 2 :=
  simple_in_positive_window (by norm_num) hfirst (count_le_two_through_451_div_25_of_count_pos hfirst) hρ

private theorem signed_simple_of_positive {H : ℝ}
    (hpositive : ∀ {z : ℂ}, z ∈ cutoff H → zeroMult z = 1 ∧ z.re = 1 / 2)
    (ρ : ActualZero) (h : |(ρ : ℂ).im| ≤ H) : zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hzero | hpos
  · let z := oneSubEquiv ρ
    have e : (z : ℂ) = 1 - (ρ : ℂ) := rfl
    have he : (z : ℂ).im = -(ρ : ℂ).im := by simp [e]
    rw [abs_of_neg hneg] at h
    have hz : (z : ℂ) ∈ cutoff H :=
      mem_cutoff.mpr ⟨z.property, by rw [he]; linarith, he.trans_le h⟩
    obtain ⟨hm, hre⟩ := hpositive hz
    refine ⟨?_, ?_⟩
    · simpa only [z, oneSub_mult] using hm
    · rw [e, Complex.sub_re, Complex.one_re] at hre
      linarith
  · have hn := ActualZeroReciprocalConstant.twenty_lt_ordinate_sq ρ
    rw [hzero] at hn
    norm_num at hn
  · rw [abs_of_pos hpos] at h
    exact hpositive (mem_cutoff.mpr ⟨ρ.property, hpos, h⟩)

/-- A positive first occurrence and a count at most two exclude both multiple
and off-line zeros of either ordinate sign throughout the larger window. -/
theorem simple_on_line_of_abs_im_le_of_count_le_two {H : ℝ} (hH : 15 ≤ H)
    (hfirst : 0 < Zeta23.Ncount 0 15) (hcount : Zeta23.Ncount 0 H ≤ 2)
    (ρ : ActualZero) (h : |(ρ : ℂ).im| ≤ H) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  signed_simple_of_positive (simple_in_positive_window hH hfirst hcount) ρ h

/-- The height-eighteen conditional covers either sign, with full analytic order. -/
theorem simple_on_line_of_abs_im_le_eighteen (hfirst : 0 < Zeta23.Ncount 0 15) (ρ : ActualZero)
    (h : |(ρ : ℂ).im| ≤ 18) : zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  signed_simple_of_positive (simple_on_line_through_eighteen_of_count_pos hfirst) ρ h

/-- The signed prime-side simplicity and critical-line conclusion reaches height 451/25. -/
theorem simple_on_line_of_abs_im_le_451_div_25 (hfirst : 0 < Zeta23.Ncount 0 15) (ρ : ActualZero)
    (h : |(ρ : ℂ).im| ≤ 451 / 25) : zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  signed_simple_of_positive (simple_on_line_through_451_div_25_of_count_pos hfirst) ρ h

/--
info: 'RiemannResearch.Analysis.SplitXiPrimeHeightBudget.simple_on_line_of_abs_im_le_eighteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_on_line_of_abs_im_le_eighteen

/--
info: 'RiemannResearch.Analysis.SplitXiPrimeHeightBudget.simple_on_line_of_abs_im_le_451_div_25' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_on_line_of_abs_im_le_451_div_25

end RiemannResearch.Analysis.SplitXiPrimeHeightBudget
