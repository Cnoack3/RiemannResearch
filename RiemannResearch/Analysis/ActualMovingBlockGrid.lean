/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingExcessGrid

/-!
# A block test for the moving excess

Only the blocks (2^(j-1),2^j] and strikes k ≥ 2 are needed.
A real block is covered by two consecutive grid blocks, using the
same strike rounded down at the smaller height. The resulting bound
has no accumulated loss from rounding at earlier heights.

Source: the requested moving detector at B = 75/14.
-/

noncomputable section
open Filter Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

def MovingBlockGrid (B : ℝ) : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T (1 / 2 + k / Real.log T) ≤
        D * T * Real.exp (-2 * (k : ℝ))

private theorem block_cover {S T : ℝ} (hs : 0 ≤ S) (hst : S ≤ T)
    (hts : T ≤ 2 * S) (v : ℝ) :
    rightLogExcessWindow (T / 2) T v ≤
      rightLogExcessWindow (S / 2) S v + rightLogExcessWindow S (2 * S) v := by
  have h₁ := moving_excess_height (show S / 2 ≤ T / 2 by linarith) v
  have h₂ := moving_excess_height hts v
  have h₃ := rightLogExcessWindow_split_height (show S / 2 ≤ S by linarith) v
  have h₄ := rightLogExcessWindow_split_height (show S ≤ 2 * S by linarith) v
  have h₅ := rightLogExcessWindow_split_height (show T / 2 ≤ T by linarith) v
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem moving_excess_iff_block_grid {B : ℝ} (hB : 0 < B) :
    MovingSlopeTwoExcess B ↔ MovingBlockGrid B := by
  constructor
  · intro hd
    obtain ⟨D,H,hD,h⟩ := (moving_excess_iff_grid hB).mp hd
    refine ⟨D,max H 0,hD,?_⟩
    intro T ht hdT k hk hu
    have hT : 0 ≤ T := (le_max_right _ _).trans ht
    have hg := h T ((le_max_left _ _).trans ht) hdT k (by omega) hu
    rw [rightLogExcessWindow_split_height (show T / 2 ≤ T by linarith)] at hg
    exact (le_add_of_nonneg_left (rightLogExcessWindow_nonneg _ _ _)).trans hg
  rintro ⟨D,H,hD,h⟩
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop H).and
    ((eventually_gt_atTop (1 : ℝ)).and
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)))
  have hU1 := (hU U le_rfl).2.1
  refine ⟨3, 3 * D * Real.exp 4, 0, 2 * U, by positivity, le_rfl, by linarith, ?_⟩
  intro T ht v hv hvB
  have ht1 : 1 < T := by linarith only [ht,hU1]
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht1.le (by norm_num : (1 : ℝ) < 2)
  let S := (2 : ℝ) ^ j
  have hst : S ≤ T := hj
  have hts : T ≤ 2 * S := by rw [pow_succ'] at hj'; exact hj'.le
  have hsu : U ≤ S := by linarith only [ht,hts]
  obtain ⟨hsH,hs1,hlog⟩ := hU S hsu
  have hs0 := zero_lt_one.trans hs1
  have hls := Real.log_pos hs1
  have hss : S ≤ 2 * S := by linarith only [hs0]
  have hll := Real.log_le_log ht0 hts
  rw [Real.log_mul (by norm_num) hs0.ne'] at hll
  have hpos : 0 ≤ v - 1 / 2 := by linarith only [hv.1, div_pos (by norm_num : (0 : ℝ) < 3) hl]
  let x := (v - 1 / 2) * Real.log S
  have hxT : 3 ≤ (v - 1 / 2) * Real.log T := (div_le_iff₀ hl).mp (by linarith only [hv.1])
  have hdiff : (v - 1 / 2) * Real.log T ≤ x + 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hll hpos,
      mul_le_mul_of_nonneg_left h hpos, hv.2]
  have hx : 2 ≤ x := by linarith only [hxT, hdiff]
  let k := ⌊x⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hx)
  have hks : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hbudget := hks.trans (moving_budget_earlier hB.le hlog hs1 hst hvB)
  have hg (W : ℝ) (hsw : S ≤ W) (hd : W ∈ Set.range (fun i : ℕ => (2 : ℝ) ^ i)) :
      rightLogExcessWindow (W / 2) W v ≤ D * W * Real.exp (-2 * (k : ℝ)) := by
    have hlogW := Real.log_le_log hs0 hsw
    have hw := h W (hsH.trans hsw) hd k hk (hbudget.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hls hlogW) hB.le))
    have hwv := (div_le_iff₀ (hls.trans_le hlogW)).mpr
      (hks.trans (mul_le_mul_of_nonneg_left hlogW hpos))
    exact (moving_excess_antitone _ _ (by linarith only [hwv])).trans hw
  have h₁ := hg S le_rfl ⟨j,rfl⟩
  have h₂ := hg (2*S) hss ⟨j+1, pow_succ' _ _⟩
  rw [show 2 * S / 2 = S by ring] at h₂
  have he : Real.exp (-2 * (k : ℝ)) ≤
      Real.exp 4 * Real.exp (-(2 * Real.log T) * (v - 1 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hf : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith only [hdiff, hf]
  calc
    _ ≤ _ := (block_cover hs0.le hst hts v).trans (add_le_add h₁ h₂)
    _ = 3 * D * S * Real.exp (-2 * (k : ℝ)) := by ring
    _ ≤ 3 * D * T * (Real.exp 4 * Real.exp (-(2 * Real.log T) * (v - 1 / 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hst (by positivity)) he
        (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

#print axioms moving_excess_iff_block_grid

end RiemannResearch.Analysis.ActualZeroOrdinate
