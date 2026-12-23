/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoFiberSieve
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.ParetoRHPrimeGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Cubic logarithmic error in Pareto arrival energy

Source: Section 2 of ParetoTwinArrival.md. Use the finite two-residue sieve
with a single level for all labels and a rounded logarithmic saving. The
outer factor of the threshold includes the whole product K D.
-/

namespace RiemannResearch.Analysis.ParetoTwin
open Finset Filter

/-- The logarithmic split in Section 2 of ParetoTwinArrival.md. -/
noncomputable def sieveK (X : ℕ) : ℕ := ⌊(2/5 : ℝ) * Real.log X / Real.log 4⌋₊

/-- A rounded saving, with A absorbing the uniform constant of the sieve. -/
noncomputable def sieveD (A : ℝ) (X : ℕ) : ℕ := ⌊Real.log X ^ 2 / A⌋₊

private theorem logX_tendsto : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sieveK_bounds :
    ∀ᶠ X : ℕ in atTop, Real.log X ≤ 5 * (sieveK X : ℝ) * Real.log 4 ∧
      (sieveK X : ℝ) * Real.log 4 ≤ (2/5 : ℝ) * Real.log X := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [logX_tendsto.eventually_ge_atTop (5 * Real.log 4)] with X hx
  have hl : 0 < Real.log X := lt_of_lt_of_le (by positivity) hx
  constructor
  · have hk : (2/5 : ℝ) * Real.log X < ((sieveK X : ℝ) + 1) * Real.log 4 :=
      (div_lt_iff₀ h4).mp (Nat.lt_floor_add_one _)
    linarith only [hk, hx]
  · apply (le_div_iff₀ h4).mp
    exact Nat.floor_le (by positivity)

theorem sieveK_lower :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1/5 : ℝ) ≤ ((4 ^ sieveK X : ℕ) : ℝ) := by
  filter_upwards [sieveK_bounds, eventually_gt_atTop 0] with X hk hx
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx' (1/5 : ℝ))
    (pow_pos (by norm_num : (0 : ℝ) < 4) (sieveK X))).mp
  rw [Real.log_rpow hx', Real.log_pow]
  linarith only [hk.1]

theorem sieveD_bounds {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 2 ≤ 2 * (sieveD A X : ℝ) * A ∧
      (sieveD A X : ℝ) * A ≤ Real.log X ^ 2 := by
  filter_upwards [logX_tendsto.eventually_ge_atTop (2 * A + 1)] with X hx
  constructor
  · have hd : Real.log X ^ 2 < ((sieveD A X : ℝ) + 1) * A :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    linarith only [hd, hx, ha, sq_nonneg (Real.log X - 1)]
  · apply (le_div_iff₀ ha).mp
    exact Nat.floor_le (by positivity)

private theorem log_cube_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 3 ≤
      (A * Real.log 4 / 8192) * (X : ℝ) ^ (1/5 : ℝ) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
    (show 0 < (1/5 : ℝ) by norm_num)).def (show 0 < A * Real.log 4 / 8192 by positivity)
  have he : ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 ≤ (A * Real.log 4 / 8192) * x ^ (1/5 : ℝ) := by
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact hx
  exact tendsto_natCast_atTop_atTop.eventually he

/-- The full threshold includes D even in the outer factor. For large X,
8192 K D is at most X^(1/5), while the split point is at most X^(2/5). -/
theorem sieve_threshold {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, threshold (sieveK X) (sieveD A X) ≤ X := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [sieveK_bounds, sieveD_bounds ha, log_cube_small ha,
    eventually_ge_atTop 1] with X hk hd hs hx
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  have hl := Real.log_nonneg hx1
  have hz : (4 : ℝ) ^ sieveK X ≤ (X : ℝ) ^ (2/5 : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos (by norm_num : (0 : ℝ) < 4) (sieveK X))
      (Real.rpow_pos_of_pos hx0 (2/5 : ℝ))).mp
    rw [Real.log_pow, Real.log_rpow hx0]
    exact hk.2
  have hk' : (sieveK X : ℝ) * Real.log 4 ≤ Real.log X := hk.2.trans (by linarith)
  have hkd : 8192 * ((sieveK X : ℝ) * sieveD A X) ≤ (X : ℝ) ^ (1/5 : ℝ) := by
    have hu := mul_le_mul hk' hd.2 (by positivity) hl
    apply le_of_mul_le_mul_right _ (mul_pos ha h4)
    linarith only [hu, hs]
  have hv : (X : ℝ) ^ (1/5 : ℝ) ≤ (X : ℝ) ^ (2/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hp : (X : ℝ) ^ (1/5 : ℝ) * ((X : ℝ) ^ (2/5 : ℝ)) ^ 2 = X := by
    rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hm : (sieveK X : ℝ) * sieveD A X ≤ (X : ℝ) ^ (1/5 : ℝ) / 4 := by
    linarith only [hkd, show 0 ≤ (sieveK X : ℝ) * sieveD A X by positivity]
  have hb : (4 : ℝ) ^ sieveK X + 8192 * ((sieveK X : ℝ) * sieveD A X) ≤
      2 * (X : ℝ) ^ (2/5 : ℝ) := by linarith only [hz, hkd, hv]
  unfold threshold
  have ht := mul_le_mul hm (pow_le_pow_left₀ (by positivity) hb 2)
    (by positivity) (by positivity)
  have he : (X : ℝ) ^ (1/5 : ℝ) / 4 * (2 * (X : ℝ) ^ (2/5 : ℝ)) ^ 2 = X := by
    calc
      _ = (X : ℝ) ^ (1/5 : ℝ) * ((X : ℝ) ^ (2/5 : ℝ)) ^ 2 := by ring
      _ = _ := hp
  exact_mod_cast ht.trans_eq he

/-- The paper's sieve level is safely below the label band. We only
need the eighth power bound to absorb the complete-period remainder. -/
theorem sieve_level :
    ∀ᶠ X : ℕ in atTop,
      let R := ⌊(X : ℝ) ^ (1/40 : ℝ)⌋₊
      2 ≤ R ∧ R ≤ 4 ^ sieveK X ∧ R ^ 8 ≤ X ∧
        1 ≤ Real.log R ∧ Real.log X ≤ 80 * Real.log R := by
  filter_upwards [sieveK_lower, logX_tendsto.eventually_ge_atTop 80,
    eventually_ge_atTop 1] with X hk hl hx
  let y := (X : ℝ) ^ (1/40 : ℝ)
  let R := ⌊y⌋₊
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  have hy : 1 ≤ y := Real.one_le_rpow hx1 (by norm_num)
  have hy0 := zero_lt_one.trans_le hy
  have hR : (R : ℝ) ≤ y := Nat.floor_le hy0.le
  have hR1 : 1 ≤ R := by
    apply Nat.le_floor
    simpa using hy
  have hr1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR1
  have hr0 := zero_lt_one.trans_le hr1
  have hy' : y ≤ 2 * (R : ℝ) := by
    have h : y < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,hr1]
  have hly : Real.log y = (1/40 : ℝ) * Real.log X := by unfold y; rw [Real.log_rpow hx0]
  have hlog := Real.log_le_log hy0 hy'
  rw [Real.log_mul (by norm_num) hr0.ne'] at hlog
  have hl2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlR : 1 ≤ Real.log R := by linarith only [hl,hlog,hly,hl2]
  have hr : 2 ≤ R := by
    by_contra! h
    rw [show R = 1 by omega, Nat.cast_one, Real.log_one] at hlR
    norm_num at hlR
  refine ⟨hr, ?_, ?_, hlR, by linarith only [hl,hlog,hly,hl2]⟩
  · exact Nat.cast_le.mp (hR.trans ((Real.rpow_le_rpow_of_exponent_le hx1
      (show (1/40 : ℝ) ≤ 1/5 by norm_num)).trans hk))
  · have hw : (R : ℝ) ^ 8 ≤ (X : ℝ) := by
      apply (Real.log_le_log_iff (pow_pos hr0 8) hx0).mp
      rw [Real.log_pow]
      norm_num
      linarith only [hl, hly, Real.log_le_log hr0 hR]
    exact_mod_cast hw

/-- Uniform in every label, with the same rounded saving on both signs. -/
theorem uniform_fiber :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ labels (4 ^ sieveK X) (Nat.sqrt (3 * X)),
      sieveD 64000000 X * (fiber X p).card * p ≤ 6 * X := by
  filter_upwards [sieve_level, sieveD_bounds (show (0 : ℝ) < 64000000 by norm_num),
    eventually_ge_atTop 7] with X h hd hx
  intro p hp
  let R := ⌊(X : ℝ) ^ (1/40 : ℝ)⌋₊
  obtain ⟨hr,hk,h8,hl,h80⟩ := h
  obtain ⟨hb,hprime⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hb
  have hs := fiber_log_bound hx hprime hr (hk.trans_lt hlo) h8 hhi hl
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hd' : 10000 * (sieveD 64000000 X : ℝ) ≤ Real.log R ^ 2 := by
    linarith only [hd.2, pow_le_pow_left₀ hlX h80 2]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (fiber X p).card))
    (Nat.cast_nonneg (α := ℝ) p)
  have hreal : (sieveD 64000000 X : ℝ) * (fiber X p).card * p ≤ 6 * (X : ℝ) := by
    linarith only [hm, hs, Nat.cast_nonneg (α := ℝ) X]
  exact_mod_cast hreal

open ParetoRHPrimeGap

/-- Transfer a uniform fiber estimate to the absolute gap-count error. -/
theorem cubic_of_fiber {A : ℝ} (ha : 0 < A)
    (hf : ∀ᶠ X : ℕ in atTop, ∀ p ∈ labels (4 ^ sieveK X) (Nat.sqrt (3 * X)),
      sieveD A X * (fiber X p).card * p ≤ 6 * X) :
    ∀ᶠ X : ℕ in atTop,
      0 ≤ energy X - ((gapIndices X).card : ℝ) ∧
      energy X - ((gapIndices X).card : ℝ) ≤ 200 * A * Real.log 4 / Real.log X ^ 3 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [hf, sieveK_bounds, sieveD_bounds ha, sieve_threshold ha,
    eventually_ge_atTop 8192] with X hfX hk hd ht hx
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hcap := subset_cap (by omega : 7 ≤ X) ht hfX
    (show noise X ⊆ block X from filter_subset _ _)
    (fun _ hn => (mem_filter.mp hn).2)
  have hkd : Real.log X ^ 3 ≤ 10 * A * Real.log 4 * ((sieveK X : ℝ) * sieveD A X) := by
    linarith only [mul_le_mul hk.1 hd.1 (sq_nonneg _) (by positivity)]
  rw [energy_split hx, add_sub_cancel_left]
  have hn : 0 ≤ ∑ n ∈ noise X, ((arrival n : ℝ) / n) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hn, (le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hkd hn,
    mul_le_mul_of_nonneg_left hcap (show 0 ≤ 10 * A * Real.log 4 by positivity)]

/-- One explicit admissible constant, with no optimization. -/
noncomputable def cubicConstant : ℝ := 200 * 64000000 * Real.log 4

theorem cubicConstant_pos : 0 < cubicConstant := by
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold cubicConstant
  positivity

/-- Absolute error for actual consecutive gap-two starts in (X,2X]. -/
theorem cubic_gap :
    ∀ᶠ X : ℕ in atTop,
      0 ≤ energy X - ((gapIndices X).card : ℝ) ∧
      energy X - ((gapIndices X).card : ℝ) ≤ cubicConstant / Real.log X ^ 3 :=
  cubic_of_fiber (by norm_num : (0 : ℝ) < 64000000) uniform_fiber

end RiemannResearch.Analysis.ParetoTwin
