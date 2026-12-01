import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic

/-! Elementary integral comparisons for the positive power series at a real cutoff. -/

open Set MeasureTheory intervalIntegral
open scoped Interval BigOperators

namespace RiemannResearch.Analysis.PowerSumCutoff

theorem head_le {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d) (hd1 : d < 1) :
    (∑ j ∈ Finset.range ⌊x⌋₊, ((j : ℝ) + 1) ^ (-d)) ≤ x ^ (1 - d) / (1 - d) := by
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  cases h : ⌊x⌋₊ with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  | succ N =>
    rw [h, Nat.cast_succ] at hfloor
    have ha : AntitoneOn (fun t : ℝ => t ^ (-d)) (Icc 1 (1 + (N : ℝ))) :=
      fun _ hu _ _ huv => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hu.1) huv (by linarith)
    have hb := ha.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith : -1 < -d)), show - d + 1 = 1 - d by ring,
      Real.one_rpow] at hb
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_succ] at hb ⊢
    have he : (∑ j ∈ Finset.range N, ((j : ℝ) + 1 + 1) ^ (-d)) =
        ∑ j ∈ Finset.range N, (1 + ((j : ℝ) + 1)) ^ (-d) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm ((j : ℝ) + 1) 1]
    rw [he]
    have hmono := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 + (N : ℝ) by positivity)
      (show 1 + (N : ℝ) ≤ x by linarith) (show 0 ≤ 1 - d by linarith)
    apply (le_div_iff₀ (by linarith : 0 < 1 - d)).mpr
    have hb' := (le_div_iff₀ (by linarith : 0 < 1 - d)).mp hb
    nlinarith

private theorem mass_from {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    (N : ℝ) ^ (-d) / d ≤ (∑' j : ℕ, (((j + N : ℕ) : ℝ)) ^ (-1 - d)) ∧
    (∑' j : ℕ, (((j + N : ℕ) : ℝ)) ^ (-1 - d)) ≤ (N : ℝ) ^ (-1 - d) + (N : ℝ) ^ (-d) / d := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let f := fun t : ℝ => t ^ (-1 - d)
  have ha : AntitoneOn f (Ici (N : ℝ)) :=
    fun _ hu _ _ huv => Real.rpow_le_rpow_of_nonpos (hNr.trans_le hu) huv (by linarith)
  have hpos : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t :=
    fun _ ht => Real.rpow_nonneg ((hNr.trans ht).le) _
  have hs : Summable (fun j : ℕ => f (j + N : ℕ)) := (summable_nat_add_iff N).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -1 - d < -1))
  have hi : IntegrableOn f (Ioi (N : ℝ)) := integrableOn_Ioi_rpow_of_lt (by linarith) hNr
  have hval : (∫ t in Ioi (N : ℝ), f t) = (N : ℝ) ^ (-d) / d := by
    rw [show (∫ t in Ioi (N : ℝ), f t) = - (N : ℝ) ^ ((-1 - d) + 1) / ((-1 - d) + 1) from
      integral_Ioi_rpow_of_lt (by linarith) hNr, show (-1 - d) + 1 = -d by ring, neg_div_neg_eq]
  have hl := AntitoneOn.integral_le_tsum_comp_add N ha (Real.summable_nat_rpow.mpr (by linarith : -1 - d < -1)) hpos
  have hu := AntitoneOn.tsum_comp_add_le_integral N ha hi hpos
  rw [hval] at hl hu
  refine ⟨hl, ?_⟩
  calc
    (∑' j : ℕ, f (j + N : ℕ)) = f N + ∑' j : ℕ, f (j + N + 1 : ℕ) := by
      simpa only [Nat.zero_add, Nat.add_right_comm] using hs.tsum_eq_zero_add
    _ ≤ _ := by
      change f N + _ ≤ f N + _
      linarith only [hu]

theorem mass_bounds {d : ℝ} (hd : 0 < d) :
    1 / d ≤ (∑' j : ℕ, ((j : ℝ) + 1) ^ (-1 - d)) ∧
    (∑' j : ℕ, ((j : ℝ) + 1) ^ (-1 - d)) ≤ 1 + 1 / d := by
  simpa only [Nat.cast_add, Nat.cast_one, Real.one_rpow] using mass_from (N := 1) (by decide) hd

theorem tail_bounds {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d) :
    |(∑' j : ℕ, ((⌊x⌋₊ : ℝ) + (j : ℝ) + 1) ^ (-1 - d)) - x ^ (-d) / d| ≤ x ^ (-1 - d) := by
  let K := ⌊x⌋₊ + 1
  have hx0 : 0 < x := by linarith
  have hK : x ≤ (K : ℝ) := by simpa [K] using (Nat.lt_floor_add_one x).le
  have hK' : (K : ℝ) ≤ x + 1 := by simpa [K] using add_le_add_right (Nat.floor_le hx0.le) 1
  have hi := intervalIntegral.intervalIntegrable_rpow (μ := volume)
    (a := x) (b := (K : ℝ)) (r := -1 - d)
    (Or.inr (notMem_uIcc_of_lt hx0 (hx0.trans_le hK)))
  have hc : (∫ t in x..(K : ℝ), t ^ (-1 - d)) ≤ (∫ _t in x..(K : ℝ), x ^ (-1 - d)) :=
    intervalIntegral.integral_mono_on hK hi (by simp)
      (fun t ht => Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by linarith))
  rw [integral_rpow (r := -1 - d) (Or.inr ⟨by linarith, notMem_uIcc_of_lt hx0 (hx0.trans_le hK)⟩),
    show (-1 - d) + 1 = -d by ring, intervalIntegral.integral_const, smul_eq_mul] at hc
  have hdisc : x ^ (-d) / d - (K : ℝ) ^ (-d) / d ≤ x ^ (-1 - d) := calc
    _ = ((K : ℝ) ^ (-d) - x ^ (-d)) / (-d) := by rw [div_neg]; ring
    _ ≤ ((K : ℝ) - x) * x ^ (-1 - d) := hc
    _ ≤ 1 * x ^ (-1 - d) := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
    _ = _ := one_mul _
  have hb := mass_from (N := K) (Nat.succ_pos _) hd
  have he : (∑' j : ℕ, ((j + K : ℕ) : ℝ) ^ (-1 - d)) =
      ∑' j : ℕ, ((⌊x⌋₊ : ℝ) + (j : ℝ) + 1) ^ (-1 - d) := by
    apply tsum_congr
    intro j
    simp only [K, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [he] at hb
  have h₁ := Real.rpow_le_rpow_of_nonpos hx0 hK (show - 1 - d ≤ 0 by linarith)
  have h₂ := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hx0 hK (neg_nonpos.mpr hd.le)) hd.le
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

end RiemannResearch.Analysis.PowerSumCutoff
