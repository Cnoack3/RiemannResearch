import RiemannResearch.Analysis.IntegratedThetaHeatTrace

/-!
# A half-moment for the integrated zero coefficients

Unit-height zero counts with multiplicity give a convergent p-series when a
square root of the ordinate is inserted into the integrated mode weights.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

private def radius (n : ℤ) : ℝ := 1 + |(n : ℝ)|

private theorem radius_pos (n : ℤ) : 0 < radius n := by
  unfold radius
  positivity

private theorem log_window_radius (n : ℤ) :
    Real.log (|(n : ℝ)|+3) ≤ 8 * radius n ^ (1/4 : ℝ) := by
  have h1 := Real.log_le_rpow_div (show 0 ≤ |(n : ℝ)|+3 by positivity)
    (by norm_num : (0:ℝ) < 1/4)
  have h2 : (|(n : ℝ)|+3) ^ (1/4 : ℝ) ≤ (16 * radius n) ^ (1/4 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) (by unfold radius; linarith [abs_nonneg (n:ℝ)]) (by norm_num)
  have h16 : (16:ℝ)^(1/4 : ℝ) = 2 := by
    rw [show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.mul_rpow (by norm_num) (radius_pos n).le, h16] at h2
  linarith

private theorem window_sqrt_ratio {y : ℝ} {n : ℤ} (hn : (n : ℝ) < y) (hy : y ≤ (n : ℝ)+1) :
    Real.sqrt (1+|y|) / (1+y^2) ≤ 16 * radius n ^ (-(3/2:ℝ)) := by
  have hX := radius_pos n
  have hyy : |y| ≤ |(n:ℝ)|+1 := abs_le.mpr
    ⟨by linarith [neg_abs_le (n:ℝ)], by linarith [le_abs_self (n:ℝ)]⟩
  have hroot : Real.sqrt (1+|y|) ≤ 2 * Real.sqrt (radius n) := by
    have h := Real.sqrt_le_sqrt (show 1+|y| ≤ 4 * radius n by
      unfold radius; linarith [abs_nonneg (n:ℝ)])
    rw [Real.sqrt_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hden : radius n ^ 2 ≤ 8 * (1+y^2) := by
    unfold radius
    nlinarith [WeilEF.one_add_sq_ge hn hy, sq_nonneg (|(n:ℝ)|-1), sq_abs (n:ℝ)]
  have hpow : Real.sqrt (radius n) / radius n ^ 2 = radius n ^ (-(3/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (radius n) 2, ← Real.rpow_sub hX]
    norm_num
  rw [← hpow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (pow_pos hX _)]
  calc
    _ ≤ (2 * Real.sqrt (radius n)) * (8 * (1+y^2)) :=
      mul_le_mul hroot hden (by positivity) (by positivity)
    _ = _ := by ring

private theorem radius_series : Summable (fun n : ℤ => radius n ^ (-(5/4:ℝ))) := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 5/4)) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (radius_pos _).le _)]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hn') (by unfold radius; linarith) (by norm_num)

/-- The actual multiplicity times the sqrt-ordinate refinement of the inverse
square weight. -/
def holderWeight (ρ : ActualZero) : ℝ :=
  mult ρ * (Real.sqrt (1+|(ρ:ℂ).im|)/(1+(ρ:ℂ).im^2))

theorem holderWeight_nonneg (ρ : ActualZero) : 0 ≤ holderWeight ρ := by
  unfold holderWeight
  exact mul_nonneg (mult_pos ρ).le (div_nonneg (Real.sqrt_nonneg _) (by positivity))

theorem holderWeight_summable : Summable holderWeight := by
  classical
  obtain ⟨A, hA, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have hLC := Tail.LocalCount.ofWindowCount zetaZeroConfig hA hloc
  let κ : ActualZero → ℤ := fun ρ => WeilEF.key (ρ : ℂ).im
  refine summable_of_sum_le (c := 128*A*∑' n : ℤ, radius n ^ (-(5/4:ℝ)))
    holderWeight_nonneg fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hgroup (n : ℤ) :
      ∑ ρ ∈ s with κ ρ = n, holderWeight ρ ≤ 128*A*radius n ^ (-(5/4:ℝ)) := by
    have hWindow (ρ : ActualZero) (hρ : ρ ∈ s.filter (fun v => κ v = n)) :
        (n : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (n : ℝ) + 1 := by
      have he : κ ρ = n := (Finset.mem_filter.mp hρ).2
      rw [← he]
      exact ⟨WeilEF.key_lt _, WeilEF.le_key_add_one _⟩
    have hwin := hLC.window n (s.filter fun ρ => κ ρ = n) hWindow
    have hroot := radius_pos n
    have hpow : radius n ^ (-(3/2:ℝ)) * radius n ^ (1/4:ℝ) = radius n ^ (-(5/4:ℝ)) := by
      rw [← Real.rpow_add hroot]; norm_num
    calc
      ∑ ρ ∈ s with κ ρ = n, holderWeight ρ ≤
          ∑ ρ ∈ s with κ ρ = n, (16*radius n ^ (-(3/2:ℝ))) * mult ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have he := (Finset.mem_filter.mp hρ).2
        have h1 : (n:ℝ) < (ρ:ℂ).im := by rw [← he]; exact WeilEF.key_lt _
        have h2 : (ρ:ℂ).im ≤ (n:ℝ)+1 := by rw [← he]; exact WeilEF.le_key_add_one _
        unfold holderWeight
        rw [mul_comm _ (mult ρ)]
        exact mul_le_mul_of_nonneg_left (window_sqrt_ratio h1 h2) (mult_pos ρ).le
      _ = (16*radius n ^ (-(3/2:ℝ))) * ∑ ρ ∈ s with κ ρ = n, mult ρ := by rw [Finset.mul_sum]
      _ ≤ (16*radius n ^ (-(3/2:ℝ))) * (A * (8 * radius n ^ (1/4:ℝ))) :=
        mul_le_mul_of_nonneg_left (hwin.trans
          (mul_le_mul_of_nonneg_left (log_window_radius n) (by linarith)))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hroot.le _))
      _ = _ := by rw [← hpow]; ring
  calc
    _ ≤ ∑ n ∈ s.image κ, 128*A*radius n ^ (-(5/4:ℝ)) :=
      Finset.sum_le_sum fun n _ => hgroup n
    _ = 128*A*∑ n ∈ s.image κ, radius n ^ (-(5/4:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (radius_series.sum_le_tsum _ fun n _ =>
      Real.rpow_nonneg (radius_pos n).le _) (by linarith)

end RiemannResearch.Analysis.IntegratedThetaHeatTrace
