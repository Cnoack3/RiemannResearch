import RiemannResearch.Analysis.MicroscopicExceedanceBlocks
import RiemannResearch.Analysis.DyadicIntegralBound
import Mathlib.Tactic

/-!
# Exponential exceedances at all real heights

Sum the dyadic estimates with the same strike on every block. Both
the event and the width may depend on the final real height. The
finite initial segment has an absolute count cap.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.MicroscopicCountTail
open ActualZeroOrdinate ActualZeroWindowVariance

theorem hit_head {H T h D : ℝ} (hH : 0 < H) (hh : h ≤ 1) (hd : 1 ≤ D) (k : ℕ) :
    (∫ t in (0:ℝ)..2*H, hit T h (D*k) t) ≤
      2 * Real.exp (Ncount 0 (2*H+1) : ℝ) * H * Real.exp (-(k:ℝ)) := by
  have hd0 := zero_lt_one.trans_le hd
  have hy : 0 ≤ D * k := by positivity
  by_cases hk : (Ncount 0 (2*H+1):ℝ) ≤ k
  · refine (hit_empty hy (by positivity : 0 ≤ 2*H) ?_).trans (by positivity)
    intro t ht _
    have hm := Ncount_mono (a:=t) (c:=0) (b:=t+h) (d:=2*H+1) ht.1 (by linarith [ht.2])
    exact (Nat.cast_le.mpr hm).trans (hk.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hd))
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume (0:ℝ) (2*H) := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on (by positivity : 0 ≤ 2*H)
    (hit_integrable T h hy).intervalIntegrable hi (fun t _ => (hit_bounds T h _ t).2)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have he := Real.one_le_exp (show 0 ≤ (Ncount 0 (2*H+1):ℝ) + -(k:ℝ) by linarith)
  rw [Real.exp_add] at he
  linarith only [mul_le_mul_of_nonneg_left he hH.le]

/-- Absolute constants for all physical widths up to one with
2 h log T ≤ k. The height threshold is independent of k and h. -/
theorem physical_exceedance :
    ∃ D A : ℝ, 1 ≤ D ∧ 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → ∀ h : ℝ, h ≤ 1 → 2*h*Real.log T ≤ k →
        volume.real (exceed T h (D*k)) / T ≤ A * Real.exp (-(k:ℝ)) := by
  obtain ⟨D,P,hd,hp,hb⟩ := hit_block
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hb.and (eventually_ge_atTop (8:ℝ)))
  have hH' := (hH H le_rfl).2
  have hH0 : 0 < H := by linarith
  let A := 2 * Real.exp (Ncount 0 (2*H+1) : ℝ) + 2 * P
  have ha : 0 < A := by unfold A; positivity
  refine ⟨D,A,hd,ha,?_⟩
  filter_upwards [eventually_ge_atTop H] with T ht
  intro k hk h hh hhT
  have ht0 := hH0.trans_le ht
  have hd0 := zero_lt_one.trans_le hd
  have hy : 0 ≤ D * k := by positivity
  let f := hit T h (D*k)
  let F := fun u : ℝ => ∫ t in (0:ℝ)..u, f t
  let E := Real.exp (-(k:ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hi : Integrable f := hit_integrable T h hy
  have hmono : MonotoneOn F (Ici H) := by
    intro a ha b _ hab
    exact intervalIntegral.integral_mono_interval le_rfl (hH0.le.trans ha) hab
      (ae_of_all _ (fun t => (hit_bounds T h (D*k) t).1)) hi.intervalIntegrable
  have hhead : F (2*H) ≤ A * H * E := by
    refine (hit_head (T:=T) hH0 hh hd k).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hH0.le) hE.le
  have hstep (U : ℝ) (hu : H ≤ U) : F (2*U) - F U ≤ 2*P * U * E := by
    have hU : 8 ≤ U := hH'.trans hu
    have hU0 : 0 < U := by linarith
    have hw : 2*U/2 ≤ T → h ≤ (k:ℝ)/Real.log (2*U) := by
      intro hUT
      have hl := Real.log_pos (show 1 < 2*U by linarith)
      by_cases hn : 0 ≤ h
      · have he : Real.log (2*U) ≤ 2 * Real.log T := by
          rw [Real.log_mul (by norm_num) hU0.ne']
          linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ T),
            Real.log_le_log hU0 (by linarith : U ≤ T)]
        rw [le_div_iff₀ hl]
        linarith only [hhT, mul_le_mul_of_nonneg_left he hn]
      exact (le_of_not_ge hn).trans (by positivity)
    have hs := (hH (2*U) (by linarith)).1 k hk T h hh hw
    rw [show 2*U/2=U by ring] at hs
    have he : F U + (∫ t in U..2*U, f t) = F (2*U) :=
      intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
    rw [← he, add_sub_cancel_left]
    exact hs.trans_eq (by unfold E; ring)
  have hass := RiemannResearch.Analysis.bound_of_dyadic_linear_weight F (fun _ => E)
    hH0 ha.le (show 2*P ≤ A from le_add_of_nonneg_left (by positivity))
    hmono (fun _ _ _ _ _ => le_rfl) (fun _ _ => hE.le) hhead hstep T ht
  rw [← hit_integral T h hy ht0.le, div_le_iff₀ ht0]
  exact hass.trans_eq (by unfold E; ring)

#print axioms physical_exceedance

end RiemannResearch.Analysis.MicroscopicCountTail
