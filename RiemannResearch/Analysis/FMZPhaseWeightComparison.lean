import RiemannResearch.Analysis.FMZLogarithmicTail

/-! # Radial comparisons for prime-torus height and signed phase

These give the radial specializations of section 3 of the FMZ endpoint note.
-/

noncomputable section
open Filter RiemannResearch.Fourier
open scoped Topology
namespace RiemannResearch.Analysis.FMZLogarithmicTail
open FMZCriticalSobolev

/-- An additional constant in the arithmetic height does not affect the radial weak tail. -/
theorem tendsto_affine_height_tail_of_energy {d : ℕ}
    (a : Lattice d → ℂ) (w : Lattice d → ℝ) {M : ℝ} (hM : 0 < M)
    (hw : ∀ k, w k ≤ 1 + M * ‖k‖) (hE : Summable (energy a)) :
    Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0) := by
  have h2M : 0 < 2 * M := by positivity
  have h := (tendsto_radius_mul_tail hE).comp (tendsto_id.atTop_div_const h2M)
  have hmajor : Tendsto (fun x : ℝ =>
      (2 * M) * (x / (2 * M) * modeTail a (fun k => ‖k‖) (x / (2 * M))))
      atTop (𝓝 0) := by simpa [Function.comp_def] using h.const_mul (2 * M)
  have ha := summable_norm_of_energy hE
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (modeTail_nonneg ..)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have htail : modeTail a w x ≤ modeTail a (fun k => ‖k‖) (x / (2 * M)) := by
      apply (modeTail_summable ha w x).tsum_le_tsum _
        (modeTail_summable ha (fun k => ‖k‖) (x / (2 * M)))
      intro k
      by_cases hk : x < w k
      · have hrad : x / (2 * M) < ‖k‖ := (div_lt_iff₀ h2M).2 (by
          nlinarith only [hk, hw k, hx])
        simp [hk, hrad]
      · simp only [if_neg hk]; split_ifs <;> positivity
    calc
      _ ≤ x * modeTail a (fun k => ‖k‖) (x / (2 * M)) :=
        mul_le_mul_of_nonneg_left htail (by linarith)
      _ = _ := by field_simp [hM.ne'] <;> ring

/-- A radial squared logarithm controls the phase energy in each fixed direction. -/
theorem summable_phase_logEnergy_of_radial_log {d : ℕ}
    (a : Lattice d → ℂ) (u : Lattice d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ M * ‖k‖)
    (hE : Summable (fun k => energy a k * (Real.log (2 + ‖k‖))^2)) :
    Summable (logEnergy a u) := by
  let C := (1 + Real.log (1 + M)) / Real.log 2 + 1
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ 1 + Real.log (1 + M) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  apply (hE.mul_right (C^2)).of_norm_bounded
  intro k
  have h0 := norm_nonneg k
  have h1 := one_le_logFactor (hu k)
  have h2r : Real.log (2 : ℝ) ≤ Real.log (2 + ‖k‖) := Real.log_le_log (by norm_num) (by linarith)
  have hlog := Real.log_le_log (show 0 < 1 + u k by linarith [hu k])
    (show 1 + u k ≤ (1 + M) * (2 + ‖k‖) by nlinarith [hbound k])
  rw [Real.log_mul (by linarith : 1 + M ≠ 0) (by linarith : 2 + ‖k‖ ≠ 0)] at hlog
  have hscale := mul_le_mul_of_nonneg_left h2r (div_nonneg hA h2.le)
  have heq : (1 + Real.log (1 + M)) / Real.log 2 * Real.log 2 =
      1 + Real.log (1 + M) := div_mul_cancel₀ _ h2.ne'
  rw [heq] at hscale
  have hcomp : logFactor (u k) ≤ C * Real.log (2 + ‖k‖) := by
    dsimp only [logFactor, C]
    linarith
  have heng : 0 ≤ energy a k := by dsimp only [energy]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ logEnergy a u k from mul_nonneg heng (sq_nonneg _))]
  calc
    _ ≤ energy a k * (C * Real.log (2 + ‖k‖))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) hcomp 2) heng
    _ = _ := by ring

/-- A positive shell limit obstructs convergence to zero of the old split error
majorant. For the one-prime shells the limiting lower constant is c log(2)/8. -/
theorem split_cap_obstruction_of_shell_limit {ι : Type*}
    (a : ι → ℂ) (u : ι → ℝ) (ha : Summable (fun i => ‖a i‖))
    (hu : ∀ i, 0 ≤ u i) (J : ℕ → ℝ) (hJ : Tendsto J atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hshell : Tendsto (fun j => J j * Real.log (2 * J j) * modeTail a u (J j))
      atTop (𝓝 c)) :
    ¬ Tendsto (fun L : ℝ => (Real.log L)^2 / L *
        ∑' i, ‖a i‖ * (min (u i) (L / (16 * Real.log L)))^2) atTop (𝓝 0) := by
  intro hlim
  let L (j : ℕ) := 16 * J j * Real.log (2 * J j)
  have hJ1 := hJ.eventually_ge_atTop 1
  have hlog : ∀ᶠ j in atTop, 1 ≤ Real.log (2 * J j) := by
    filter_upwards [hJ.eventually_ge_atTop (Real.exp 1)] with j hj
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [hJ.eventually_ge_atTop x, hJ1, hlog] with j hj hj1 hlj
    dsimp only [L]
    nlinarith [mul_nonneg (by linarith : 0 ≤ J j) (sub_nonneg.mpr hlj)]
  have hlo : ∀ᶠ j in atTop, c / 2 < J j * Real.log (2 * J j) * modeTail a u (J j) :=
    hshell.eventually (Ioi_mem_nhds (show c / 2 < c by linarith))
  have hhi := (hlim.comp hL).eventually_lt_const (show 0 < c / 32 by linarith)
  obtain ⟨j, hj1, hlj, hjlo, hjhi⟩ := (hJ1.and (hlog.and (hlo.and hhi))).exists
  have he := logarithmic_tail_le_split_cap a u ha hu hj1 hlj
  have hscaled : c / 32 < J j * Real.log (2 * J j) * modeTail a u (J j) / 16 := by
    linarith only [hjlo]
  exact (lt_irrefl (c / 32)) ((hscaled.trans_le he).trans hjhi)

end RiemannResearch.Analysis.FMZLogarithmicTail
