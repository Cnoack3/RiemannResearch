import RiemannResearch.Analysis.GapBlockEquicontinuity

/-! # Asymptotic equicontinuity after integer rounding

Rounding makes the frequency test discontinuous at the mesh boundaries.
Two uniform error terms suffice to transfer the eventual modulus from
the unrounded characteristic function.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapBlockEquicontinuity
open ActualInfinitePrimeTorus ActualZeroOrdinate

def rounded (p : Nat.Primes) {d : ℕ} (T : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  validBlockTransform T (roundedBlockFrequencies p T ξ)

def roundError (p : Nat.Primes) (d : ℕ) (T : ℝ) : ℝ :=
  (d : ℝ) * (Real.log (p : ℕ) / 2) * T / ((Ncount 0 T - d : ℕ) : ℝ)

theorem roundError_tendsto_zero (p : Nat.Primes) (d : ℕ) :
    Tendsto (roundError p d) atTop (𝓝 0) := by
  have hv := validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hh := (tendsto_height_div_zero_count.div hv one_ne_zero).const_mul
    ((d : ℝ) * (Real.log (p : ℕ) / 2))
  simp only [zero_div,mul_zero] at hh
  apply hh.congr'
  filter_upwards [valid_eventually (fun _ => d) hv, eventually_count_pos] with T hJ hN
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj : ((Ncount 0 T - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  dsimp only [Pi.div_apply, validFraction, roundError]
  field_simp [hn,hj] <;> ring

theorem eventually_rounded_modulus (p : Nat.Primes) (d : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ η : Fin d → ℝ,
      dist (rounded p T ξ) (rounded p T η)
        ≤ 2 * roundError p d T + 2 * (d : ℝ) * dist ξ η := by
  have hv := validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (0 : ℝ), valid_eventually (fun _ => d) hv,
    eventually_unfolded_lipschitz d] with T ht hJ hLip
  have hh (v : Fin d → ℝ) : dist (rounded p T v) (unfolded T v) ≤ roundError p d T := by
    rw [dist_eq_norm]
    exact rounded_validBlockTransform_error ht (by omega) p v
  intro ξ η
  have h1 := hh ξ
  have h2 := hh η
  rw [dist_comm] at h2
  have h3 := hLip ξ η
  have h4 := dist_triangle (rounded p T ξ) (unfolded T ξ) (rounded p T η)
  have h5 := dist_triangle (unfolded T ξ) (unfolded T η) (rounded p T η)
  linarith

theorem rounded_asymptotically_equicontinuous (p : Nat.Primes) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ ξ η : Fin d → ℝ,
      dist ξ η < δ → dist (rounded p T ξ) (rounded p T η) < ε := by
  let K : ℝ := 2 * (d : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK1 : 0 < K+1 := by linarith
  have he : 0 < ε / 3 := by linarith
  refine ⟨(ε/3)/(K+1), div_pos he hK1, ?_⟩
  filter_upwards [eventually_rounded_modulus p d, (roundError_tendsto_zero p d).eventually_lt_const he]
    with T hT hr
  intro ξ η hxy
  have hxy' := (lt_div_iff₀ hK1).mp hxy
  have hd : 0 ≤ dist ξ η := dist_nonneg
  have hz : K * dist ξ η < ε/3 := by nlinarith
  have hm : dist (rounded p T ξ) (rounded p T η) ≤ 2 * roundError p d T + K * dist ξ η :=
    hT ξ η
  linarith

end RiemannResearch.Analysis.GapBlockEquicontinuity
