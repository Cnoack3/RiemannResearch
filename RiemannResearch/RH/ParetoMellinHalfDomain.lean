import RiemannResearch.Analysis.FourierJumpL2
import RiemannResearch.RH.ParetoMellinLogFourierDomain

/-!
# The half-order multiplication domain on the actual Pareto Mellin range

The first nonzero logarithmic cell supplies a jump for every nonzero
physical vector. At that boundary the translation energy is at least
c²h for every sufficiently small h. A finite absolute first spectral
moment would give o(h), including for profiles that are only in L².
-/

noncomputable section
open MeasureTheory Set FourierTransform
open RiemannResearch.Analysis.FourierJumpMoment RiemannResearch.Analysis.MellinLogStep
namespace RiemannResearch.RH.Pareto

private theorem jump_at_cell (u : ℕ → ℂ) (j : ℕ) (hj : u (j+1) ≠ 0)
    {d : ℝ} (hd : 0 < d) (hleft : ∀ x ∈ Ioo (logBoundary j-d) (logBoundary j), logarithmicStep u x = 0) :
    ∃ a δ c : ℝ, 0 < δ ∧ 0 < c ∧
      (∀ x ∈ Ioo (a-δ) a, mellinLogProfile u x = 0) ∧
      (∀ x ∈ Ioo a (a+δ), c ≤ ‖mellinLogProfile u x‖) := by
  let a := logBoundary j
  let δ := min d (logBoundary (j+1)-a)
  have hp : 0 < δ := lt_min hd (sub_pos.mpr (logBoundary_lt_succ j))
  refine ⟨a,δ,Real.exp (-(a+δ)/2)*‖u (j+1)‖,hp,mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hj),?_,?_⟩
  · intro x hx
    have hl : x ∈ Ioo (a-d) a := ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) a) hx.1,hx.2⟩
    simp [mellinLogProfile,hleft x hl]
  · intro x hx
    have he : δ ≤ logBoundary (j+1)-a := min_le_right _ _
    have hg := logarithmicStep_eq_on_cell u j ⟨hx.1,show x < logBoundary (j+1) by linarith [hx.2]⟩
    simp only [mellinLogProfile,hg,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2])) (norm_nonneg _)

theorem log_profile_first_jump (u : ℕ → ℂ) (hzero : u 0 = 0) (hne : u ≠ 0) :
    ∃ a δ c : ℝ, 0 < δ ∧ 0 < c ∧
      (∀ x ∈ Ioo (a-δ) a, mellinLogProfile u x = 0) ∧
      (∀ x ∈ Ioo a (a+δ), c ≤ ‖mellinLogProfile u x‖) := by
  classical
  have he : ∃ n, u n ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hs := Nat.find_spec he
  cases h : Nat.find he with
  | zero => exact False.elim (hs (by simpa only [h] using hzero))
  | succ j =>
    have hj : u (j+1) ≠ 0 := by simpa only [h] using hs
    cases j with
    | zero =>
      apply jump_at_cell u 0 hj (d := 1) zero_lt_one
      intro x hx
      exact logarithmicStep_eq_zero_of_neg u (by simpa only [logBoundary_zero] using hx.2)
    | succ k =>
      have hl : u (k+1) = 0 := by
        by_contra hn
        have hh := Nat.find_min' he hn
        omega
      apply jump_at_cell u (k+1) hj (d := logBoundary (k+1)-logBoundary k)
        (sub_pos.mpr (logBoundary_lt_succ k))
      intro x hx
      have hmem : x ∈ Ioo (logBoundary k) (logBoundary (k+1)) := by
        simpa only [sub_sub_cancel] using hx
      exact (logarithmicStep_eq_on_cell u k hmem).trans hl

theorem profile_absolute_first_moment_obstruction (u : ℕ → ℂ) (hzero : u 0 = 0)
    (hu : MemLp (mellinLogProfile u) 2)
    (hm : Integrable (fun t : ℝ => |t| *‖(𝓕 (hu.toLp _) : FrequencyL2) t‖^2)) : u = 0 := by
  by_contra hn
  obtain ⟨a,δ,c,hd,hc,hl,hr⟩ := log_profile_first_jump u hzero hn
  exact not_integrable_l2_moment_of_jump (mellinLogProfile u) hu hd hc hl hr hm

theorem eq_zero_of_paretoMellin_absolute_first_moment (f : ThresholdHilbert)
    (hm : Integrable (fun t : ℝ => |t| *‖paretoMellinLogFourier f t‖^2)) : f = 0 := by
  have hc := profile_absolute_first_moment_obstruction (fun n => (hilbertSequence f n : ℂ))
    (by simp) (paretoMellinLogComplexProfile_memLp f) hm
  apply hilbertSequence_injective
  rw [show hilbertSequence (0 : ThresholdHilbert) = 0 from map_zero hilbertSequenceLinear]
  funext n
  exact Complex.ofReal_eq_zero.mp (congrFun hc n)

/-- Zero is the only Pareto Fourier vector in the square-root frequency
multiplication domain. This also covers the form-domain endpoint. -/
theorem eq_zero_of_paretoMellin_half_frequency_memLp (f : ThresholdHilbert)
    (hm : MemLp (fun t : ℝ => (Real.sqrt |t| : ℂ)*paretoMellinLogFourier f t) 2) : f = 0 := by
  apply eq_zero_of_paretoMellin_absolute_first_moment
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  simpa only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (abs_nonneg _)] using h

end RiemannResearch.RH.Pareto
