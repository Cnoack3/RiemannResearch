import RiemannResearch.Analysis.RunWindowMedian
import RiemannResearch.Analysis.RunPrimeEdge
import RiemannResearch.Analysis.PrimeMellinExteriorEnergy
import RiemannResearch.Analysis.PrimeMellinWindowGrowthLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the prime windows and moving Mellin detectors

Source: user-provided argument, Prime Windows and Fixed Zeros, §§1, 5–6.
The common limit is independent of the prime threshold and of the
Mellin schedule subject to their respective limit conditions.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy
open ActualZeroOrdinate PrimePhasePassage.SharedArray PrimeRuns

theorem three_loglog_ratio {L : ℝ} (h : 0 < L) :
    4 * (Real.cosh (3*Real.log L)-1)^2 / L^6 = (1-1/L^3)^4 := by
  have he : Real.exp (3*Real.log L) = L^3 := by
    simpa using (Real.exp_nat_mul (Real.log L) 3).trans (congrArg (· ^ 3) (Real.exp_log h))
  rw [Real.cosh_eq,Real.exp_neg,he]
  field_simp
  ring

theorem three_loglog_ratio_limit :
    Tendsto (fun T => 4 * (Real.cosh (3*Real.log (Real.log T))-1)^2 / (Real.log T)^6)
      atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp Real.tendsto_log_atTop))).pow 4
  rw [sub_zero,one_pow] at ht
  apply ht.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
  exact (three_loglog_ratio hT).symm

/-- A fixed strict margin below one on any cofinal subsequence suffices. -/
theorem rh_of_energy_margin {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {T R : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hR : ∀ᶠ n in atTop, 0 < R n)
    {c : ℝ} (hc : c < 1)
    (h : ∃ᶠ n in atTop, windowEnergy (prefixHeights (T n)) (jumpExcess A (Real.log (T n)))
      (R n) / (Real.log (T n)) ^ 6 ≤ c) : RiemannHypothesis := by
  apply (three_loglog_energy_iff_RH hA hb hT).mp
  have hg := (three_loglog_ratio_limit.comp hT).eventually (Ioi_mem_nhds hc)
  apply (h.and_eventually (hR.and (hg.and
    ((Real.tendsto_log_atTop.comp hT).eventually_gt_atTop 0)))).mono
  rintro n ⟨he,hr,hl,hp⟩
  exact ⟨R n,hr,(div_lt_div_iff_of_pos_right (pow_pos hp 6)).mp (he.trans_lt hl)⟩

theorem rh_of_energy_little_o {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {T R : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hR : ∀ᶠ n in atTop, 0 < R n)
    (h : Tendsto (fun n => windowEnergy (prefixHeights (T n)) (jumpExcess A (Real.log (T n)))
      (R n) / (Real.log (T n)) ^ 6) atTop (𝓝 0)) : RiemannHypothesis :=
  rh_of_energy_margin hA hb hT hR (by norm_num : (1:ℝ)/2 < 1)
    (h.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).frequently

theorem sup_eq_prime_exponent :
    (⨆ T : ℝ, maxDisplacement T) = primeTailExponent := by
  rw [primeTailExponent_eq]
  apply le_antisymm
  · apply ciSup_le
    intro T
    rcases (maxDisplacement_spec T).2.2 with h|⟨z,hz,he⟩
    · exact h.trans_le maximalDisplacement_nonneg
    · exact he.symm.trans_le (displacement_le_maximal hz)
  · apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,z,hz,rfl⟩)
    · exact (maxDisplacement_spec 0).1.trans (le_ciSup maxDisplacement_bdd 0)
    · exact ((maxDisplacement_spec T).2.1 z hz).trans (le_ciSup maxDisplacement_bdd T)

theorem common_window_limit {a : ℕ → ℝ≥0∞} (ha : ∀ᶠ M in atTop, IsWindowMedian M (a M))
    {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) {T R u : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hR : ∀ᶠ i in atTop, 0 < R i) (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => Real.log (1 + (Ncount 0 (T i) : ℝ) ^ 2) / (2 * u i)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (ENNReal.ofReal primeTailExponent)) ∧
      Tendsto (fun i => energyLogRate A (T i) (R i) (u i)) atTop (𝓝 primeTailExponent) := by
  constructor
  · rw [primeTailExponent_eq]; exact windowMedian_tendsto ha
  · rw [← sup_eq_prime_exponent]; exact energyLogRate_tendsto hA hb hT hR hu hc

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
