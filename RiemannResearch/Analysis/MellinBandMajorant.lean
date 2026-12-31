import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinBandQuadratic
import RiemannResearch.Analysis.MellinBandTrace
import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.XiPoissonJoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prime polynomial majorizing the high crowd events

The quadratic cutoff dominates the normalized Cauchy load at every
ordinate. Its trace estimate, used with L = log T / (4 n), produces a
polynomial short enough for the 2n-th moment bound at the same height.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PrimeMoment MontgomeryPositiveGap PoissonWindow

private lemma short_length {T L : ℝ} {n : ℕ} (ht : 0 < T)
    (h : 4 * n + 4 * Real.log 52 ≤ Real.log T) (he : 4 * (n : ℝ) * L = Real.log T) :
    52 * (cutoff L : ℝ) ^ n ≤ T := by
  have hx : (cutoff L : ℝ) ≤ Real.exp (3 * L) := Nat.floor_le (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx n)
    (by norm_num : (0 : ℝ) ≤ 52)).trans
  rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 52), ← Real.exp_add,
    ← Real.le_log_iff_exp_le ht]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma upper_log {T t L : ℝ} {n : ℕ} (ht : 2 ≤ T) (hm : t ∈ Ioo T (2 * T))
    (hL : 1 ≤ L) (he : 4 * (n : ℝ) * L = Real.log T) :
    Real.log t / L ≤ 8 * n ∧ Real.log t / L ^ 2 ≤ 8 * n := by
  have hT : 0 < T := by linarith
  have hlog := Real.log_le_log (hT.trans hm.1) hm.2.le
  rw [Real.log_mul (by norm_num) hT.ne'] at hlog
  have hu : Real.log t / L ≤ 8 * n := by
    rw [div_le_iff₀ (by linarith : 0 < L)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  exact ⟨hu, (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith [hm.1]))
    (by linarith) (by nlinarith : L ≤ L ^ 2)).trans hu⟩

private lemma lower_statistic (rh : RiemannHypothesis) {L T : ℝ}
    (hL : 0 < L) (hU : L ≤ unfoldingScale T) (t : ℝ) :
    1 / 4 * rodgersLoad T t ≤ statisticAt quadProfile L t := by
  have hs := summable_poisson_band rh hL t
  have hp (z : ℝ) : 0 ≤ quadProfile z :=
    le_trans (by positivity) (quad_profile_bounds z).1
  have hs' : Summable (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * quadProfile (L * (ρ.val.im - t))) := by
    apply Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hp _)) _
      (hs.mul_left 5)
    intro ρ
    rw [mul_left_comm (5 : ℝ), ← mul_div_assoc (5 : ℝ), mul_one]
    exact mul_le_mul_of_nonneg_left (quad_profile_bounds _).2 (by positivity)
  change 1 / 4 * loadAt (unfoldingScale T) t ≤ _
  rw [loadAt, ← tsum_mul_left, statisticAt]
  apply ((summable_poisson_band rh (hL.trans_le hU) t).mul_left (1 / 4)).tsum_le_tsum _ hs'
  intro ρ
  rw [mul_left_comm (1 / 4 : ℝ), ← mul_div_assoc (1 / 4 : ℝ), mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (quad_profile_bounds _).1
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [mul_pow, mul_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hL.le hU 2) (sq_nonneg _)) _

private lemma scale_phase_mass {N : ℕ} (a : Fin N → ℂ) {B : ℝ} (hb : 1 ≤ B)
    (ha : (∑ j, ‖a j‖ ^ 2) ≤ B) : (∑ j, ‖2 * a j‖ ^ 2) ≤ 40 * B := by
  simp only [norm_mul, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
  linarith

private lemma scale_phase_norm {N : ℕ} (p : Fin N → ℕ) (a : Fin N → ℂ) (t : ℝ) :
    ‖∑ j, (2 * a j) * dirichletPhase t (p j)‖ = 2 * ‖phaseSum p a t‖ := by
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul, Complex.norm_ofNat, phaseSum]

private lemma phase_comparison {R S v u n B : ℝ} {w : ℂ}
    (hn : 2 ≤ n) (hb : 1 ≤ B) (hr : 1 / 4 * R ≤ S) (hv : v ≤ 8 * n) (hu : u ≤ 8 * n)
    (h : |2 * S - v + w.re| ≤ B * (1 + u)) :
    R ≤ 40 * B * n + 2 * ‖w‖ := by
  have hs := (abs_le.mp h).2
  have h₁ : B * (1 + u) ≤ B * (9 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h₂ : n ≤ B * n := le_mul_of_one_le_left (by linarith) hb
  linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]

theorem crowd_majorant (rh : RiemannHypothesis) (he : TraceEstimate quadProfile) :
    UniformMajorant := by
  obtain ⟨B,hb,he⟩ := he
  refine ⟨40 * B, by linarith, ?_⟩
  intro n hn T ht h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < T := by linarith
  let L := Real.log T / (4 * n)
  have heq : 4 * (n : ℝ) * L = Real.log T :=
    mul_div_cancel₀ _ (by positivity : 4 * (n : ℝ) ≠ 0)
  have hL : 1 ≤ L := by
    unfold L
    rw [le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 52)]
  have hL0 : 0 < L := by linarith
  have hU : L ≤ unfoldingScale T :=
    div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity)
      (by linarith [Real.pi_lt_four])
  have hT : Real.exp L ≤ T := by
    rw [← Real.le_log_iff_exp_le ht0]
    nlinarith
  obtain ⟨N,p,a,hp,hi,hx,hm,ha⟩ := he L hL
  refine ⟨N,cutoff L,p,fun j => 2 * a j,hp,hi,hx,short_length ht0 h heq,
    scale_phase_mass a hb hm,?_⟩
  have hmem : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  filter_upwards [hmem] with t htm
  rw [scale_phase_norm]
  obtain ⟨h₁,h₂⟩ := upper_log ht htm hL heq
  exact phase_comparison hn' hb (lower_statistic rh hL0 hU t) h₁ h₂
    (ha t (hT.trans htm.1.le))

end RiemannResearch.Analysis.UnitProbe.MellinSampling
end
