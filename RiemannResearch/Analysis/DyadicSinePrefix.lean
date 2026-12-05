import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ReflectedFejerMultiplicity

/-!
# Dyadic sine correlations and a fixed reflected pair

The physical sampling measure and the reference determinant are those of
Arias de Reyna and Rodgers, Theorem 2(i), https://arxiv.org/abs/2311.13441.
The signed remainder records a discrepancy. Its convergence for all tests is
an open arithmetic input. The local deletion and prefix bounds below do not
assume such convergence.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight
open MontgomeryPositiveGap ActualZeroCollisionCertificate ActualZeroOrdinate

/-- The discrepancy of the ordered, multiplicity-retaining factorial statistic. -/
def sineRemainder {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) : ℝ → ℝ :=
  fun T => (∫ t, physicalTest f T t ∂heightMeasure T) - sineIntegral f

theorem dyadic_factorial_eq_sine_add_remainder {k : ℕ}
    (f : (Fin (k + 1) → ℝ) → ℝ) (T : ℝ) :
    (∫ t, physicalTest f T t ∂heightMeasure T) = sineIntegral f + sineRemainder f T := by
  unfold sineRemainder
  ring

theorem conditionI_iff_sineRemainder_tendsto_zero : ConditionI ↔
    ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ), Continuous f → HasCompactSupport f →
      Tendsto (sineRemainder f) atTop (𝓝 0) := by
  constructor
  · intro h k f hc hs
    change Tendsto (fun T : ℝ => (∫ t, physicalTest f T t ∂heightMeasure T) - sineIntegral f)
      atTop (𝓝 0)
    rw [← sub_self (sineIntegral f)]
    exact (h k f hc hs).sub tendsto_const_nhds
  · intro h k f hc hs
    simpa [sineRemainder] using (h k f hc hs).add_const (sineIntegral f)

/-- Physical and unfolded coordinates are inverse at positive scale. -/
theorem unfold_physical_coordinate {T : ℝ} (hT : 1 < T) (t x : ℝ) :
    unfoldingScale T * ((t + x / unfoldingScale T) - t) = x := by
  have hp : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  field_simp [hp.ne']
  ring

private theorem unfolded_lt_left {B R T t γ : ℝ} (hγ : γ ≤ B)
    (hscale : Real.exp (2 * Real.pi) ≤ T) (hfar : B + max R 0 + 1 ≤ T)
    (ht : T ≤ t) : unfoldingScale T * (γ - t) < -R := by
  have hl := Real.log_le_log (Real.exp_pos (2 * Real.pi)) hscale
  rw [Real.log_exp] at hl
  have hL : 1 ≤ unfoldingScale T := by
    change 1 ≤ Real.log T / (2 * Real.pi)
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hl)
  have hd : γ - t ≤ 0 := by linarith [le_max_right R 0]
  calc
    unfoldingScale T * (γ - t) ≤ 1 * (γ - t) := mul_le_mul_of_nonpos_right hL hd
    _ < -R := by linarith [le_max_left R 0]

/-- For any fixed lower-ordinate cutoff, deleting every tuple touching that
prefix eventually changes no compact factorial test at any dyadic center. -/
theorem eventually_physicalTest_eq_above {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hs : HasCompactSupport f) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2*T), physicalTest f T t =
      ∑' e : Fin (k + 1) ↪ ℤ, if ∀ i, B < signedOrdinate (e i)
        then f (fun i => scaledPosition T t (e i)) else 0 := by
  classical
  have hc : IsCompact (tsupport f) := hs
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (Real.exp (2 * Real.pi)),
    eventually_ge_atTop (B + max R 0 + 1)] with T hL hT
  intro t ht
  unfold physicalTest
  apply tsum_congr
  intro e
  split_ifs with ha
  · rfl
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    by_contra hne
    let x := fun j => scaledPosition T t (e j)
    have hx : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hne)
    have hb : |x i| ≤ R := (show |x i| ≤ ‖x‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans (hR x hx)
    have hl : x i < -R := unfolded_lt_left hi hL hT ht.1
    linarith [(abs_le.mp hb).1]

/-- Uniform local escape and persistence of the same positive off-line zero
in the unnormalized full-prefix collision count. -/
theorem reflected_pair_local_escape_and_prefix {ρ : ℂ} {H : ℝ} (hρ : ρ ∈ cutoff H)
    (hoff : ρ.re ≠ 1 / 2) (R : ℝ) :
    ∀ᶠ T : ℝ in atTop, 2 * (zeroMult ρ)^2 ≤ distinctZeroCollision T ∧
      ∀ t ∈ Icc T (2*T),
        unfoldingScale T * (ρ.im - t) < -R ∧
        unfoldingScale T * ((reflect ρ).im - t) < -R := by
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (Real.exp (2 * Real.pi)),
    eventually_ge_atTop (ρ.im + max R 0 + 1)] with T hH hL hT
  obtain ⟨hz, hi, hr⟩ := mem_cutoff.mp hρ
  refine ⟨two_mul_mult_sq_le_distinctZeroCollision (mem_cutoff.mpr ⟨hz,hi,hr.trans hH⟩) hoff, ?_⟩
  intro t ht
  have hl := unfolded_lt_left (le_refl ρ.im) hL hT ht.1
  exact ⟨hl, by simpa only [reflect_im] using hl⟩

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.conditionI_iff_sineRemainder_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditionI_iff_sineRemainder_tendsto_zero

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.eventually_physicalTest_eq_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_physicalTest_eq_above

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.reflected_pair_local_escape_and_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_pair_local_escape_and_prefix

end RiemannResearch.Analysis.AriasRodgersHeight
