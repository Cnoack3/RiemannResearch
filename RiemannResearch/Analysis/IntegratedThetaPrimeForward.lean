import RiemannResearch.Analysis.IntegratedThetaHeatTrace
import RiemannResearch.Analysis.IntegratedThetaPrimePowerCorrection
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences

/-! # Eventual negativity of the prime rewards under RH

Only an integrated explicit formula whose normalized remainder tends to zero
is needed here. The ordinary PNT is already available. The full all-x
negativity theorem of Johnston is unnecessary for this eventual sign. -/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open IntegratedThetaHeatTrace

theorem small_trace_on_RH (hRH : RiemannHypothesis) (u : ℝ) :
    |trace 0 u| < 1/5 := by
  let M := ∑' ρ : IntegratedThetaHeatTrace.ActualZero, coeffRe ρ
  have hM : M ≤ 2*RiemannResearch.RH.ParetoHorizontalZeroBridge.ordinateInverseSquareSum := by
    have hs := RiemannResearch.RH.ParetoHorizontalZeroBridge.ordinateInverseSquareTerm_summable
    have h := coeffRe_summable.tsum_le_tsum coeffRe_le_ordinate (hs.mul_left 2)
    rw [(hs.hasSum.mul_left (2:ℝ)).tsum_eq] at h
    exact h
  have hz : |trace 0 u| ≤ 2*M := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (coeffRe_summable.hasSum.mul_left 2)
    intro ρ
    have hl := Zeta23.RH_implies_on_line hRH ρ.property
    have hd : rate 0 ρ = 0 := by simp [rate,displacement,hl]
    rw [Real.norm_eq_abs, term, hd, zero_mul, Real.exp_zero, mul_one]
    exact phase_abs_le ρ _
  have h' := ActualZeroReciprocalConstant.ordinateInverseSquareSum_le_constant
  have h'' := ActualZeroReciprocalConstant.reciprocalConstant_lt_231_div_5000
  linarith

/-- The first prime-square term alone forces a uniform lower correction for
all sufficiently large x. The proof uses only the ordinary PNT. -/
theorem eventual_primePower_correction_lower :
    ∀ᶠ x : ℝ in atTop, (1/4 : ℝ) ≤ psiReward x-reward x := by
  have hp := RiemannResearch.NumberTheory.PrimeNumberTheorem.WeakPNT''.isLittleO.bound
    (show 0 < (1/4 : ℝ) by norm_num)
  have hl : ∀ᶠ y : ℝ in atTop, (3/4 : ℝ)*y ≤ Chebyshev.psi y := by
    filter_upwards [hp,eventually_ge_atTop (0:ℝ)] with y hy hy0
    change ‖Chebyshev.psi y - y‖ ≤ (1/4 : ℝ) * ‖y‖ at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy0] at hy
    linarith [(abs_le.mp hy).1]
  obtain ⟨A,hA⟩ := eventually_atTop.1 hl
  filter_upwards [eventually_ge_atTop (max 4 (2*(max 0 A)^2))] with x hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxA : 2*(max 0 A)^2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hsx := Real.sq_sqrt hx0.le
  have hsA : A ≤ Real.sqrt (x/2) := by
    apply (le_max_right 0 A).trans
    apply Real.le_sqrt_of_sq_le
    linarith
  have hq : (2/3:ℝ)*Real.sqrt x ≤ Real.sqrt (x/2) := by
    have h₁ := Real.sq_sqrt (by linarith : 0 ≤ x/2)
    by_contra! hh
    have h₂ := mul_self_lt_mul_self (Real.sqrt_nonneg (x/2)) hh
    nlinarith only [h₁, h₂, hsx, hx0]
  let f := fun t : ℝ => Chebyshev.psi t - Chebyshev.theta t
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable
  have hpoint (t : ℝ) (ht : t ∈ Icc (x/2) x) : Real.sqrt x / 2 ≤ f t := by
    have ht0 : 0 ≤ t := le_trans (by linarith) ht.1
    have hs := Real.sqrt_le_sqrt ht.1
    have hp' := hA (Real.sqrt t) (hsA.trans hs)
    have hpp := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi ht0
    rw [show (2:ℝ)⁻¹=1/2 by norm_num, ← Real.sqrt_eq_rpow] at hpp
    dsimp [f]
    linarith [Chebyshev.psi_nonneg (t ^ (3 : ℝ)⁻¹), Chebyshev.psi_nonneg (t ^ (7 : ℝ)⁻¹)]
  have hi₁ : 0 ≤ ∫ t in (2:ℝ)..x/2, f t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => sub_nonneg.mpr (Chebyshev.theta_le_psi t))
  have hi₂ : (∫ _t in x/2..x, Real.sqrt x/2) ≤ ∫ t in x/2..x, f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hi _ _) hpoint
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 2 (x/2)) (hi (x/2) x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi₂
  have hpow : x ^ (3/2:ℝ) = x*Real.sqrt x := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [psiReward_sub_reward]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr
  rw [hpow]
  change 1/4*(x*Real.sqrt x) ≤ ∫ t in (2:ℝ)..x, f t
  nlinarith only [hi₁,hi₂,hadd]

/-- The classical remainder O(x) in the integrated psi formula becomes
O(1/√x) after normalization. -/
def IntegratedPsiSqrtRemainder : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |psiReward x-trace 0 (Real.log x)| ≤ C/Real.sqrt x

theorem eventual_reward_neg_of_RH (hF : IntegratedPsiSqrtRemainder) (hRH : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop, reward x < 0 := by
  obtain ⟨C,hC,hF⟩ := hF
  filter_upwards [eventual_primePower_correction_lower,
    eventually_ge_atTop (max 2 ((25*C+1)^2))] with x hcor hx
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hxC : (25*C+1)^2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hs := Real.le_sqrt_of_sq_le hxC
  have hdiv : C/Real.sqrt x < 1/25 := (div_lt_iff₀ (Real.sqrt_pos.mpr hx0)).mpr (by linarith)
  have hz := (le_abs_self _).trans_lt (small_trace_on_RH hRH (Real.log x))
  have he := (abs_le.mp (hF x hx₂)).2
  linarith

theorem eventual_primePassage_nonpos_of_RH (hF : IntegratedPsiSqrtRemainder)
    (hRH : RiemannHypothesis) : ∀ᶠ n : ℕ in atTop, primePassage n ≤ 0 := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (eventual_reward_neg_of_RH hF hRH)
  obtain ⟨N,hN⟩ := exists_nat_ge X
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)] with n hn hn0
  apply value_nonpos hn0
  intro j _ r _
  let k := j*(3*n^3)+n^3+r
  have hpow : n ≤ n^3 := calc
    n = 1*n := by simp
    _ ≤ n^2*n := Nat.mul_le_mul_right n (show 1 ≤ n^2 from pow_pos hn0 2)
    _ = n^3 := by ring
  have hk : N ≤ k+2 := by dsimp [k]; omega
  have hpk : (N:ℝ) ≤ primeValue k := by
    change (N:ℝ) ≤ (Nat.nth Nat.Prime k : ℝ)
    exact_mod_cast hk.trans (Nat.add_two_le_nth_prime k)
  exact (hX (primeValue k) (hN.trans hpk)).le

#print axioms eventual_primePower_correction_lower
#print axioms eventual_primePassage_nonpos_of_RH
end RiemannResearch.Analysis.IntegratedThetaPrimePassage
