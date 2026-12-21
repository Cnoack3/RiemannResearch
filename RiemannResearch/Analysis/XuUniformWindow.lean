import RiemannResearch.Analysis.XuWindowFourier
import RiemannResearch.Analysis.XuWindowError
import RiemannResearch.Analysis.XuLocalResidual
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Uniformity in a dyadic block for the prime-power witness

Xu, arXiv:2611.34546v1, Lemma 3.1. To use the paper's convention at
height U, set H = U / (2π). Only the gamma main term loses a logarithm.
-/

noncomputable section
open MeasureTheory Zeta23 Filter
open scoped Real
namespace RiemannResearch.Analysis.Xu
open LocalFormula

def errorConstant (K ψ : ℝ) := 2 + K * (3 + 4 * π + 2 * π / ψ)

theorem uniform_profile {K ψ H γ : ℝ} (hk : 0 ≤ K) (hp : 0 < ψ) (hp' : ψ ≤ 1)
    (hH : 1 < H) (hL : 2 * π ≤ ψ * Real.log H) (hl : H ≤ γ) (hu : γ ≤ 4 * π * H) :
    errProf K ψ H γ ≤ errorConstant K ψ / H := by
  have h0 := Real.log_pos hH
  have hH0 : 0 < H := by linarith
  have hγ : 0 < γ := hH0.trans_le hl
  let a := 2 * π / (ψ * Real.log H)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < ψ * Real.log H)).mpr hL
  have has : a ^ 2 ≤ a := by nlinarith
  have h1 : a ^ 2 ≤ 1 := has.trans ha'
  have hexp : Real.exp (ψ * Real.log H / 2) ≤ H := by
    conv_rhs => rw [← Real.exp_log hH0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmax : H ≤ max 1 (γ / a) := by
    refine le_max_of_le_right (hl.trans ?_)
    exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hγ.le ha')
  have hmax' : 0 < max 1 (γ / a) := hH0.trans_le hmax
  have hfirst : Real.exp (ψ * Real.log H / 2) / max 1 (γ / a) ^ 2 ≤ 1 / H := by
    rw [div_le_div_iff₀ (by positivity) hH0, one_mul]
    exact (mul_le_mul_of_nonneg_right hexp hH0.le).trans
      (by simpa only [sq] using pow_le_pow_left₀ hH0.le hmax 2)
  have hsecond : a / γ ^ 2 ≤ 1 / H := by
    rw [div_le_div_iff₀ (by positivity) hH0, one_mul]
    exact (mul_le_of_le_one_left hH0.le ha').trans (by nlinarith)
  have hlog : Real.log (1 + γ) ≤ 4 * π + Real.log H := by
    have h := Real.log_le_log (by positivity : 0 < 1 + γ)
      (show 1 + γ ≤ (1 + 4 * π) * H by linarith)
    rw [Real.log_mul (by positivity) hH0.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 4 * π)]
  have he : Real.log (1 + ψ * Real.log H / (2 * π)) ≤ 1 / a := by
    have h := Real.log_le_sub_one_of_pos
      (by positivity : 0 < 1 + ψ * Real.log H / (2 * π))
    rw [show 1 / a = ψ * Real.log H / (2 * π) by unfold a; field_simp]
    linarith
  have hlog' : a ^ 2 * Real.log H ≤ 2 * π / ψ := by
    refine (mul_le_mul_of_nonneg_right has h0.le).trans_eq ?_
    unfold a
    field_simp
  have hthird : a ^ 2 * (1 + Real.log (1 + γ) + Real.log (1 + ψ * Real.log H / (2 * π))) /
      γ ≤ (2 + 4 * π + 2 * π / ψ) / H := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hH0 hl)
    apply div_le_div_of_nonneg_right _ hγ.le
    have hd : a ^ 2 * (1 / a) = a := by field_simp
    linarith only [hlog', hd, ha', h1, mul_le_mul_of_nonneg_right h1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hlog (sq_nonneg a), mul_le_mul_of_nonneg_left he (sq_nonneg a)]
  unfold errProf
  rw [abs_of_pos hγ]
  refine (add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (add_le_add hsecond hthird) hk)).trans_eq ?_
  unfold errorConstant
  ring

theorem log_band {H γ : ℝ} (hH : 1 < H) (hl : 2 * π * H ≤ γ) (hu : γ ≤ 4 * π * H) :
    |lambdaGamma H γ - 1| ≤ Real.log 2 / Real.log H := by
  have hH0 : 0 < H := by linarith
  have hlo : H ≤ γ / (2 * π) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hhi : γ / (2 * π) ≤ 2 * H := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := Real.log_le_log (hH0.trans_le hlo) hhi
  rw [Real.log_mul (by norm_num) hH0.ne'] at h
  unfold lambdaGamma
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div (Real.log_pos hH)).mpr
    (Real.log_le_log hH0 hlo))), sub_le_iff_le_add, div_le_iff₀ (Real.log_pos hH)]
  rw [add_mul, div_mul_cancel₀ _ (Real.log_pos hH).ne', one_mul]
  exact h

/-- Explicit error, uniform in both the zero and its order. -/
theorem witness_comparison (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Window, ∀ {ψ H : ℝ}, 0 < ψ → ψ ≤ 1 →
    1 < H → 2 * π ≤ ψ * Real.log H → ∀ ρ : zetaZeroConfig.carrier,
    2 * π * H ≤ (ρ : ℂ).im → (ρ : ℂ).im ≤ 4 * π * H →
    |2 * ((primeWitness g ψ H ρ).re - (localWitness g ψ H ρ).re)| ≤
      (Real.pi * g.bvNorm) ^ 2 * (errorConstant K ψ / H) +
        (Real.log 2 / Real.log H) * |(Gmat (single g) ψ 0 0).re| := by
  obtain ⟨K, hk, he⟩ := Mfull_err hRH
  refine ⟨K, hk, ?_⟩
  intro g ψ H hp hp' hH hL ρ hl hu
  have hg : H ≤ (ρ : ℂ).im := by nlinarith [Real.pi_gt_three]
  have hγ : 2 ≤ |(ρ : ℂ).im| :=
    le_trans (by nlinarith [Real.pi_gt_three]) (le_abs_self _)
  have h := (Complex.abs_re_le_norm _).trans (he (single g) 0 0 hp hH ρ hγ)
  change _ ≤ (π * g.bvNorm) * (π * g.bvNorm) * errProf K ψ H (ρ : ℂ).im at h
  rw [local_difference]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sq]
    exact h.trans (mul_le_mul_of_nonneg_left (uniform_profile hk hp hp' hH hL hg hu)
      (mul_self_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (log_band hH hl hu) (abs_nonneg _)

/-- In the paper's notation U = 2πH. This is the O(1/log H) estimate
with a single constant for all zeros in [U, 2U]. -/
theorem xu_local_uniform (hRH : RiemannHypothesis) {g : Window}
    (hg : (∫ z, g.g z) = 1) {ψ : ℝ} (hp : 0 < ψ) (hp' : ψ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℝ in atTop, ∀ ρ : zetaZeroConfig.carrier,
      2 * π * H ≤ (ρ : ℂ).im → (ρ : ℂ).im ≤ 4 * π * H →
      (primeWitness g ψ H ρ).re ≤ 1 - (zeroMult ρ : ℝ) / 2 + C / Real.log H := by
  obtain ⟨K, hk, he⟩ := witness_comparison hRH
  have hK : 0 ≤ errorConstant K ψ := by unfold errorConstant; positivity
  let A := (π * g.bvNorm) ^ 2
  let B := |(Gmat (single g) ψ 0 0).re|
  refine ⟨(A * errorConstant K ψ + Real.log 2 * B) / 2, ?_, ?_⟩
  · unfold A B
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * π / ψ))] with H hH hL
  have hL' : 2 * π ≤ ψ * Real.log H := by
    rw [mul_comm ψ]
    exact (div_le_iff₀ hp).mp hL
  intro ρ hl hu
  have hx := (le_abs_self _).trans (he g hp hp' hH hL' ρ hl hu)
  have hy := local_at_zero hg hp hH ρ
  have ha : errorConstant K ψ / H ≤ errorConstant K ψ / Real.log H :=
    div_le_div_of_nonneg_left hK (Real.log_pos hH)
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < H by linarith)])
  have hm := mul_le_mul_of_nonneg_left ha (sq_nonneg (π * g.bvNorm))
  have hz := hx.trans (add_le_add_left hm _)
  have hid : A * (errorConstant K ψ / Real.log H) + Real.log 2 / Real.log H * B =
      2 * ((A * errorConstant K ψ + Real.log 2 * B) / 2 / Real.log H) := by ring
  change 2 * ((primeWitness g ψ H ρ).re - (localWitness g ψ H ρ).re) ≤
    A * (errorConstant K ψ / Real.log H) + Real.log 2 / Real.log H * B at hz
  rw [hid] at hz
  linarith only [hz, hy]

/--
info: 'RiemannResearch.Analysis.Xu.uniform_profile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_profile

/--
info: 'RiemannResearch.Analysis.Xu.witness_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_comparison

/--
info: 'RiemannResearch.Analysis.Xu.xu_local_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xu_local_uniform

end RiemannResearch.Analysis.Xu
