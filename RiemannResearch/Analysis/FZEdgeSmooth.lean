import RiemannResearch.Analysis.FZEdgeContour
import RiemannResearch.Analysis.FZEdgeProfile
import RiemannResearch.Analysis.FZCappedPacket
import Mathlib.Tactic

/-!
# Vanishing edge mass for each fixed smoothing width

For any fixed nonnegative B we include frequencies up to log T + B.
The width d is kept fixed while the frequency band is chosen.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

private theorem large_log_budget :
    ∀ᶠ T : ℝ in atTop, 20 * Real.log T ^ 2 ≤ T := by
  have h : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/20),
    eventually_gt_atTop (0:ℝ)] with T he ht
  linarith only [(div_le_iff₀ ht).mp he]

theorem edge_parameters {B η : ℝ} (hb : 0 ≤ B) (he : 0 < η) (he' : η ≤ 1 / 2) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ 1 + B / Real.log T ≤ 2 ∧
      ∀ x ∈ Icc (1 - η) (1 + B / Real.log T),
        Real.log T / 2 ≤ x * Real.log T ∧ Real.exp (x * Real.log T) ≤ Real.exp B * T ∧
        Real.log T * (1 - 2 * η) + 1 < x * Real.log T ∧
        x * Real.log T + 1 ≤ Real.log T * (1 + η) ∧
        2 * (x * Real.log T) * (1 + 2 * (x * Real.log T)) ≤ T := by
  filter_upwards [large_log_budget,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (B+2),
    Real.tendsto_log_atTop.eventually_ge_atTop ((B+2)/η)] with T ht hT hl hL
  have hv := Real.log_pos hT
  have hd := (div_le_iff₀ he).mp hL
  have hle : 1+B/Real.log T ≤ 2 := by
    linarith [(div_le_one hv).mpr (by linarith : B ≤ Real.log T)]
  refine ⟨hT,hle,?_⟩
  intro x hx
  have hx₀ : Real.log T/2 ≤ x*Real.log T := by
    linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ x by linarith [hx.1]) hv.le]
  have hx₁ := mul_le_mul_of_nonneg_right hx.2 hv.le
  rw [add_mul,div_mul_cancel₀ _ hv.ne',one_mul] at hx₁
  have hx₂ := mul_le_mul_of_nonneg_right hx.1 hv.le
  refine ⟨hx₀,?_,by linarith,by linarith,?_⟩
  · have h := Real.exp_le_exp.mpr hx₁
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans hT),mul_comm T (Real.exp B)] at h
    exact h
  · apply le_trans _ ht
    have h := mul_le_mul (show 2*(x*Real.log T) ≤ 4*Real.log T by linarith)
      (show 1+2*(x*Real.log T) ≤ 5*Real.log T by linarith)
      (by linarith) (by positivity)
    linarith only [h]

theorem smooth_edge (hRH : RiemannHypothesis) {d B ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ T : ℝ in atTop,
      (∫ x in c..1 + B / Real.log T, ‖trimmedWave T (d * T) (x * Real.log T)‖ ^ 2) ≤
      ε * (T * Real.log T) := by
  obtain ⟨C,hC,hc⟩ := trimmedWave_bound hRH hd hd' (Real.one_le_exp_iff.mpr hb)
  let η := min (1/4) (ε/(12*C*Real.pi))
  let c := 1-η
  let l := 1-2*η
  let r := 1+η
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := min_le_left _ _
  have hl : 0 ≤ l := by unfold l; linarith
  have hr : 0 ≤ r := by unfold r; linarith
  have hlr : l ≤ r := by unfold l r; linarith
  have hlim : Tendsto (fun T => C*(Real.pi*(r*(primeLogCDF T r - primeLogCDF T l)) +
      2 / Real.log T)) atTop (𝓝 (C*(Real.pi*(r*(r-l))))) := by
    have h := ((((primeLogCDF_limit hr).sub (primeLogCDF_limit hl)).const_mul r).const_mul
      Real.pi).add (Real.tendsto_log_atTop.const_div_atTop 2)
    rw [add_zero] at h
    exact h.const_mul C
  have hs : C*(Real.pi*(r*(r-l))) < ε := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 12*C*Real.pi)).mp
      (show η ≤ ε/(12*C*Real.pi) from min_le_right _ _)
    have h' : r*(r-l) ≤ 6*η := by unfold l r; nlinarith
    linarith only [h,he,mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ C*Real.pi)]
  have hc₀ : 0 < c := by unfold c; linarith
  have hc₁ : c < 1 := sub_lt_self 1 hη
  refine ⟨c,hc₀,hc₁,?_⟩
  filter_upwards [hc,edge_parameters hb hη (by linarith),hlim.eventually_le_const hs]
    with T hT heT hT'
  obtain ⟨ht,hb',hp⟩ := heT
  have ht' := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  let b := 1+B/Real.log T
  have hcb : c ≤ b := hc₁.le.trans (le_add_of_nonneg_right (by positivity))
  let g := fun x => edgeProfile T l r (x*Real.log T)
  have hcL : Continuous (fun x : ℝ => x*Real.log T) := continuous_id.mul continuous_const
  have hi : IntervalIntegrable g volume c b :=
    ((profile_cont T l r).comp hcL).intervalIntegrable _ _
  have hi' : Continuous (fun x => ‖trimmedWave T (d*T) (x*Real.log T)‖^2) :=
    ((trimmedWave_cont T (d*T) (mul_pos hd ht')
      (mul_le_of_le_one_left ht'.le hd')).comp hcL).norm.pow 2
  have hu : (∫ x in c..b, ‖trimmedWave T (d*T) (x*Real.log T)‖^2) ≤
      ∫ x in c..b, C*(T^2*g x+T) := by
    refine intervalIntegral.integral_mono_on hcb (hi'.intervalIntegrable _ _)
      (((hi.const_mul _).add intervalIntegrable_const).const_mul _) ?_
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp x hx
    exact hT l r _ h₁ h₂ h₃ h₄ h₅
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hi.const_mul (T^2)) intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hu
  have hg : (∫ x in c..b, g x) ≤ Real.pi * Real.log T / T *
      (r*(primeLogCDF T r - primeLogCDF T l)) := profile_integral ht hlr c b
  have hw : b-c ≤ 2 := by unfold b; linarith
  apply hu.trans
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hg (sq_nonneg T))
      (mul_le_mul_of_nonneg_right hw ht'.le)) hC.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hT' (mul_pos ht' hL).le)
  apply le_of_eq
  field_simp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.smooth_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smooth_edge

end RiemannResearch.Analysis.AnnularPairs
