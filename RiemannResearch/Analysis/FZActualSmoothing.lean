import RiemannResearch.Analysis.FZKernelSum
import RiemannResearch.Analysis.FZSmoothedStep
import RiemannResearch.Analysis.FZWeakProduct
import Mathlib.Tactic

/-!
# Unconditional smoothing at a prescribed positive scale

This supplies the SmoothMajorant in RH/FZEndpointEstimates.md §3 for every
positive tilt. The kernel is a finite product, so no Schwartz kernel or
complex extension of a pointwise Fourier series is needed. The remaining
LocalMass estimate is isolated explicitly in the corollaries.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem smoothing_band {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ Real.log T ≤ H*n ∧
      2 * π * α * (3*n) ≤ Real.log T / 4 ∧
      6 * n * (2*π*α) ≤ c*Real.log T := by
  let p := 2*π*α
  have hp : 0 < p := by unfold p; positivity
  let R := 1 + 12*p + 6*p/c
  have hR : 0 < R := by unfold R; positivity
  have h1 : 12*p ≤ R := by unfold R; linarith [(by positivity : 0 < 6*p/c)]
  have h2 : 6*p ≤ c*R := by
    rw [mul_comm c,← div_le_iff₀ hc]
    unfold R
    linarith
  refine ⟨2*R,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop R)] with T hT
  let n := ⌊Real.log T / R⌋₊
  have hq : 1 ≤ Real.log T/R := (one_le_div hR).mpr hT
  have hn : 0 < n := Nat.floor_pos.mpr hq
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlo : n * R ≤ Real.log T :=
    (le_div_iff₀ hR).mp (Nat.floor_le (zero_le_one.trans hq))
  have hhi : Real.log T < ((n:ℝ)+1) * R :=
    (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
  refine ⟨n,hn,?_,?_,?_⟩
  · nlinarith
  · change p * (3*(n:ℝ)) ≤ Real.log T / 4
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ))]
  · change 6*(n:ℝ)*p ≤ c*Real.log T
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n:ℝ)),
      mul_le_mul_of_nonneg_left hlo hc.le]

theorem smoothMajorant_unconditional {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ SmoothMajorant α c D K := by
  obtain ⟨D,hD,hd⟩ := kernel_sum_bound ha
  obtain ⟨H,hH,hh⟩ := smoothing_band ha hc
  refine ⟨D,(1+H)*(3+H),hD,by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with T ht hT
  obtain ⟨n,hn,hwidth,hband,hc'⟩ := ht
  have ht0 : 0 < T := by linarith
  intro y hy
  refine ⟨actualStep α T n y,?_,?_⟩
  · rw [actual_smooth_identity,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*T)
      (fun t _ => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hd T hT n hn hband t)
    · rw [sub_zero,abs_of_nonneg hy.1]
      nlinarith [mul_nonneg hD ht0.le,hy.2]
  · intro i
    have hv : 6*(n:ℝ)*|heightTilt α T i| ≤
        c*Real.log T * |i.1.1.re - 1/2| := by
      rw [heightTilt,abs_mul,abs_of_pos (by positivity : 0 < 2*π*α),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
    exact smoothed_error hn (Real.log_pos hT).le hwidth (point_mem α T i) hy hv

theorem log_of_localMass {α c H : ℝ} (ha : 0 < α) (hc : 0 < c)
    (hm : LocalMass α c H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_,_,_,hk,hs⟩ := smoothMajorant_unconditional ha hc
  exact hlawka_of_endpoints hk hm hs

theorem ac_of_localMass {α c H : ℝ} (ha : 0 < α) (hc : 0 < c)
    (hm : LocalMass α c H)
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨_,_,_,hk,hs⟩ := smoothMajorant_unconditional ha hc
  exact ac_of_endpoints ha hk hm hs h hG h0 h1 hf he

theorem log_of_weak_product {α κ K b c : ℝ}
    (ha : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 < c) (hca : c < 4 / 3) (hcost : c * κ < b)
    (hp : WeakProductBudget α κ K b (coreRadius c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_,hm⟩ := localMass_of_weak_product ha hk hK hw hc.le hca hcost hp
  exact log_of_localMass ha hc hm

#print axioms smoothMajorant_unconditional
#print axioms log_of_localMass
#print axioms ac_of_localMass

end RiemannResearch.Analysis.FZInterval
