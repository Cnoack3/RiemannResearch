/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZCriticalTailEnergy
import RiemannResearch.Analysis.FMZRealBandContour
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualConreyBaluyotConsequences
import RiemannResearch.Analysis.FourierWeakTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform signed synthesis with two physical tails

Source: the Compact Orbit Fourier endpoint question. We work on the
physical frequency line, allowing exact resonances and arbitrary
frequency multiplicities. All density and contour inputs are internal.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev

/-- Both tails matter only in the physical frequencies of the orbit.
An arbitrarily large lattice index need not cost anything on its own. -/
def physicalRadius (u : ℝ) := max |u| (-Real.log |u|)

theorem absolute_physical_band :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      (physicalRadius u ≤ Real.log T / 8 →
        ‖signedMode T u‖ ≤ K * (1 + (physicalRadius u)^2 / (Real.log T/8))) ∧
      ‖signedMode T u‖ ≤ K * (Real.log T / 8) := by
  obtain ⟨C,hc,h⟩ := realLandauBand_unconditional
  obtain ⟨D,hd,hh⟩ := eventually_ordinate_landau_error_of_uniform_density_width
    1 (1/2) (by norm_num) (by norm_num) uniformSelbergDensity_one
  obtain ⟨N,hn,hN⟩ := exists_normalized_ordinate_bound
  let B := 1 / (Real.pi * Real.exp 1)
  have hB : 0 ≤ B := by unfold B; positivity
  let K := C + D + 8*N + B
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [h,hh,eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 8]
    with T hl he ht hL u
  have hp : 0 < Real.log T / 8 := by linarith
  have hs : ‖signedMode T u‖ ≤ ‖ordinateSum T |u| / (T:ℂ)‖ + B := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mainMode_le _))
    unfold ordinateMode orient
    split_ifs <;> simp [div_nonneg (norm_nonneg _) (abs_nonneg _)]
  constructor
  · intro hu
    by_cases hz : u = 0
    · simp only [hz,signedMode,ordinateMode,mainMode,orient,if_true,sub_self,norm_zero]
      unfold K
      positivity
    obtain ⟨h1,h2⟩ := max_le_iff.mp hu
    have hu' : Real.exp (-Real.log T/4) ≤ |u| := by
      exact (Real.exp_le_exp.mpr (show -Real.log T/4 ≤ Real.log |u| by linarith)).trans_eq
        (Real.exp_log (abs_pos.mpr hz))
    have hf := he |u| (by rw [abs_abs]; linarith only [h1,hL])
    have hraw : ‖ordinateSum T |u| / (T:ℂ)‖ ≤ D * |u|^2 / Real.log T + C := by
      calc
        _ = ‖(ordinateSum T |u| - landauSum T |u|)/(T:ℂ) + landauSum T |u|/(T:ℂ)‖ := by
          congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hf (hl _ hu' h1))
    have hq := div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (abs_nonneg u) (show |u| ≤ physicalRadius u from le_max_left _ _) 2)
      hp (show Real.log T/8 ≤ Real.log T by linarith)
    have hk : D ≤ K := by unfold K; linarith
    have hx := mul_le_mul hk hq (div_nonneg (sq_nonneg _) (by linarith)) (hd.trans hk)
    rw [mul_add, mul_one]
    rw [mul_div_assoc] at hraw
    have hb : C + B ≤ K := by unfold K; linarith
    linarith only [hx,hraw,hs,hb]
  · have h1 := hN T |u| ht
    have h2 : 8*N+B ≤ K := by unfold K; linarith
    linarith only [hs,h1,mul_le_mul_of_nonneg_right h2 hp.le,
      mul_le_mul_of_nonneg_left hL hB]

/-- Absolute synthesis on the physical frequency line. This handles
families of frequencies with arbitrarily many collisions. -/
theorem absolute_physical_limit {ι : Type*} (u : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖))
    (hweak : Tendsto (fun x : ℝ => x * modeTail a (fun k => |u k|) x) atTop (𝓝 0))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass u (fun k => ‖a k‖) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (u k)‖) atTop (𝓝 0) := by
  let r := fun k => |u k|
  let w := fun k => physicalRadius (u k)
  have hr (k) : 0 ≤ w k := (abs_nonneg _).trans (le_max_left _ _)
  have ht : Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0) := by
    have hlim := hweak.add hsmall
    rw [zero_add] at hlim
    apply squeeze_zero' _ _ hlim
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact mul_nonneg hx (modeTail_nonneg ..)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hx
    have hs : Summable (fun k => if 0 < |u k| ∧ |u k| ≤ Real.exp (-x) then ‖a k‖ else 0) := by
      apply ha.of_norm_bounded
      intro k
      split <;> simp
    unfold modeTail nearZeroMass
    rw [← (modeTail_summable ha r x).tsum_add hs]
    refine (modeTail_summable ha w x).tsum_le_tsum ?_ ((modeTail_summable ha r x).add hs)
    intro k
    by_cases hk : x < w k
    · rw [if_pos hk]
      by_cases hu : x < |u k|
      · rw [if_pos hu]; exact le_add_of_nonneg_right (by split <;> positivity)
      have hlog : x < -Real.log |u k| := (lt_max_iff.mp hk).resolve_left hu
      have hp : 0 < |u k| := abs_pos.mpr fun e => by simp [e,not_lt.mpr hx] at hlog
      have he : |u k| ≤ Real.exp (-x) := (Real.exp_log hp).symm.le.trans
        (Real.exp_le_exp.mpr (by linarith only [hlog]))
      rw [if_neg hu, if_pos ⟨hp,he⟩,zero_add]
    · rw [if_neg hk]; split_ifs <;> positivity
  obtain ⟨K,hk,hb⟩ := absolute_physical_band
  let b := fun k => (‖a k‖ : ℂ)
  have he (k) : ‖b k‖ = ‖a k‖ := by simp [b]
  have hbt : Tendsto (fun x : ℝ => x * modeTail b w x) atTop (𝓝 0) := by
    simpa only [modeTail,he] using ht
  have hh := synthesis_of_quadratic_band b w
    (fun T k => (‖signedMode T (u k)‖ : ℂ)) (fun _ => 0)
    (fun T => Real.log T/8) (by simpa only [he] using ha : Summable (fun k => ‖b k‖))
    hr hbt (Real.tendsto_log_atTop.atTop_div_const (by norm_num)) hk (fun k => by
      have hz := ((ordinateMode_limit (u k)).sub_const (mainMode (u k))).norm
      simpa [signedMode,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hz)
    (hb.mono fun T hT i => by simpa [w] using hT (u i))
  apply Filter.tendsto_ofReal_iff.mp
  simpa only [b, mul_zero, tsum_zero, Complex.ofReal_zero, Complex.ofReal_tsum,
    Complex.ofReal_mul] using hh


/-- Uniformity on the full complex coefficient box. The amplitudes can
shrink, vanish, change phase, or depend on T in any manner. -/
theorem moving_box_of_absolute {ι : Type*} (u : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖))
    (h : Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (u k)‖) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : ι → ℂ, (∀ k, ‖b k‖ ≤ ‖a k‖) →
      ‖signedError T u b‖ < ε := by
  intro ε hε
  filter_upwards [h.eventually_lt_const hε,eventually_gt_atTop (0:ℝ)] with T ht hp b hb
  have hs : Summable (fun k => ‖b k‖) := ha.of_norm_bounded fun k => by simpa using hb k
  rw [signedError_eq_tsum hp u b hs]
  have hb' := summable_signed_residual u b hs hp
  have hsum : Summable (fun k => ‖b k * signedMode T (u k)‖) := by
    simpa only [norm_mul] using hb'
  refine (norm_tsum_le_tsum_norm hsum).trans_lt (lt_of_le_of_lt ?_ ht)
  exact hsum.tsum_le_tsum (fun k => by rw [norm_mul]; gcongr; exact hb k)
    (summable_signed_residual u a ha hp)

/-- Necessity is independent of regularity at the high frequencies. -/
theorem physical_near_zero_of_absolute {ι : Type*} (v : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖))
    (h : Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (v k)‖) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => X * nearZeroMass v (fun k => ‖a k‖) X) atTop (𝓝 0) := by
  obtain ⟨s, hs, hlow⟩ := exists_ordinate_small_frequency_lower
  let c := s / 2
  let b := 1 / (Real.pi * Real.exp 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun X : ℝ =>
      (∑' k, ‖a k‖ * ‖signedMode (Real.exp X) (v k)‖) / c) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div] using (h.comp Real.tendsto_exp_atTop).div_const c
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    apply mul_nonneg hX
    exact tsum_nonneg fun k => by split_ifs <;> simp
  filter_upwards [hlow, eventually_ge_atTop (b / c), eventually_ge_atTop (0 : ℝ)] with X hX hb hpos
  have hb' : b ≤ c * X := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hb
  have hsum := summable_signed_residual v a ha (Real.exp_pos X)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm _ c, ← mul_assoc, nearZeroMass, ← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro k
    apply mul_nonneg (mul_nonneg hc.le hpos)
    split_ifs <;> simp
  · intro t
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (hsum.sum_le_tsum t (fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    change c * X * (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then ‖a k‖ else 0) ≤
      ‖a k‖ * ‖signedMode (Real.exp X) (v k)‖
    split_ifs with hk
    · rw [mul_comm (c * X)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hu : ‖ordinateMode (Real.exp X) (v k)‖ ≤ ‖signedMode (Real.exp X) (v k)‖ + b := by
        calc
          _ = ‖signedMode (Real.exp X) (v k) + mainMode (v k)‖ := by simp [signedMode]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mainMode_le _))
      have hl := hX _ hk.1 hk.2
      change s / 2 * X ≤ _
      dsimp [c] at hb'
      linarith only [hl, hu, hb']
    · rw [mul_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A single punctured mass condition is necessary and sufficient under
high tail decay measured entirely on the real frequency line. -/
theorem absolute_physical_iff {ι : Type*} (u : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖))
    (hweak : Tendsto (fun x : ℝ => x * modeTail a (fun k => |u k|) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (u k)‖) atTop (𝓝 0) ↔
    Tendsto (fun x : ℝ => x * nearZeroMass u (fun k => ‖a k‖) x) atTop (𝓝 0) :=
  ⟨physical_near_zero_of_absolute u a ha, absolute_physical_limit u a ha hweak⟩

theorem shell_physical_tail {d : ℕ} (α : Fin d → ℝ) {a : (Fin d → ℤ) → ℂ}
    (ha : VanishingShellEnergy a) :
    Tendsto (fun X : ℝ => X * modeTail a (fun k => |angularFrequency α k|) X)
      atTop (𝓝 0) := by
  let M := 1 + (2 * Real.pi) * ∑ i, |α i|
  have hm : 0 < M := by unfold M; positivity
  have hh := ((shell_weak_tail ha).comp
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const hm)).const_mul M
  rw [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
    exact mul_nonneg hx (modeTail_nonneg ..)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  simp only [Function.comp_apply, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
  apply mul_le_mul_of_nonneg_left _ hx
  apply (modeTail_summable (shell_summable ha) _ _).tsum_le_tsum _
    (modeTail_summable (shell_summable ha) _ _)
  intro k
  split
  · next hk =>
    have hlt : X / M < ‖k‖ := (div_lt_iff₀ hm).mpr (by
      unfold M
      linarith only [hk, angularFrequency_bound α k, norm_nonneg k])
    simp only [id_eq]
    rw [if_pos hlt]
  · split <;> positivity

/-- Simultaneous signed law for all translations and all pointwise
Fourier contractions of one shell-decaying test. -/
theorem shell_signed_box {d : ℕ} (α : Fin d → ℝ) {a : (Fin d → ℤ) → ℂ}
    (ha : VanishingShellEnergy a)
    (hsmall : Tendsto (fun X : ℝ =>
      X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : (Fin d → ℤ) → ℂ,
      (∀ k, ‖b k‖ ≤ ‖a k‖) → ‖signedError T (angularFrequency α) b‖ < ε :=
  moving_box_of_absolute _ a (shell_summable ha)
    (absolute_physical_limit _ _ (shell_summable ha) (shell_physical_tail α ha) hsmall)

/-- Uniformity over the entire coefficient box is equivalent to absolute
convergence of the signed residual. The adversarial phases may vary with T. -/
theorem moving_box_iff_absolute {ι : Type*} (u : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : ι → ℂ, (∀ k, ‖b k‖ ≤ ‖a k‖) →
      ‖signedError T u b‖ < ε) ↔
    Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (u k)‖) atTop (𝓝 0) := by
  refine ⟨fun h => ?_,moving_box_of_absolute u a ha⟩
  let p := fun z : ℂ => starRingEnd ℂ z / (‖z‖ : ℂ)
  have hp (z : ℂ) : ‖p z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz,p]
    simp [p,norm_ne_zero_iff.mpr hz]
  have he (z : ℂ) : p z * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [hz]
    unfold p
    rw [div_mul_eq_mul_div,mul_comm (starRingEnd ℂ z),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply Filter.tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε,eventually_gt_atTop (0:ℝ)] with T ht hT
  let b := fun k => (‖a k‖ : ℂ) * p (signedMode T (u k))
  have hb (k : ι) : ‖b k‖ ≤ ‖a k‖ := by
    simp only [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp _)
  have hs : Summable (fun k => ‖b k‖) := ha.of_norm_bounded fun k => by simpa using hb k
  have hi := ht b hb
  rw [signedError_eq_tsum hT u b hs] at hi
  rw [dist_zero_right,Complex.ofReal_tsum]
  simpa only [b,mul_assoc,he,Complex.ofReal_mul] using hi

/-- Exact criterion at the vanishing shell endpoint, including all resonances. -/
theorem shell_signed_box_iff {d : ℕ} (α : Fin d → ℝ) {a : (Fin d → ℤ) → ℂ}
    (ha : VanishingShellEnergy a) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : (Fin d → ℤ) → ℂ,
      (∀ k, ‖b k‖ ≤ ‖a k‖) → ‖signedError T (angularFrequency α) b‖ < ε) ↔
    Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
      atTop (𝓝 0) :=
  (moving_box_iff_absolute _ a (shell_summable ha)).trans
    (absolute_physical_iff _ a (shell_summable ha) (shell_physical_tail α ha))

/--
info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.moving_box_iff_absolute'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_box_iff_absolute

/--
info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.shell_signed_box_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_signed_box_iff

/--
info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.absolute_physical_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absolute_physical_iff

/--
info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.shell_signed_box'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_signed_box

end RiemannResearch.Analysis.GeneralFrequencyFMZ
