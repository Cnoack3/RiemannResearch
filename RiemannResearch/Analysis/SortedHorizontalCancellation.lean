/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSortedHalfTurnMatching
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The first Fourier coefficient still needed for signed horizontal cancellation

Keep the decaying prime term in Ford–Zaharescu's uniform formula (Lemma 1),
before replacing it by a constant in the Erdős–Turán bound. The height-normalized
Landau sum then vanishes on the growing band. The endpoint signed balance is
equivalent to an inverse-log little-o estimate on the actual ordinate coefficient.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open SortedPhaseMatching ZeroOrdinate

/-- Decay of the prime side along any diverging absolute frequency in the
stated band. The nearest-prime-power term retains its exponential damping. -/
theorem landau_div_height_tendsto_of_fz {C : ℝ} {u : ℝ → ℝ} (hC : 0 ≤ C)
    (hFZ : FordZaharescuHeightEnvelope C) (hu : Tendsto (fun T => |u T|) atTop atTop)
    (hb : ∀ᶠ T in atTop, |u T| ≤ Real.log T / 8) :
    Tendsto (fun T => landauSum T (u T) / (T : ℂ)) atTop (𝓝 0) := by
  let v (T : ℝ) := |u T|
  have hy : Tendsto (fun T => v T / 2) atTop atTop := hu.atTop_div_const (by norm_num)
  have he0 : Tendsto (fun T => Real.exp (-(v T / 2))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hy
  have he1 : Tendsto (fun T => (v T / 2) * Real.exp (-(v T / 2))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hy
  have hm : Tendsto (fun T => (1 + v T) * Real.exp (-v T / 2)) atTop (𝓝 0) := by
    have h := he0.add (he1.const_mul 2)
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro T
    rw [neg_div]
    ring
  have hs : Tendsto (fun T : ℝ => (Real.log T)^2 / Real.sqrt T) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using Real.tendsto_pow_log_div_pow_atTop ((1 : ℝ) / 2) 2 (by norm_num)
  have hl : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hlim := ((hm.add (hs.const_mul 9)).add (hl.const_mul 2)).const_mul C
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hFZ, hb, hu.eventually_ge_atTop Real.pi, eventually_gt_atTop (2 : ℝ)]
    with T hz hb hπ hT
  let L := Real.log T
  have ht : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hv : 1 ≤ v T := by dsimp [v]; linarith [Real.pi_gt_three]
  have hv0 : 0 < v T := by linarith
  have hroot := Real.sqrt_pos.mpr ht
  have hlog : Real.log (2*T) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) ht.ne']
    dsimp [L]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hT.le]
  have harg : 0 ≤ Real.log (2*T) + v T :=
    add_nonneg (Real.log_nonneg (by linarith)) hv0.le
  have hp : (Real.log (2*T) + v T)^2 ≤ 9*L^2 := by
    have h := pow_le_pow_left₀ harg (show Real.log (2*T) + v T ≤ 3*L by
      change v T ≤ L/8 at hb; linarith) 2
    linarith only [h]
  have he : Real.exp (v T/2) ≤ Real.sqrt T := calc
    _ ≤ Real.exp (Real.log T / 2) := by
      apply Real.exp_le_exp.mpr
      change v T ≤ L / 8 at hb
      dsimp [L] at *
      linarith
    _ = _ := by rw [← Real.log_sqrt ht.le, Real.exp_log hroot]
  have hmid := mul_le_mul he hp (sq_nonneg _) hroot.le
  have he' : Real.exp (-v T / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htail : Real.exp (-v T / 2) * Real.log (2*T) / v T ≤ 2*L := by
    apply (div_le_iff₀ hv0).mpr
    calc
      _ ≤ 1 * Real.log (2*T) :=
        mul_le_mul_of_nonneg_right he' (Real.log_nonneg (by linarith))
      _ ≤ 2*L := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hv
  have hsd : Real.sqrt T / T = 1 / Real.sqrt T := (div_eq_div_iff ht.ne' hroot.ne').mpr
    (by nlinarith only [Real.sq_sqrt ht.le])
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ C * (T * (1 + v T) * Real.exp (-v T / 2) +
        Real.exp (v T / 2) * (Real.log (2*T) + v T)^2 +
        Real.exp (-v T / 2) * Real.log (2*T) / v T) / T :=
      div_le_div_of_nonneg_right (hz _ hπ hb) ht.le
    _ ≤ C * (T * (1 + v T) * Real.exp (-v T / 2) + Real.sqrt T * (9*L^2) + 2*L) / T :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hmid, htail]) hC) ht.le
    _ = C * ((1+v T)*Real.exp (-v T/2) + 9*L^2*(Real.sqrt T / T) + 2*(L/T)) := by
      field_simp [ht.ne']
    _ = _ := by
      rw [hsd]
      change _ = C * (((1 + v T) * Real.exp (-v T / 2) + 9 * (L ^ 2 / Real.sqrt T)) + 2 * (L / T))
      ring

private theorem sqrtLog_landau_tendsto {c C : ℝ} {u : ℝ → ℝ} (hc : 0 < c)
    (hu : Tendsto (fun T => |u T| / Real.sqrt (Real.log T)) atTop (𝓝 c))
    (hC : 0 ≤ C) (hFZ : FordZaharescuHeightEnvelope C) :
    Tendsto (fun T => landauSum T (u T) / (T : ℂ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun T : ℝ => Real.sqrt (Real.log T)) atTop atTop := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  apply landau_div_height_tendsto_of_fz hC hFZ
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hu.eventually_const_lt (by linarith : c/2 < c),
      hs.eventually_ge_atTop (2*b/c), eventually_gt_atTop (1 : ℝ)] with T hu hs hT
    have h0 := (le_div_iff₀ (Real.sqrt_pos.2 (Real.log_pos hT))).mp hu.le
    have h1 := (div_le_iff₀ hc).mp hs
    linarith only [h0,h1]
  · filter_upwards [hu.eventually_le_const (by linarith : c < c+1),
      hs.eventually_ge_atTop (8*(c+1)), eventually_gt_atTop (1 : ℝ)] with T hu hs hT
    have h0 := (div_le_iff₀ (Real.sqrt_pos.2 (Real.log_pos hT))).mp hu
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log T))
    nlinarith only [h0,h1,Real.sq_sqrt (Real.log_pos hT).le]

private theorem ordinate_height_iff_log_coeff (u : ℝ → ℝ) :
    Tendsto (fun T => ordinateSum T (u T) / (T : ℂ)) atTop (𝓝 0) ↔
      Tendsto (fun T => (Real.log T : ℂ) * fourierCoeff (sortedCopyTurns T (u T)) 1)
        atTop (𝓝 0) := by
  have hcount : Tendsto (fun T : ℝ => (Zeta23.Ncount 0 T : ℝ) / (T * Real.log T))
      atTop (𝓝 (1 / (2 * Real.pi))) := by
    have h := tendsto_count_div_mainTerm.div_const (2*Real.pi)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have ht : 0 < T := by linarith
    have hl := Real.log_pos hT
    change (Zeta23.Ncount 0 T : ℝ) / (T*Real.log T/(2*Real.pi)) / (2*Real.pi) = _
    field_simp [ht.ne',hl.ne',Real.pi_ne_zero]
  let r (T : ℝ) : ℂ := (((Zeta23.Ncount 0 T : ℝ) / (T * Real.log T) : ℝ) : ℂ)
  have hr : Tendsto r atTop (𝓝 (((1/(2*Real.pi) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hcount
  let f (T : ℝ) := (Real.log T : ℂ) * fourierCoeff (sortedCopyTurns T (u T)) 1
  let g (T : ℝ) := ordinateSum T (u T) / (T : ℂ)
  have he : ∀ᶠ T : ℝ in atTop, g T = r T * f T := by
    filter_upwards [eventually_count_ge_log,eventually_gt_atTop (1:ℝ)] with T hN hT
    have ht : 0 < T := by linarith
    have hl := Real.log_pos hT
    have hn : (0 : ℝ) < Zeta23.Ncount 0 T := lt_of_lt_of_le (by positivity) hN
    have hn' : (Zeta23.Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have ht' : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hl' : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    dsimp [f,g,r]
    rw [sorted_fourierCoeff_eq]
    push_cast
    simp only [one_mul]
    field_simp [hn',ht',hl']
    <;> ring
  change Tendsto g atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0)
  have hne : (((1 / (2 * Real.pi) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (1 / (2 * Real.pi) : ℝ) ≠ 0)
  constructor
  · intro hg
    have h := hg.div hr hne
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [he, hr.eventually_ne hne] with T he hr
    change g T / r T = f T
    rw [he]
    field_simp
  · intro hf
    have hprod : Tendsto (fun T => r T * f T) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.mul hf
    exact hprod.congr' (he.mono fun _ ht => ht.symm)

/-- The exact remaining arithmetic improvement is little-o of the inverse
logarithm for the first occurrence-normalized harmonic at the prescribed u. -/
theorem sorted_imbalance_iff_log_first_mode {c C E : ℝ} {u : ℝ → ℝ}
    (hc : 0 < c) (hu : Tendsto (fun T => |u T| / Real.sqrt (Real.log T)) atTop (𝓝 c))
    (hC : 0 ≤ C) (hFZ : FordZaharescuHeightEnvelope C)
    {slope : ℝ} (hslope : 0 < slope) (hSel : UniformSelbergDensity slope) (hE : 0 ≤ E) (hET : ErdosTuranStar E) :
    Tendsto (fun T => halfTurnImbalance T (u T) (sortedHalfTurnPerm T (u T))) atTop (𝓝 0) ↔
      Tendsto (fun T => (Real.log T : ℂ) * fourierCoeff (sortedCopyTurns T (u T)) 1)
        atTop (𝓝 0) := by
  rw [← sqrtLog_horizontal_transfer_iff_sorted_imbalance hc hu hC hFZ hslope hSel hE hET,
    ← ordinate_height_iff_log_coeff]
  simp only [sub_div]
  have hL := sqrtLog_landau_tendsto hc hu hC hFZ
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using hL.sub h
  · intro h
    simpa only [sub_zero] using hL.sub h

end RiemannResearch.Analysis.ActualZeroOrdinate
