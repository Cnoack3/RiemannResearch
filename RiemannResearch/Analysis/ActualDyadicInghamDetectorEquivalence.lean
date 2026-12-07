/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamOneLogBand
import RiemannResearch.Analysis.ActualDyadicInghamDetector
import RiemannResearch.Analysis.ActualSelbergExcessProfiles
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact hypotheses of the dyadic Ingham detector

The detector in Section 5 of `INGHAM_DYADIC_ONE_LOG_20261125.md` requires an
integrated bound for a whole interval of polynomial cutoffs and an occupied
window cap. Layer-cake integration recovers the integrated bound from the count.
The balance of the two cutoff terms then establishes it for every cutoff.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand

/-- The part of the original detector that limits how close an occupied
counting window can come to the line of real part one. -/
def OccupiedCap : Prop :=
  ∃ H : ℝ, 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Ico (1/2 : ℝ) 1,
    2 < (σ-1/2) * Real.log S → 0 < rightInclusiveWindow S (2*S) σ →
    Real.log S ≤ S ^ exponent σ

/-- Exact numerical location of the occupied-window cap. -/
theorem cap_iff_abscissa {S σ : ℝ} (hS : Real.exp 1 ≤ S) (hσ : σ ≤ 1) :
    let u := Real.log (Real.log S) / Real.log S
    Real.log S ≤ S ^ exponent σ ↔ σ ≤ 1 - u / (3-u) := by
  dsimp only
  let L := Real.log S
  let u := Real.log L / L
  have hs : 0 < S := (Real.exp_pos 1).trans_le hS
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hS
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hu : u ≤ 1 := (div_le_iff₀ hL).mpr (by linarith [Real.log_le_sub_one_of_pos hL])
  have h3 : 0 < 3-u := by linarith
  have h2 : 0 < 2-σ := by linarith
  have hlog : L ≤ S ^ exponent σ ↔ u ≤ exponent σ := by
    rw [Real.rpow_def_of_pos hs]
    calc
      L ≤ Real.exp (Real.log S * exponent σ) ↔
          Real.exp (Real.log L) ≤ Real.exp (Real.log S * exponent σ) := by rw [Real.exp_log hL]
      _ ↔ _ := by
        rw [Real.exp_le_exp]
        change Real.log L ≤ L * exponent σ ↔ Real.log L / L ≤ exponent σ
        rw [div_le_iff₀ hL, mul_comm (exponent σ) L]
  change L ≤ S ^ exponent σ ↔ σ ≤ 1-u/(3-u)
  rw [hlog,exponent,le_div_iff₀ h2]
  constructor
  · intro h
    suffices u/(3-u) ≤ 1-σ by linarith
    apply (div_le_iff₀ h3).mpr
    linarith only [h]
  · intro h
    have h' : u ≤ (1-σ)*(3-u) := (div_le_iff₀ h3).mp (by linarith)
    linarith only [h']

/-- The published zero-free count, when supplied, suffices for the dyadic cap. -/
theorem occupiedCap_of_bellotti (hVK : BellottiKorobovVinogradovCount) : OccupiedCap := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (eventually_no_zeros_in_loglog_strip hVK 1 one_pos)
  let H := max A (max 2 (Real.exp 1))
  have hH : 1 < H := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_left (2 : ℝ) (Real.exp 1)).trans (le_max_right A _))
  refine ⟨H,hH,?_⟩
  intro S hS σ hσ _ hw
  have hS2 := ((le_max_left (2:ℝ) (Real.exp 1)).trans (le_max_right A _)).trans hS
  have hSe := ((le_max_right (2:ℝ) (Real.exp 1)).trans (le_max_right A _)).trans hS
  have hs : 0 < S := by linarith
  have hL1 : 1 ≤ Real.log S := by simpa using Real.log_le_log (Real.exp_pos 1) hSe
  have hL : 0 < Real.log S := zero_lt_one.trans_le hL1
  have hLL := Real.log_le_log hs (by linarith : S ≤ 2*S)
  have hLp := hL.trans_le hLL
  have hc := hA (2*S) ((le_max_left A _).trans (hS.trans (by linarith)))
  rw [one_mul] at hc
  have hocc : 0 < rightInclusiveCount (2*S) σ := by
    rw [rightInclusiveWindow_eq_sub (by linarith : S ≤ 2*S)] at hw
    linarith only [hw,rightInclusiveCount_nonneg S σ]
  have hgap : σ < 1 - Real.log (Real.log (2*S)) / Real.log (2*S) := by
    by_contra! h
    have hle := rightInclusiveCount_antitone (2*S) h
    linarith only [hocc,hc,hle]
  have hcut : Real.log (Real.log (2*S)) ≤ (1-σ)*Real.log (2*S) :=
    (div_le_iff₀ hLp).mp (by linarith only [hgap])
  have hdyad : Real.log (2*S) ≤ 2 * Real.log S := by
    rw [Real.log_mul (by norm_num) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hS2]
  have hq : 2 * (1-σ) ≤ exponent σ := by
    unfold exponent
    apply (le_div_iff₀ (by linarith [hσ.2] : 0 < 2-σ)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hσ.1) (sub_nonneg.mpr hσ.2.le)]
  have hl : Real.log (Real.log S) ≤ Real.log S * exponent σ :=
    (Real.log_le_log hL hLL).trans (hcut.trans
      ((mul_le_mul_of_nonneg_left hdyad (sub_nonneg.mpr hσ.2.le)).trans
        (by linarith only [mul_le_mul_of_nonneg_right hq hL.le])))
  simpa only [Real.exp_log hL,← Real.rpow_def_of_pos hs] using Real.exp_le_exp.mpr hl

/-- Integrating the curved one-log count removes the logarithm and retains
the subtractive endpoint term. -/
theorem oneLog_window_excess (h : DyadicInghamOneLog) :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ v ∈ Icc (1/2 : ℝ) 1,
      rightLogExcessWindow S (2*S) v ≤ 3/4 * C * S ^ exponent v *
        (1 - Real.exp (-((4/3:ℝ) * Real.log S) * (1-v))) := by
  obtain ⟨C,H,hC,hH,hcount⟩ := h
  refine ⟨C,H,hC,hH,?_⟩
  intro S hS v hv
  let L := Real.log S
  have hs := zero_lt_one.trans (hH.trans_le hS)
  have hL : 0 < L := Real.log_pos (hH.trans_le hS)
  have hk : 0 < (4/3:ℝ)*L := by positivity
  have hbound (x : ℝ) (hx : x ∈ Icc v 1) :
      rightInclusiveWindow S (2*S) x ≤
        (C*S ^ exponent v*L) * Real.exp (-((4/3:ℝ)*L)*(x-v)) := by
    by_cases hxe : x = 1
    · subst x
      rw [count_at_one]
      positivity
    have hx1 := lt_of_le_of_ne hx.2 hxe
    have hdv : 0 < 2-v := by linarith only [hv.2]
    have hdx : 0 < 2-x := by linarith only [hx.2]
    have hden : (2-v)^2 ≤ (3/2:ℝ)^2 :=
      pow_le_pow_left₀ hdv.le (by linarith only [hv.1]) 2
    have hslope : 4/3 ≤ 3/(2-v)^2 := (le_div_iff₀ (sq_pos_of_pos hdv)).mpr (by linarith)
    have hrem : 0 ≤ 3*(x-v)^2/((2-v)^2*(2-x)) :=
      div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hdx.le)
    have hxq : exponent x ≤ exponent v - (4/3:ℝ)*(x-v) := by
      unfold exponent
      rw [ingham_tangent_remainder (by linarith only [hv.2]) (by linarith only [hx.2])]
      linarith only [hrem,mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hx.1)]
    have hp : S ^ exponent x ≤ S ^ exponent v * Real.exp (-((4/3:ℝ)*L)*(x-v)) := by
      rw [Real.rpow_def_of_pos hs,Real.rpow_def_of_pos hs,← Real.exp_add,Real.exp_le_exp]
      change L * exponent x ≤ _
      linarith only [mul_le_mul_of_nonneg_left hxq hL.le]
    exact (hcount S hS x ⟨hv.1.trans hx.1,hx1⟩).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hL.le).trans_eq (by ring))
  have he := excess_le_of_anchored_count hv.2 hk hbound
  apply he.trans_eq
  congr 1
  field_simp [hL.ne']

/-- At least one of the two cutoff terms pays the balanced curved power. -/
theorem exponent_le_cutoff_max {S v Y : ℝ} (hS : 1 ≤ S)
    (hv : v ∈ Icc (1 / 2 : ℝ) 1) (hY : 0 < Y) :
    S ^ exponent v ≤ max (Y ^ (2*(1-v))) (S * Y ^ (-(4/3:ℝ)*(v-1/2))) := by
  let Z := S ^ ((3/2:ℝ)/(2-v))
  obtain ⟨_,_,_,hp,hr⟩ := dyadicInghamCutoff_balance hS hv
  have hZ : 0 < Z := Real.rpow_pos_of_pos (zero_lt_one.trans_le hS) _
  change Z ^ (2*(1-v)) = S ^ exponent v at hp
  change S * Z ^ (-(4/3:ℝ)*(v-1/2)) = S ^ exponent v at hr
  by_cases h : Z ≤ Y
  · exact ((hp.symm.le.trans (Real.rpow_le_rpow hZ.le h (by linarith only [hv.2]))).trans
      (le_max_left _ _))
  · exact ((hr.symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hY (le_of_not_ge h) (by linarith only [hv.1]))
      (zero_le_one.trans hS))).trans (le_max_right _ _))

/-- The original detector contract, including its cap, has exactly these two
requirements. The converse constructs one left edge for all polynomial cutoffs. -/
theorem detectorExcess_iff_oneLog_and_cap :
    DyadicInghamDetectorExcess ↔ DyadicInghamOneLog ∧ OccupiedCap := by
  constructor
  · intro h
    refine ⟨dyadicInghamOneLog_of_detectorExcess h,?_⟩
    obtain ⟨D,H,_,hH,hdet⟩ := h
    exact ⟨H,hH,fun S hS σ hσ hd hw => (hdet S hS σ hσ hd hw).1⟩
  · rintro ⟨hcount,cap⟩
    obtain ⟨C,H,hC,hH,hW⟩ := oneLog_window_excess hcount
    obtain ⟨A,hA,hcap⟩ := cap
    let D := (3/4:ℝ)*C
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨D,max H A,hD,hH.trans_le (le_max_left _ _),?_⟩
    intro S hS σ hσ hd hw
    have hSH := (le_max_left H A).trans hS
    have hSA := (le_max_right H A).trans hS
    have hS1 := hH.trans_le hSH
    have hs := zero_lt_one.trans hS1
    let L := Real.log S
    have hL : 0 < L := Real.log_pos hS1
    let v := σ-1/(2*L)
    have hgap : (σ-v)*L = 1/2 := by
      dsimp [v]
      field_simp [hL.ne']
      ring
    have hvσ : v ≤ σ := sub_le_self _ (by positivity : 0 ≤ 1/(2*L))
    have hv : 1/2 ≤ v := by
      change 2 < (σ-1/2)*L at hd
      apply le_of_mul_le_mul_right _ hL
      linarith only [hd,hgap]
    refine ⟨hcap S hSA σ hσ hd hw,v,hv,hvσ,hgap.ge,?_,?_⟩
    · change (σ-v)*L ≤ 1
      rw [hgap]
      norm_num
    · intro Y hY _
      have hYP := hs.trans_le hY
      have hpow := exponent_le_cutoff_max hS1.le ⟨hv,hvσ.trans hσ.2.le⟩ hYP
      have h0 := hW S hSH v ⟨hv,hvσ.trans hσ.2.le⟩
      have hDP : 0 ≤ D*S ^ exponent v := mul_nonneg hD (Real.rpow_nonneg hs.le _)
      have h1 : rightLogExcessWindow S (2*S) v ≤ D*S ^ exponent v :=
        h0.trans (mul_le_of_le_one_right hDP (sub_le_self _ (Real.exp_pos _).le))
      have hmax : max (Y ^ (2*(1-v))) (S*Y ^ (-(4/3:ℝ)*(v-1/2))) ≤
          S ^ (2*(1-v)) + Y ^ (2*(1-v)) + S*Y ^ (-(4/3:ℝ)*(v-1/2)) + Real.log S := by
        apply max_le <;> linarith only [Real.rpow_nonneg hs.le (2*(1-v)),
          Real.rpow_nonneg hYP.le (2*(1-v)),mul_nonneg hs.le (Real.rpow_nonneg hYP.le
          (-(4/3:ℝ)*(v-1/2))),hL.le]
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow.trans hmax) hD)

theorem detectorExcess_iff_uniformBandBound_and_cap :
    DyadicInghamDetectorExcess ↔ UniformBandBound ∧ OccupiedCap :=
  detectorExcess_iff_oneLog_and_cap.trans (and_congr_left' oneLog_iff_uniformBandBound)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.cap_iff_abscissa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_iff_abscissa

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.occupiedCap_of_bellotti' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupiedCap_of_bellotti

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.oneLog_window_excess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oneLog_window_excess

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.exponent_le_cutoff_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponent_le_cutoff_max

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.detectorExcess_iff_oneLog_and_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms detectorExcess_iff_oneLog_and_cap

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.detectorExcess_iff_uniformBandBound_and_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms detectorExcess_iff_uniformBandBound_and_cap

end RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand
