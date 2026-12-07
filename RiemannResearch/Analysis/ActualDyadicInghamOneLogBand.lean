/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamDetector
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualZeroDensityWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strip needed for the curved dyadic Ingham bound with one logarithm

The Continuation Desk asks for `DyadicInghamOneLog` from the detector in
`INGHAM_DYADIC_ONE_LOG_20261125.md`. The proved comparison profile is that of
Chourasiya and Simonič, Theorem 1, https://arxiv.org/abs/2507.15184.
We solve the comparison of the two profiles exactly, and count the excluded
strip using the actual zeta occurrences with analytic multiplicity.
-/

noncomputable section
open Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand

def exponent (σ : ℝ) : ℝ := 3 * (1 - σ) / (2 - σ)

/-- Displacement at which the curved profiles agree, before intersecting with the strip. -/
def width (u σ : ℝ) : ℝ :=
  (2 - σ) * (5 - 4 * σ) * u / (3 + 4 * (2 - σ) * u)

/-- Upper edge for the dyadic window (S, 2S], using the log of its upper height. -/
def edge (S σ : ℝ) : ℝ :=
  min 1 (σ + width (Real.log (Real.log (2 * S)) / Real.log (2 * S)) σ)

/-- The counting threshold is included and the exterior threshold is excluded. -/
def bandCount (H T σ b : ℝ) : ℝ :=
  realSum T (fun ρ => if H < ρ.im ∧ σ ≤ ρ.re ∧ ρ.re < b then 1 else 0)

private theorem exponent_bounds {σ : ℝ} (hσ : σ ∈ Icc (1/2 : ℝ) 1) :
    0 ≤ exponent σ ∧ exponent σ ≤ 1 := by
  have hd : 0 < 2 - σ := by linarith [hσ.2]
  exact ⟨div_nonneg (by linarith [hσ.2]) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [hσ.1])⟩

private theorem width_nonneg {u σ : ℝ} (hu : 0 ≤ u) (hσ : σ ≤ 1) :
    0 ≤ width u σ := by
  have hd : 0 ≤ 2 - σ := by linarith
  have hn : 0 ≤ 5 - 4 * σ := by linarith
  unfold width
  positivity

/-- The largest raw width on the closed strip is attained at one half. -/
theorem width_le_critical {u σ : ℝ} (hu : 0 ≤ u) (hσ : σ ∈ Icc (1/2:ℝ) 1) :
    width u σ ≤ (3/2:ℝ)*u/(1+2*u) := by
  have hd : 0 < 2-σ := by linarith only [hσ.2]
  have hleft : 0 < 3+4*(2-σ)*u := by positivity
  have hright : 0 < 1+2*u := by positivity
  unfold width
  apply (div_le_div_iff₀ hleft hright).mpr
  have factor : 0 ≤ (σ-1/2)*u*((4*(2-σ)+3)+8*(2-σ)*u) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ.1) hu) (by positivity)
  linarith only [factor]

theorem width_at_critical {u : ℝ} (hu : 0 ≤ u) :
    width u (1/2) = (3/2:ℝ)*u/(1+2*u) := by
  unfold width
  have h : 0 < 1+2*u := by positivity
  have h' : 0 < 3+4*((2:ℝ)-1/2)*u := by positivity
  field_simp [h.ne',h'.ne'] <;> ring

private theorem compare_exponents {u σ b : ℝ} (hu : 0 ≤ u) (hσ : σ ≤ 1) (hb : b ≤ 1) :
    exponent b * (1 + u) + u ≤ exponent σ ↔ σ + width u σ ≤ b := by
  have hσd : 0 < 2 - σ := by linarith
  have hbd : 0 < 2 - b := by linarith
  have hden : 0 < 3 + 4 * (2 - σ) * u := by positivity
  have hid : (exponent σ - (exponent b * (1 + u) + u)) * ((2 - σ) * (2 - b)) =
      (3 + 4 * (2 - σ) * u) * (b - (σ + width u σ)) := by
    unfold exponent width
    field_simp [hσd.ne',hbd.ne',hden.ne'] <;> ring
  constructor
  · intro h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (mul_pos hσd hbd).le
    rw [hid] at hprod
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hden).mp hprod)
  · intro h
    have hprod := mul_nonneg hden.le (sub_nonneg.mpr h)
    rw [← hid] at hprod
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos hσd hbd)).mp hprod)

/-- Sharp for the comparison of the two displayed majorants at fixed height T. -/
theorem profile_le_one_log_iff {T σ b : ℝ} (hT : Real.exp 1 ≤ T)
    (hσ : σ ≤ 1) (hb : b ≤ 1) :
    T ^ exponent b * (Real.log T) ^ (2 + exponent b) ≤ T ^ exponent σ * Real.log T ↔
      σ + width (Real.log (Real.log T) / Real.log T) σ ≤ b := by
  let L := Real.log T
  let u := Real.log L / L
  have ht : 0 < T := (Real.exp_pos 1).trans_le hT
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hT
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hL1) hL.le
  have hLu : Real.log L = L * u := by dsimp [u]; field_simp
  have hlhs : T ^ exponent b * L ^ (2 + exponent b) =
      Real.exp (L * exponent b + Real.log L * (2 + exponent b)) := by
    rw [Real.rpow_def_of_pos ht,Real.rpow_def_of_pos hL,Real.exp_add]
  have hrhs : T ^ exponent σ * L = Real.exp (L * exponent σ + Real.log L) := by
    rw [Real.exp_add,Real.exp_log hL,Real.rpow_def_of_pos ht]
  change T ^ exponent b * L ^ (2 + exponent b) ≤ T ^ exponent σ * L ↔ _
  rw [hlhs,hrhs,Real.exp_le_exp,← compare_exponents hu hσ hb,hLu]
  constructor
  · intro h
    apply (le_of_mul_le_mul_left _ hL)
    linarith only [h]
  · intro h
    have hm := mul_le_mul_of_nonneg_left h hL.le
    linarith only [hm]

theorem edge_mem {S σ : ℝ} (hT : Real.exp 1 ≤ 2 * S) (hσ : σ ≤ 1) :
    edge S σ ∈ Icc σ 1 := by
  have hL : 1 ≤ Real.log (2*S) := by simpa using Real.log_le_log (Real.exp_pos 1) hT
  have hw := width_nonneg (div_nonneg (Real.log_nonneg hL) (zero_le_one.trans hL)) hσ
  exact ⟨le_min hσ (by linarith), min_le_left _ _⟩

/-- Exact partition of occurrences, including analytic multiplicity. -/
theorem bandCount_add_exterior (H T : ℝ) {σ b : ℝ} (hb : σ ≤ b) :
    bandCount H T σ b + rightInclusiveWindow H T b = rightInclusiveWindow H T σ := by
  unfold bandCount rightInclusiveWindow
  rw [← realSum_add]
  congr 1
  funext ρ
  by_cases ht : H < ρ.im
  · by_cases hr : b ≤ ρ.re
    · simp [ht,hr,hb.trans hr,not_lt_of_ge hr]
    · simp [ht,hr,lt_of_not_ge hr]
  · simp [ht]

/-- Every nontrivial zero has real part strictly below one. -/
theorem count_at_one (H T : ℝ) : rightInclusiveWindow H T 1 = 0 := by
  unfold rightInclusiveWindow realSum
  apply Finset.sum_eq_zero
  intro ρ hρ
  have h := (mem_cutoff.mp hρ).1.2.2
  simp [not_le_of_gt h]

/-- Unconditional, simultaneous in the original counting threshold. At a clipped
edge equal to one the exterior count is exactly zero. -/
theorem exists_exterior_one_log :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, max 2 (Real.exp 1) ≤ S →
      ∀ σ ∈ Icc (1/2 : ℝ) 1,
        rightInclusiveWindow S (2*S) (edge S σ) ≤ C * S ^ exponent σ * Real.log S := by
  obtain ⟨C,hC,hprofile⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨4*C, by positivity, ?_⟩
  intro S hS σ hσ
  have hS2 := (le_max_left (2 : ℝ) (Real.exp 1)).trans hS
  have hs : 0 < S := by linarith
  have hT : Real.exp 1 ≤ 2*S := (le_max_right (2 : ℝ) _).trans (by linarith)
  have hlog : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have he := edge_mem hT hσ.2
  let b := edge S σ
  by_cases hb : b = 1
  · change rightInclusiveWindow S (2*S) b ≤ _
    rw [hb,count_at_one]
    positivity
  have hbefore : b = σ + width (Real.log (Real.log (2*S)) / Real.log (2*S)) σ := by
    dsimp [b,edge] at hb ⊢
    exact min_eq_right (le_of_not_ge (fun hg => hb (min_eq_left hg)))
  have hcomp := (profile_le_one_log_iff hT hσ.2 he.2).mpr (le_of_eq hbefore.symm)
  have hwin : rightInclusiveWindow S (2*S) b ≤ rightInclusiveCount (2*S) b := by
    rw [rightInclusiveWindow_eq_sub (by linarith : S ≤ 2*S)]
    exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
  have h0 := hprofile (2*S) (by linarith) b ⟨hσ.1.trans he.1,he.2⟩
  have hcore : rightInclusiveCount (2*S) b ≤ C * ((2*S) ^ exponent σ * Real.log (2*S)) :=
    h0.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hcomp) hC.le)
  have hq := exponent_bounds hσ
  have htwo : (2:ℝ) ^ exponent σ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq.2
  have hscale : (2*S) ^ exponent σ ≤ 2 * S ^ exponent σ := by
    rw [Real.mul_rpow (by norm_num) hs.le]
    exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hs.le _)
  have hlogscale : Real.log (2*S) ≤ 2 * Real.log S := by
    rw [Real.log_mul (by norm_num) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hS2]
  have hprod := mul_le_mul hscale hlogscale (Real.log_nonneg (by linarith))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.le _))
  exact hwin.trans (hcore.trans ((mul_le_mul_of_nonneg_left hprod hC.le).trans_eq (by ring)))

/-- The original curved one-log bound on every fixed microscopic scale.
The constant is explicit in A and the unconditional total-count constant. -/
theorem exists_one_log_on_bounded_displacement :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∀ S : ℝ, 9 ≤ S → ∀ σ ∈ Icc (1/2:ℝ) 1,
      (σ-1/2)*Real.log S ≤ A →
        rightInclusiveWindow S (2*S) σ ≤ 4*C*Real.exp (3*A)*S ^ exponent σ*Real.log S := by
  obtain ⟨C,hC,htotal⟩ := exists_count_le_height_log
  refine ⟨C,hC,?_⟩
  intro A S hS σ hσ hA
  have hs : 0 < S := by linarith
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hscale := dyadicIngham_threshold_shift (by linarith : 1 ≤ S) hσ.1 hσ.2
  norm_num at hscale
  have hheight : S ≤ Real.exp (3*A)*S ^ exponent σ := by
    apply hscale.trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA]))
      (Real.rpow_nonneg hs.le _)
  have hdyad : Real.log (2*S) ≤ 2*Real.log S := by
    rw [Real.log_mul (by norm_num) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ S)]
  have hwindow : rightInclusiveWindow S (2*S) σ ≤ rightInclusiveCount (2*S) σ := by
    rw [rightInclusiveWindow_eq_sub (by linarith : S ≤ 2*S)]
    exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
  calc
    _ ≤ C*(2*S)*Real.log (2*S) :=
      hwindow.trans ((rightInclusiveCount_le_count _ _).trans (htotal (2*S) (by linarith)))
    _ ≤ C*(2*S)*(2*Real.log S) := mul_le_mul_of_nonneg_left hdyad (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hheight hC.le) hL]

/-- The remaining arithmetic estimate concerns just the half-open band at each σ. -/
def UniformBandBound : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S →
    ∀ σ ∈ Ico (1/2 : ℝ) 1, bandCount S (2*S) σ (edge S σ) ≤ C * S ^ exponent σ * Real.log S

theorem oneLog_iff_uniformBandBound : DyadicInghamOneLog ↔ UniformBandBound := by
  obtain ⟨K,hK,hext⟩ := exists_exterior_one_log
  constructor
  · rintro ⟨C,H,hC,hH,h⟩
    refine ⟨C,max H (max 2 (Real.exp 1)),hC,hH.trans_le (le_max_left _ _),?_⟩
    intro S hS σ hσ
    have hH' := (le_max_left H (max 2 (Real.exp 1))).trans hS
    have hS' := (le_max_right H (max 2 (Real.exp 1))).trans hS
    have hS2 := (le_max_left (2:ℝ) (Real.exp 1)).trans hS'
    have hT : Real.exp 1 ≤ 2*S := (le_max_right (2:ℝ) _).trans (by linarith)
    have hpart := bandCount_add_exterior S (2*S) (edge_mem hT hσ.2.le).1
    exact (by linarith only [hpart,rightInclusiveWindow_nonneg S (2*S) (edge S σ)] :
      bandCount S (2*S) σ (edge S σ) ≤ rightInclusiveWindow S (2*S) σ).trans (h S hH' σ hσ)
  · rintro ⟨C,H,hC,hH,h⟩
    refine ⟨C+K,max H (max 2 (Real.exp 1)),add_nonneg hC hK.le,
      hH.trans_le (le_max_left _ _),?_⟩
    intro S hS σ hσ
    have hH' := (le_max_left H (max 2 (Real.exp 1))).trans hS
    have hS' := (le_max_right H (max 2 (Real.exp 1))).trans hS
    have hS2 := (le_max_left (2:ℝ) (Real.exp 1)).trans hS'
    have hT : Real.exp 1 ≤ 2*S := (le_max_right (2:ℝ) _).trans (by linarith)
    rw [← bandCount_add_exterior S (2*S) (edge_mem hT hσ.2.le).1]
    exact (add_le_add (h S hH' σ hσ) (hext S hS' σ ⟨hσ.1,hσ.2.le⟩)).trans_eq (by
      unfold exponent
      ring)

/-- For any fixed depth A, only the band beyond A mean logarithmic units
can require an additional arithmetic estimate. One pair of constants must
work for all the thresholds in that range. -/
theorem oneLog_iff_band_above_fixed_depth (A : ℝ) :
    DyadicInghamOneLog ↔
      ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Ico (1/2:ℝ) 1,
        A < (σ-1/2)*Real.log S →
        bandCount S (2*S) σ (edge S σ) ≤ C*S ^ exponent σ*Real.log S := by
  rw [oneLog_iff_uniformBandBound]
  constructor
  · rintro ⟨C,H,hC,hH,h⟩
    exact ⟨C,H,hC,hH,fun S hS σ hσ _ => h S hS σ hσ⟩
  · rintro ⟨C,H,hC,hH,hBand⟩
    obtain ⟨K,hK,hSmall⟩ := exists_one_log_on_bounded_displacement
    let B := 4*K*Real.exp (3*A)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let H' := max H (max 9 (Real.exp 1))
    refine ⟨max C B,H',hC.trans (le_max_left _ _),hH.trans_le (le_max_left _ _),?_⟩
    intro S hS σ hσ
    have hSH := (le_max_left H _).trans hS
    have hS9 := ((le_max_left (9:ℝ) (Real.exp 1)).trans (le_max_right H _)).trans hS
    have hSe := ((le_max_right (9:ℝ) (Real.exp 1)).trans (le_max_right H _)).trans hS
    have hT : Real.exp 1 ≤ 2*S := hSe.trans (by linarith)
    have hs : 0 ≤ S := by linarith
    have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have inc {E : ℝ} (hE : E ≤ max C B) :
        E*S ^ exponent σ*Real.log S ≤ max C B*S ^ exponent σ*Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hs _)) hL
    by_cases ha : A < (σ-1/2)*Real.log S
    · exact (hBand S hSH σ hσ ha).trans (inc (le_max_left _ _))
    · have hpart := bandCount_add_exterior S (2*S) (edge_mem hT hσ.2.le).1
      have hw : bandCount S (2*S) σ (edge S σ) ≤ rightInclusiveWindow S (2*S) σ := by
        linarith only [hpart,rightInclusiveWindow_nonneg S (2*S) (edge S σ)]
      exact hw.trans ((hSmall A S hS9 σ ⟨hσ.1,hσ.2.le⟩ (le_of_not_gt ha)).trans
        (inc (le_max_right _ _)))

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.profile_le_one_log_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profile_le_one_log_iff

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.edge_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_mem

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.bandCount_add_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bandCount_add_exterior

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.exists_exterior_one_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_exterior_one_log

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.oneLog_iff_uniformBandBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oneLog_iff_uniformBandBound

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.exists_one_log_on_bounded_displacement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_one_log_on_bounded_displacement

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.width_le_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_le_critical

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.width_at_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_at_critical

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand.oneLog_iff_band_above_fixed_depth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oneLog_iff_band_above_fixed_depth

end RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand
