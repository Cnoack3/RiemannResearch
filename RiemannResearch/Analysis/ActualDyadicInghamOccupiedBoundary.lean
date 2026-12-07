/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamDetectorEquivalence
import RiemannResearch.Analysis.ActualQuasiRiemannSupport
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ClassicalPrimeDiskMargin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The occupied dyadic boundary for actual zeros

Bellotti, *Explicit bounds for the Riemann zeta function and a new zero-free
region*, J. Math. Anal. Appl. 536 (2024), 128249, Theorem 1.3, gives the
large-ordinate zero-free region with constant 48.0718. The equivalence below
identifies its positive-height version exactly with the repository's inclusive
count. The classical logarithmic margin is supplied by the local strong PNT
development. The detector boundary itself permits equality.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem indicator_sum_eq_zero_iff (T : ℝ) (p : ℂ → Prop) [DecidablePred p] :
    realSum T (fun z => if p z then 1 else 0) = 0 ↔ ∀ z ∈ cutoff T, ¬ p z := by
  unfold realSum
  have hn (z : ℂ) (_ : z ∈ cutoff T) :
      0 ≤ (zeroMult z : ℝ) * (if p z then 1 else 0) := by
    split_ifs <;> positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h z hz hp
    have he := h z hz
    rw [if_pos hp, mul_one] at he
    have hpos : (0 : ℝ) < zeroMult z := by exact_mod_cast multiplicity_pos hz
    exact hpos.ne' he
  · intro h z hz
    simp only [if_neg (h z hz), mul_zero]

/-- The inclusive count vanishes exactly when every counted abscissa is
strictly below the threshold. -/
theorem rightInclusiveCount_eq_zero_iff (T σ : ℝ) :
    rightInclusiveCount T σ = 0 ↔ ∀ z ∈ cutoff T, z.re < σ := by
  simpa only [rightInclusiveCount, not_le] using
    indicator_sum_eq_zero_iff T (fun z => σ ≤ z.re)

/-- An occupied window contains an actual zero including the upper height
and the abscissa boundary. The lower height is excluded. -/
theorem rightInclusiveWindow_pos_iff (H T σ : ℝ) :
    0 < rightInclusiveWindow H T σ ↔ ∃ z ∈ cutoff T, H < z.im ∧ σ ≤ z.re := by
  have hz := indicator_sum_eq_zero_iff T (fun z => H < z.im ∧ σ ≤ z.re)
  constructor
  · intro h
    by_contra hn
    exact h.ne' (hz.mpr (fun z hm hp => hn ⟨z, hm, hp⟩))
  · rintro ⟨z, hm, hp⟩
    exact lt_of_le_of_ne (rightInclusiveWindow_nonneg H T σ)
      (fun he => (hz.mp he.symm z hm) hp)

/-- At its own ordinate every putative zero on the Bellotti boundary would
contribute positive multiplicity to the inclusive count at that height. -/
theorem bellotti_count_iff_nonvanishing :
    BellottiKorobovVinogradovCount ↔ BellottiKorobovVinogradovNonvanishing := by
  refine ⟨?_, bellotti_count_of_nonvanishing⟩
  intro hc
  change ∀ᶠ T : ℝ in atTop, rightInclusiveCount T (bellottiAbscissa T) = 0 at hc
  filter_upwards [hc, eventually_gt_atTop (0 : ℝ),
    tendsto_bellottiAbscissa.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ht htpos hb
  intro z him hβ hz
  have hre : z.re < 1 := lt_of_not_ge (fun hr => riemannZeta_ne_zero_of_one_le_re hr hz)
  have hmem : z ∈ cutoff t := mem_cutoff.mpr
    ⟨⟨hz, lt_of_lt_of_le hb hβ, hre⟩, him.symm ▸ htpos, him.le⟩
  exact (not_lt_of_ge hβ) ((rightInclusiveCount_eq_zero_iff t _).mp ht z hmem)

/-- Any supplied fixed zero-free half-plane strictly left of one contains the
eventual Bellotti region. Its precise fixed boundary is immaterial here. -/
theorem bellotti_count_of_fixed_half_plane {B : ℝ} (hB : B < 1)
    (hf : ZetaZeroFreeHalfPlane B) : BellottiKorobovVinogradovCount := by
  apply bellotti_count_iff_nonvanishing.mpr
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_bellottiAbscissa.eventually (Ioi_mem_nhds hB)] with t ht hb
  intro z him hβ
  apply hf z _ (lt_of_lt_of_le hb hβ)
  intro he
  rw [he, Complex.one_im] at him
  exact ht.ne' him.symm

/-- The classical logarithmic region gives a closed-threshold count at every
height at least two, provided the threshold is strictly inside the region. -/
theorem rightInclusiveCount_eq_zero_of_classical_margin {T σ : ℝ} (hT : 2 ≤ T)
    (hσ : 1 - ClassicalPrimeDiskMargin.marginConstant / Real.log T < σ) :
    rightInclusiveCount T σ = 0 := by
  apply (rightInclusiveCount_eq_zero_iff T σ).mpr
  intro z hz
  obtain ⟨hzeta, hpos, htop⟩ := mem_cutoff.mp hz
  exact (ClassicalPrimeDiskMargin.margin_strip hT hzeta
    (by rwa [abs_of_pos hpos])).trans_lt hσ

namespace DyadicInghamBand

/-- The largest abscissa permitted by the detector's numerical cap. -/
def capAbscissa (S : ℝ) : ℝ :=
  let u := Real.log (Real.log S) / Real.log S
  1 - u / (3 - u)

private theorem capAbscissa_ge_three_quarters {S : ℝ} (hL : 0 < Real.log S) :
    3 / 4 ≤ capAbscissa S := by
  let L := Real.log S
  have hpos : 0 < L / 2 := half_pos hL
  have hsum : Real.log (L / 2) + Real.log 2 = Real.log L := by
    rw [← Real.log_mul hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hu : Real.log L / L ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by
    linarith [Real.log_le_sub_one_of_pos hpos, Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)])
  change 3 / 4 ≤ 1 - (Real.log L / L) / (3 - Real.log L / L)
  have hd : 0 < 3 - Real.log L / L := by linarith
  have hw : (Real.log L / L) / (3 - Real.log L / L) ≤ 1 / 4 :=
    (div_le_iff₀ hd).mpr (by linarith)
  linarith only [hw]

/-- All sufficiently high dyadic windows obey the cap exactly when every
actual zero in each window lies on or to the left of its cap abscissa. -/
theorem occupiedCap_iff_zeros_le_capAbscissa :
    OccupiedCap ↔ ∀ᶠ S : ℝ in atTop, ∀ z ∈ cutoff (2 * S),
      S < z.im → z.re ≤ capAbscissa S := by
  constructor
  · rintro ⟨H, _, hc⟩
    filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (Real.exp 10)] with S hS he
    have hL : 10 ≤ Real.log S := by simpa using Real.log_le_log (Real.exp_pos 10) he
    have hLp : 0 < Real.log S := by linarith
    have he1 : Real.exp 1 ≤ S := (Real.exp_le_exp.mpr (by norm_num)).trans he
    intro z hz hheight
    by_contra! hb
    have hβ := (capAbscissa_ge_three_quarters hLp).trans_lt hb
    have hβ1 := (mem_cutoff.mp hz).1.2.2
    have hcut : 2 < (z.re - 1 / 2) * Real.log S := by
      have := mul_lt_mul_of_pos_right (show 1 / 4 < z.re - 1 / 2 by linarith only [hβ]) hLp
      linarith
    have hw := (rightInclusiveWindow_pos_iff S (2 * S) z.re).mpr ⟨z, hz, hheight, le_rfl⟩
    exact hb.not_ge ((cap_iff_abscissa he1 hβ1.le).mp
      (hc S hS z.re ⟨by linarith only [hβ], hβ1⟩ hcut hw))
  · intro h
    obtain ⟨H, hH⟩ := eventually_atTop.mp h
    refine ⟨max H (max 2 (Real.exp 1)), ?_, ?_⟩
    · exact (by norm_num : (1 : ℝ) < 2).trans_le
        ((le_max_left _ _).trans (le_max_right _ _))
    intro S hS σ hσ _ hw
    have he := ((le_max_right (2 : ℝ) (Real.exp 1)).trans (le_max_right H _)).trans hS
    obtain ⟨z, hz, hh, hβ⟩ := (rightInclusiveWindow_pos_iff S (2 * S) σ).mp hw
    exact (cap_iff_abscissa he hσ.2.le).mpr
      (hβ.trans (hH S ((le_max_left H _).trans hS) z hz hh))

/-- Every failure of the numerical cap in an occupied window has an actual
zero between the exact detector boundary and the classical logarithmic bound. -/
theorem zero_witness_of_cap_failure {S σ : ℝ} (hS : Real.exp 1 ≤ S) (hσ : σ ≤ 1)
    (hocc : 0 < rightInclusiveWindow S (2 * S) σ) (hfail : S ^ exponent σ < Real.log S) :
    ∃ z ∈ cutoff (2 * S), S < z.im ∧ capAbscissa S < σ ∧ σ ≤ z.re ∧
      z.re ≤ 1 - ClassicalPrimeDiskMargin.marginConstant / Real.log (2 * S) := by
  have hS1 : 1 ≤ S := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hS
  have hb : capAbscissa S < σ := lt_of_not_ge
    (fun h => hfail.not_ge ((cap_iff_abscissa hS hσ).mpr h))
  obtain ⟨z, hz, hh, hβ⟩ := (rightInclusiveWindow_pos_iff S (2 * S) σ).mp hocc
  obtain ⟨hzeta, hpos, htop⟩ := mem_cutoff.mp hz
  exact ⟨z, hz, hh, hb, hβ, ClassicalPrimeDiskMargin.margin_strip
    (by linarith : 2 ≤ 2 * S) hzeta (by rwa [abs_of_pos hpos])⟩

/-- The exact detector width divided by log log S / log S tends to one third. -/
theorem tendsto_cap_width_ratio :
    Tendsto (fun S : ℝ => (1 - capAbscissa S) / (Real.log (Real.log S) / Real.log S))
      atTop (nhds (1 / 3 : ℝ)) := by
  let u (S : ℝ) := Real.log (Real.log S) / Real.log S
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hu : Tendsto u atTop (nhds 0) := hlog.comp Real.tendsto_log_atTop
  have hd : Tendsto (fun S : ℝ => (3 : ℝ) - u S) atTop (nhds 3) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (3 : ℝ))).sub hu
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).div hd (by norm_num : (3 : ℝ) ≠ 0)
  apply hr.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with S hL
  have hp : 0 < u S := div_pos (Real.log_pos hL) (zero_lt_one.trans hL)
  change 1 / (3 - u S) = (1 - (1 - u S / (3 - u S))) / u S
  rw [sub_sub_cancel, div_right_comm, div_self hp.ne']

/-- It suffices to rule out occurrences at one closed abscissa per dyadic
window for any fixed coefficient strictly greater than one third. -/
theorem occupiedCap_of_loglog_window {D : ℝ} (hD : 1 / 3 < D)
    (hz : ∀ᶠ S : ℝ in atTop, rightInclusiveWindow S (2 * S)
      (1 - D * (Real.log (Real.log S) / Real.log S)) = 0) : OccupiedCap := by
  apply occupiedCap_iff_zeros_le_capAbscissa.mpr
  filter_upwards [hz, tendsto_cap_width_ratio.eventually (Iio_mem_nhds hD),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with S hzero hratio hL
  have hu := div_pos (Real.log_pos hL) (zero_lt_one.trans hL)
  have hwidth := (div_lt_iff₀ hu).mp hratio
  intro z hm hh
  by_contra! hβ
  have hw := (rightInclusiveWindow_pos_iff S (2 * S) _).mpr
    ⟨z, hm, hh, show 1 - D * (Real.log (Real.log S) / Real.log S) ≤ z.re by
      linarith only [hwidth, hβ]⟩
  exact hw.ne' hzero

/-- Any fixed classical logarithmic margin is eventually strictly narrower
than the detector requires, even after using the upper dyadic height. -/
theorem classical_width_lt_cap_width (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ S : ℝ in atTop, c / Real.log (2 * S) < 1 - capAbscissa S := by
  have hll : Tendsto (fun S : ℝ => Real.log (Real.log S)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.exp 1), hll.eventually_gt_atTop (3 * c)]
    with S he hlarge
  let L := Real.log S
  let u := Real.log L / L
  have hs := (Real.exp_pos 1).trans_le he
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) he
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hup : 0 ≤ u := div_nonneg (Real.log_nonneg hL1) hL.le
  have hu : u ≤ 1 := (div_le_iff₀ hL).mpr (by linarith [Real.log_le_sub_one_of_pos hL])
  have hd : 0 < 3 - u := by linarith
  have hdy := Real.log_le_log hs (show S ≤ 2 * S by linarith)
  have hfrac := div_le_div_of_nonneg_left hc hL hdy
  unfold capAbscissa
  simp only [sub_sub_cancel]
  change c / Real.log (2 * S) < u / (3 - u)
  apply lt_of_le_of_lt hfrac
  apply (lt_div_iff₀ hd).mpr
  calc
    c / L * (3 - u) ≤ c / L * 3 :=
      mul_le_mul_of_nonneg_left (by linarith only [hup]) (div_nonneg hc hL.le)
    _ < u := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_div_iff_of_pos_right hL).mpr (by linarith only [hlarge])

end DyadicInghamBand
end RiemannResearch.Analysis.ActualZeroOrdinate
