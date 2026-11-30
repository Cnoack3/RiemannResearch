import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoHilbertPhysical
import RiemannResearch.RH.ParetoNormalizedResidueHilbert
import RiemannResearch.Analysis.ExhaustiveProjectionWalk
import Mathlib.Data.Fin.VecNotation

/-! # A uniform rational upper certificate for the first-site Gram energy

Polarization tests both signs of a physical point indicator. An upper bound for either
projected square follows from any legal trial. All numerical comparisons below evaluate
rational data, and the infinite physical tail is bounded separately by its Pareto mass.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization

/-- The signed first-site pairing is the difference of two projected energies. -/
theorem finiteResidual_polarization (r k : ℕ) (t : ℝ) :
    let Q := (finiteSpace r)ᗮ.starProjection
    4 * t * rowCoefficient (finiteSiteResidual r) k =
      ‖Q (paretoPointHilbert 0 + t • paretoPointHilbert k)‖^2 -
      ‖Q (paretoPointHilbert 0 - t • paretoPointHilbert k)‖^2 := by
  let S := (finiteSpace r)ᗮ
  let x := paretoPointHilbert 0
  let y := paretoPointHilbert k
  have hp : inner ℝ (S.starProjection x) (S.starProjection y) =
      rowCoefficient (finiteSiteResidual r) k := by
    rw [← S.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)]
    exact inner_paretoPoint (finiteSiteResidual r) k
  dsimp only
  change _ = ‖S.starProjection (x+t • y)‖^2 - ‖S.starProjection (x-t • y)‖^2
  rw [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, hp]
  ring

private theorem residual_energy_le_trial (r : ℕ) (x g : ThresholdHilbert)
    (hg : g ∈ finiteSpace r) :
    ‖(finiteSpace r)ᗮ.starProjection x‖^2 ≤ ‖x-g‖^2 := by
  have hz : (finiteSpace r)ᗮ.starProjection g = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hg,
      sub_self]
  have h := (finiteSpace r)ᗮ.norm_starProjection_apply_le (x-g)
  rw [map_sub, hz, sub_zero] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Finite legal witnesses for the two signs give an enclosure valid at this rank. -/
theorem abs_finiteResidual_coefficient_le_of_trials (r k : ℕ) {t b : ℝ} (ht : 0 < t)
    (gPlus gMinus : ThresholdHilbert)
    (hPlus : gPlus ∈ finiteSpace r) (hMinus : gMinus ∈ finiteSpace r)
    (hp : ‖paretoPointHilbert 0 + t • paretoPointHilbert k - gPlus‖ ^ 2 ≤ 4 * t * b)
    (hm : ‖paretoPointHilbert 0 - t • paretoPointHilbert k - gMinus‖ ^ 2 ≤ 4 * t * b) :
    |rowCoefficient (finiteSiteResidual r) k| ≤ b := by
  let Q := (finiteSpace r)ᗮ.starProjection
  let x := paretoPointHilbert 0
  let y := paretoPointHilbert k
  have Hplus := (residual_energy_le_trial r _ gPlus hPlus).trans hp
  have Hminus := (residual_energy_le_trial r _ gMinus hMinus).trans hm
  have he := finiteResidual_polarization r k t
  change 4*t*rowCoefficient (finiteSiteResidual r) k =
    ‖Q (x+t • y)‖^2 - ‖Q (x-t • y)‖^2 at he
  change ‖Q (x+t • y)‖^2 ≤ _ at Hplus
  change ‖Q (x-t • y)‖^2 ≤ _ at Hminus
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a := 4*t) _ (by positivity)
    linarith only [he, Hminus, sq_nonneg ‖Q (x+t • y)‖]
  · apply le_of_mul_le_mul_left (a := 4*t) _ (by positivity)
    linarith only [he, Hplus, sq_nonneg ‖Q (x-t • y)‖]

namespace FirstSiteTrials

private def modulus : Fin 11 → ℕ := ![2,3,4,5,6,10,12,15,20,30,60]

/-- Integer multipliers of the remainders, in units of 1/1200. Rows correspond to
physical targets 1 through 5. Only the verified error bounds are used. -/
private def coefficients : Fin 5 → Fin 11 → ℤ :=
  ![![1091,355,-198,150,-217,-86,43,-36,7,9,-5],
    ![-525,345,247,30,-15,10,-42,-21,-14,0,0],
    ![0,-312,202,50,128,2,-40,8,-16,-8,1],
    ![-39,-30,-162,151,77,-14,16,-11,1,-5,-2],
    ![11,10,-15,-173,138,78,-41,29,-10,-17,2]]

private def trialValue (i : Fin 5) (n : ℕ) : ℚ :=
  (∑ d : Fin 11, (coefficients i d : ℚ) * ((n % modulus d : ℕ) : ℚ)) / 1200

private def scale : Fin 5 → ℚ := ![0,3/2,3/2,3/2,2]
private def tailBound : Fin 5 → ℚ := ![1,8/5,3/2,6/5,17/10]
private def budget : Fin 5 → ℚ := ![1/25,102/1000,102/1000,102/1000,104/1000]

private def signedScale (i : Fin 5) (s : Bool) : ℚ :=
  if s then scale i else -scale i

private def value (i : Fin 5) (s : Bool) (n : ℕ) : ℚ :=
  trialValue 0 n + signedScale i s * trialValue i n

private def errorValue (i : Fin 5) (s : Bool) (n : ℕ) : ℚ :=
  ((if n = 1 then 1 else 0) + signedScale i s * (if n = i.val+1 then 1 else 0)) -
    value i s n

private def headCost (i : Fin 5) (s : Bool) : ℚ :=
  ∑ k ∈ Finset.range 240, (errorValue i s (k+1))^2 / (((k : ℚ)+1)*((k : ℚ)+2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every entry of the finite rational certificate.
private theorem period_audit : ∀ (i : Fin 5) (s : Bool) (a : Fin 60),
    |value i s a.val| ≤ tailBound i := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every entry of the finite rational certificate.
private theorem energy_audit : ∀ (i : Fin 5) (s : Bool),
    headCost i s + (tailBound i)^2 / 241 ≤ budget i := by decide +kernel

private theorem moduli_data : ∀ d : Fin 11,
    2 ≤ modulus d ∧ modulus d ≤ 60 ∧ modulus d ∣ 60 := by decide +kernel

private theorem value_bound (i : Fin 5) (s : Bool) (n : ℕ) :
    |value i s n| ≤ tailBound i := by
  have hc (j : Fin 5) : trialValue j (n % 60) = trialValue j n := by
    unfold trialValue
    simp only [Nat.mod_mod_of_dvd _ (moduli_data _).2.2]
  simpa only [value, hc] using period_audit i s ⟨n%60, Nat.mod_lt _ (by decide)⟩

private def trialVector (i : Fin 5) : ThresholdHilbert :=
  ∑ d : Fin 11, ((coefficients i d : ℝ) * (modulus d : ℝ) / 1200) •
    residueAtom (modulus d - 2)

private theorem trialVector_mem (i : Fin 5) {r : ℕ} (hr : 59 ≤ r) :
    trialVector i ∈ finiteSpace r := by
  apply Submodule.sum_mem
  intro d _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have h := moduli_data d
  exact ⟨⟨modulus d - 2, by omega⟩, rfl⟩

private theorem trialVector_physical (i : Fin 5) (k : ℕ) :
    hilbertGibbsPhysical (trialVector i) k = (trialValue i (k+1) : ℝ) := by
  change hilbertSequenceLinear (∑ d : Fin 11, _ • residueAtom (modulus d - 2)) (k+1) = _
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  unfold trialValue
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  have hd := (moduli_data d).1
  have hz : (modulus d : ℝ) ≠ 0 := by exact_mod_cast (by omega : modulus d ≠ 0)
  change _ * hilbertSequence (residueAtom (modulus d - 2)) (k+1) = _
  rw [residueAtom, normalizedResidueHilbert_sequence]
  simp only [ArithmeticCumulative.residueFraction, Nat.sub_add_cancel hd]
  field_simp

private def signedTrial (i : Fin 5) (s : Bool) : ThresholdHilbert :=
  trialVector 0 + (signedScale i s : ℝ) • trialVector i

private def probe (i : Fin 5) (s : Bool) : ThresholdHilbert :=
  paretoPointHilbert 0 + (signedScale i s : ℝ) • paretoPointHilbert i.val

private theorem signedTrial_mem (i : Fin 5) (s : Bool) {r : ℕ} (hr : 59 ≤ r) :
    signedTrial i s ∈ finiteSpace r :=
  (finiteSpace r).add_mem (trialVector_mem 0 hr)
    ((finiteSpace r).smul_mem _ (trialVector_mem i hr))

private theorem error_physical (i : Fin 5) (s : Bool) (k : ℕ) :
    hilbertGibbsPhysical (probe i s - signedTrial i s) k = (errorValue i s (k+1) : ℝ) := by
  have hsub (v w : ThresholdHilbert) : hilbertGibbsPhysical (v-w) k =
      hilbertGibbsPhysical v k - hilbertGibbsPhysical w k := by
    simp [hilbertGibbsPhysical, sub_div]
  simp only [hsub, probe, signedTrial, hilbertGibbsPhysical_add, hilbertGibbsPhysical_smul,
    hilbertGibbsPhysical_paretoPoint, trialVector_physical]
  have hzero : k+1 = 1 ↔ k = 0 := by omega
  have hsucc : k+1 = i.val+1 ↔ k = i.val := by omega
  simp only [errorValue, value, hzero, hsucc, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  split_ifs <;> norm_num

/-- The period table controls every physical site beyond the rationally evaluated head. -/
private theorem probe_cost (i : Fin 5) (s : Bool) :
    ‖probe i s - signedTrial i s‖^2 ≤ (budget i : ℝ) := by
  let u := probe i s - signedTrial i s
  have hhead : (∑ k ∈ Finset.range 240, (u k)^2) = (headCost i s : ℝ) := by
    unfold headCost
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [← hilbertGibbsPhysical_square, show hilbertGibbsPhysical u k = _ from error_physical i s k]
    unfold paretoWeight
    ring
  have htail (k : ℕ) : (u (k+240))^2 ≤
      paretoWeight (k+240) * (tailBound i : ℝ)^2 := by
    rw [← hilbertGibbsPhysical_square, show hilbertGibbsPhysical u (k+240) = _ from
      error_physical i s (k+240)]
    apply mul_le_mul_of_nonneg_left _ (paretoWeight_pos _).le
    have h₁ : (k+240)+1 ≠ 1 := by omega
    have h₂ : (k+240)+1 ≠ i.val+1 := by omega
    have hh : |errorValue i s ((k+240)+1)| ≤ tailBound i := by
      simpa only [errorValue, if_neg h₁, if_neg h₂, mul_zero, add_zero, zero_sub, abs_neg] using
        value_bound i s ((k+240)+1)
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h
    exact_mod_cast h
  have hw := paretoWeight_hasSum.summable
  have hwTail := (summable_nat_add_iff 240).mpr hw
  have hm := hw.sum_add_tsum_nat_add 240
  rw [paretoWeight_partial_sum, paretoWeight_tsum] at hm
  norm_num at hm
  have hv := hilbert_coordinate_square_summable u
  have hb := ((summable_nat_add_iff 240).mpr hv).tsum_le_tsum htail
    (hwTail.mul_right ((tailBound i : ℝ)^2))
  rw [hwTail.tsum_mul_right] at hb
  have hsplit := hv.sum_add_tsum_nat_add 240
  rw [hhead, ← hilbert_norm_sq] at hsplit
  have hc : ((headCost i s + (tailBound i)^2/241 : ℚ) : ℝ) ≤ (budget i : ℝ) :=
    Rat.cast_le.mpr (energy_audit i s)
  push_cast at hc
  change ‖u‖^2 ≤ _
  have hmass : (∑' k : ℕ, paretoWeight (k+240)) = 1/241 := by linarith only [hm]
  rw [hmass] at hb
  linarith only [hsplit, hb, hc]

private def pairBound : Fin 5 → ℚ := ![0,17/1000,17/1000,17/1000,13/1000]

private theorem coefficient_bound (i : Fin 5) (hi : i ≠ 0) {r : ℕ} (hr : 59 ≤ r) :
    |rowCoefficient (finiteSiteResidual r) i.val| ≤ (pairBound i : ℝ) := by
  have hdata : ∀ j : Fin 5, j ≠ 0 → 0 < scale j ∧ budget j = 4 * scale j * pairBound j := by
    decide +kernel
  obtain ⟨ht, hb⟩ := hdata i hi
  have hb' : (budget i : ℝ) = 4*(scale i : ℝ)*(pairBound i : ℝ) := by exact_mod_cast hb
  apply abs_finiteResidual_coefficient_le_of_trials r i.val
    (show 0 < (scale i : ℝ) by exact_mod_cast ht)
    (signedTrial i true) (signedTrial i false) (signedTrial_mem _ _ hr) (signedTrial_mem _ _ hr)
  · rw [← hb']
    simpa [probe, signedScale] using probe_cost i true
  · rw [← hb']
    simpa [probe, signedScale, sub_eq_add_neg] using probe_cost i false

/-- The complete squared projection error of the first site is at most 1/25 from rank 59. -/
theorem residual_norm_bound {r : ℕ} (hr : 59 ≤ r) :
    ‖finiteSiteResidual r‖^2 ≤ 1/25 := by
  have h := (residual_energy_le_trial r _ _ (signedTrial_mem 0 true hr)).trans (probe_cost 0 true)
  simpa [finiteSiteResidual, probe, signedScale, scale, budget] using h

private theorem square_bound {x b : ℝ} (h : |x| ≤ b) : x^2 ≤ b^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- A single family of eleven legal residues bounds the full diagonal energy at
every rank containing the family. -/
theorem finiteResidual_variance_upper {r : ℕ} (hr : 59 ≤ r) :
    limitingRowVariance (finiteSiteResidual r) ≤ 10439 / 10500000 := by
  have h1 := square_bound (coefficient_bound (1 : Fin 5) (by decide) hr)
  have h2 := square_bound (coefficient_bound (2 : Fin 5) (by decide) hr)
  have h3 := square_bound (coefficient_bound (3 : Fin 5) (by decide) hr)
  have h4 := square_bound (coefficient_bound (4 : Fin 5) (by decide) hr)
  rw [show pairBound 1 = 17/1000 by decide +kernel] at h1
  rw [show pairBound 2 = 17/1000 by decide +kernel] at h2
  rw [show pairBound 3 = 17/1000 by decide +kernel] at h3
  rw [show pairBound 4 = 13/1000 by decide +kernel] at h4
  norm_num at h1 h2 h3 h4
  have ht := (finiteGramDiagonal_remainder r 4).2
  norm_num [finiteGramDiagonal, Finset.sum_range_succ, paretoWeight] at ht
  linarith only [ht, h1, h2, h3, h4, residual_norm_bound hr]

/-- The bound holds uniformly over every physical cutoff once r is at least 59. -/
theorem finiteGramDiagonal_upper {r : ℕ} (hr : 59 ≤ r) (m : ℕ) :
    finiteGramDiagonal r m ≤ 10439 / 10500000 := by
  apply le_trans _ (finiteResidual_variance_upper hr)
  apply sub_nonneg.mp
  rw [(finiteGramDiagonal_remainder r m).1]
  exact div_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by norm_num)

/-- An unconditional fixed upper bound on the actual limiting first-site variance. -/
theorem firstSite_limiting_variance_upper :
    limitingRowVariance firstSiteResidual ≤ 10439 / 10500000 := by
  apply le_of_tendsto (finiteGramDiagonal_tendsto (r := fun j => j) (m := fun j => j)
    tendsto_id tendsto_id)
  filter_upwards [eventually_ge_atTop 59] with r hr
  exact finiteGramDiagonal_upper hr r

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.FirstSiteTrials.firstSite_limiting_variance_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSite_limiting_variance_upper

end FirstSiteTrials
end RiemannResearch.RH.Pareto.OrdinateCosine
