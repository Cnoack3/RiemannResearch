/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Two-term energies on genuine blocks of consecutive zero occurrences

We use the characteristic-function convention exp(i u·x). Uniform valid
starts have mass one. The count-normalized transform in ActualPrimeGapBlocks
has mass (N-d)/N. For the sine Palm interpretation see Arias de Reyna and
Rodgers, arXiv:2311.13441, Section 5.2. The actual critical Fourier limits
are explicit arithmetic obligations.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate MontgomeryPositiveGap

/-- Phase of the original consecutive block at the specified physical frequencies. -/
def blockPhase {d : ℕ} (T : ℝ) (u : Fin d → ℝ) (j : ℕ) : ℂ :=
  OrdinateLagPhase.phase 1 (∑ r : Fin d, u r * cutoffGap T (j+r.val))

/-- Characteristic function for a uniformly sampled valid start. -/
def validBlockTransform {d : ℕ} (T : ℝ) (u : Fin d → ℝ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - d), blockPhase T u j) / ((Ncount 0 T - d : ℕ) : ℂ)

/-- Energy of the two terms 1 and -q times the block character. -/
def twoTermBlockEnergy {d : ℕ} (T : ℝ) (u : Fin d → ℝ) (q : ℂ) : ℝ :=
  (∑ j ∈ Finset.range (Ncount 0 T - d), ‖1 - q * blockPhase T u j‖^2) /
    ((Ncount 0 T - d : ℕ) : ℝ)

theorem validBlockTransform_eq {T : ℝ} {d : ℕ} (h : d < Ncount 0 T) (u : Fin d → ℝ) :
    validBlockTransform T u = gapBlockTransform T u / (validFraction T d : ℂ) := by
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt h).ne'
  simp only [validBlockTransform, gapBlockTransform, blockPhase, validFraction, Complex.ofReal_div,
    Complex.ofReal_natCast]
  exact (div_div_div_cancel_right₀ hn _ _).symm

theorem twoTermBlockEnergy_eq {T : ℝ} {d : ℕ} (h : d < Ncount 0 T) (u : Fin d → ℝ) (q : ℂ) :
    twoTermBlockEnergy T u q = 1 + ‖q‖^2 - 2 * (q * validBlockTransform T u).re := by
  let J := Ncount 0 T - d
  have hJ : (J : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt h).ne'
  have hrow (j : ℕ) : ‖1-q*blockPhase T u j‖^2 = 1 + ‖q‖^2 - 2*(q*blockPhase T u j).re := by
    have hz : ‖blockPhase T u j‖ = 1 := OrdinateLagPhase.norm_phase ..
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq, hz]
  have hre : (q * validBlockTransform T u).re =
      (∑ j ∈ Finset.range J, (q * blockPhase T u j).re) / (J : ℝ) := by
    unfold validBlockTransform
    rw [← mul_div_assoc, Finset.mul_sum]
    change ((∑ j ∈ Finset.range J, q * blockPhase T u j) / ((J : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, Complex.re_sum]
  rw [hre]
  simp only [twoTermBlockEnergy, hrow, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, J]
  field_simp [show ((Ncount 0 T - d : ℕ) : ℝ) ≠ 0 from hJ]

/-- The probes |1-z|² and |1+i z|² measure the two signed Fourier components. -/
theorem twoTermBlockEnergy_re_im {T : ℝ} {d : ℕ} (h : d < Ncount 0 T) (u : Fin d → ℝ) :
    twoTermBlockEnergy T u 1 = 2 - 2*(validBlockTransform T u).re ∧
    twoTermBlockEnergy T u (-Complex.I) = 2 - 2*(validBlockTransform T u).im := by
  constructor <;> rw [twoTermBlockEnergy_eq h]
  · norm_num
  · simp [Complex.mul_re]
    ring

/-- Exact energy of the endpoint prime characters for any signed order vector. -/
theorem twoTerm_primeGapBlock_energy {T : ℝ} {d : ℕ} (h : d < Ncount 0 T)
    (p : Nat.Primes) (k : Fin d → ℤ) (q : ℂ) :
    twoTermBlockEnergy T (fun r => (k r : ℝ) * Real.log (p : ℕ)) q =
      1 + ‖q‖^2 - 2 * (q * (primeGapBlock T p k / (validFraction T d : ℂ))).re := by
  rw [twoTermBlockEnergy_eq h, validBlockTransform_eq h, primeGapBlock_eq]

def roundedBlockFrequencies {d : ℕ} (p : Nat.Primes) (T : ℝ) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  fun r => (roundedOrder (Real.log (p : ℕ)) (Real.log T / (2*Real.pi) * ξ r) : ℝ) * Real.log (p : ℕ)

theorem rounded_validBlockTransform_error {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (h : d < Ncount 0 T)
    (p : Nat.Primes) (ξ : Fin d → ℝ) :
    ‖validBlockTransform T (roundedBlockFrequencies p T ξ) -
      validBlockTransform T (fun r => Real.log T / (2*Real.pi) * ξ r)‖ ≤
        (d : ℝ) * (Real.log (p : ℕ) / 2) * T / ((Ncount 0 T - d : ℕ) : ℝ) := by
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have hJ : 0 < ((Ncount 0 T - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  have hf : 0 < validFraction T d := div_pos hJ hN
  have hh := roundedPrimeGapBlock_error hT p ξ
  rw [roundedPrimeGapBlock, primeGapBlock_eq] at hh
  rw [validBlockTransform_eq h, validBlockTransform_eq h, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
  exact (div_le_div_of_nonneg_right hh hf.le).trans_eq (by
    unfold validFraction
    field_simp [hN.ne', hJ.ne'])

private theorem fixedBlockFraction (d : ℕ) :
    Tendsto (fun T => validFraction T d) atTop (𝓝 1) :=
  validFraction_tendsto (fun _ => d) (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

private theorem validRounded_sub_unfolded (d : ℕ) (p : Nat.Primes) (ξ : Fin d → ℝ) :
    Tendsto (fun T => validBlockTransform T (roundedBlockFrequencies p T ξ) -
      validBlockTransform T (fun r => Real.log T / (2*Real.pi) * ξ r)) atTop (𝓝 0) := by
  have hf := fixedBlockFraction d
  have hh := (tendsto_height_div_zero_count.div hf one_ne_zero).const_mul
    ((d : ℝ) * (Real.log (p : ℕ) / 2))
  simp only [zero_div, mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [valid_eventually (fun _ => d) hf, eventually_count_pos,
    eventually_ge_atTop (0 : ℝ)] with T hJ hN hT
  have hd : d < Ncount 0 T := by omega
  apply (rounded_validBlockTransform_error hT hd p ξ).trans_eq
  simp only [Pi.div_apply, validFraction]
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj : ((Ncount 0 T - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp [hn,hj]

/-- Both energies converge to the specified values exactly when the
physical unfolded block character converges to the specified complex value. -/
theorem critical_block_energies_iff (p : Nat.Primes) {d : ℕ} (ξ : Fin d → ℝ) (z : ℂ) :
    (Tendsto (fun T => twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) 1)
      atTop (𝓝 (2-2*z.re)) ∧
     Tendsto (fun T => twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) (-Complex.I))
      atTop (𝓝 (2-2*z.im))) ↔
    Tendsto (fun T => validBlockTransform T (fun r => Real.log T / (2*Real.pi) * ξ r))
      atTop (𝓝 z) := by
  let Z := fun T => validBlockTransform T (roundedBlockFrequencies p T ξ)
  have hev := valid_eventually (fun _ => d) (fixedBlockFraction d)
  have he : ∀ᶠ T : ℝ in atTop,
      twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) 1 = 2 - 2*(Z T).re ∧
      twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) (-Complex.I) = 2 - 2*(Z T).im :=
    hev.mono fun T h => twoTermBlockEnergy_re_im (by omega) _
  have hd := validRounded_sub_unfolded d p ξ
  constructor
  · rintro ⟨hr,hi⟩
    have recover (f : ℝ → ℝ) (b : ℝ) (h : Tendsto (fun T => 2-2*f T) atTop (𝓝 (2-2*b))) :
        Tendsto f atTop (𝓝 b) := by
      have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub h
      have halg (x : ℝ) : (2 - (2 - 2*x)) / 2 = x := by ring
      simpa only [halg] using ht.div_const 2
    have hre := recover _ _ (hr.congr' (he.mono fun _ h => h.1))
    have him := recover _ _ (hi.congr' (he.mono fun _ h => h.2))
    have hz : Tendsto Z atTop (𝓝 z) := by
      have H := ((Complex.continuous_ofReal.tendsto _).comp hre).add
        (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
      simpa only [Function.comp_apply, Complex.re_add_im] using H
    simpa only [sub_sub_cancel, sub_zero, Z] using hz.sub hd
  · intro h
    have hz : Tendsto Z atTop (𝓝 z) := by simpa only [Z, sub_add_cancel, zero_add] using hd.add h
    constructor
    · exact ((tendsto_const_nhds (x := (2 : ℝ))).sub
        (((Complex.continuous_re.tendsto _).comp hz).const_mul 2)).congr' (he.mono fun _ h => h.1.symm)
    · exact ((tendsto_const_nhds (x := (2 : ℝ))).sub
        (((Complex.continuous_im.tendsto _).comp hz).const_mul 2)).congr' (he.mono fun _ h => h.2.symm)

/-- Number of valid starting ranks whose kth forward neighbor lies more than
`R` mean spacings away, using the height-cutoff unfolding. -/
def forwardSpacingTailCount (T : ℝ) (k : ℕ) (R : ℝ) : ℕ :=
  ((Finset.range (Ncount 0 T - k)).filter fun j =>
    R < unfoldingScale T * (cutoffOrdinate T (j + k) - cutoffOrdinate T j)).card

/-- Every valid lag is a sum of adjacent gaps. Across all starts each gap
appears at most k times, including when several labels have the same height. -/
theorem forwardSpacingTailCount_mul_le {T : ℝ} (hT : 1 ≤ T)
    (hN : 0 < Ncount 0 T) (k : ℕ) (R : ℝ) :
    (forwardSpacingTailCount T k R : ℝ) * R ≤
      (k : ℝ) * T * unfoldingScale T := by
  classical
  let J := Ncount 0 T - k
  let g := fun j => cutoffOrdinate T (j + k) - cutoffOrdinate T j
  let A := (Finset.range J).filter fun j => R < unfoldingScale T * g j
  have hs : 0 ≤ unfoldingScale T := div_nonneg (Real.log_nonneg hT) (by positivity)
  have hg (j : ℕ) : 0 ≤ g j :=
    sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_add_right j k))
  have hsum : (∑ j ∈ Finset.range J, g j) ≤ (k : ℝ) * T := by
    have h := OrdinateLagPhase.lag_gap_sum_le (cutoffOrdinate T) (cutoffOrdinate_monotone T) J k
    have hlow := (cutoffOrdinate_bounds hN).1
    have hhi := cutoffOrdinate_le T (J + k)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k))
  change (A.card : ℝ) * R ≤ _
  calc
    (A.card : ℝ) * R = ∑ j ∈ A, R := by simp
    _ ≤ ∑ j ∈ A, unfoldingScale T * g j :=
      Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
    _ ≤ ∑ j ∈ Finset.range J, unfoldingScale T * g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg hs (hg j))
    _ = unfoldingScale T * ∑ j ∈ Finset.range J, g j := (Finset.mul_sum ..).symm
    _ ≤ (k : ℝ) * T * unfoldingScale T := (mul_le_mul_of_nonneg_left hsum hs).trans_eq (by ring)

/-- Uniform sampling among the valid starts yields an eventual tail bound
by every constant strictly larger than k/R. -/
theorem eventually_forwardSpacingTailFraction_lt (k : ℕ) {R C : ℝ}
    (hR : 0 < R) (hC : (k : ℝ) / R < C) :
    ∀ᶠ T : ℝ in atTop,
      (forwardSpacingTailCount T k R : ℝ) / ((Ncount 0 T - k : ℕ) : ℝ) < C := by
  have hv := fixedBlockFraction k
  have hm : Tendsto (fun T : ℝ => (T * Real.log T / (2 * Real.pi)) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) := by simpa using tendsto_count_div_mainTerm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hlim := ((hm.div hv (by norm_num : (1 : ℝ) ≠ 0)).const_mul ((k : ℝ) / R))
  simp only [Pi.div_apply, div_one, mul_one] at hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    valid_eventually (fun _ => k) hv, hlim.eventually (gt_mem_nhds hC)]
    with T hT hN hJ hbound
  have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
  have hj : 0 < ((Ncount 0 T - k : ℕ) : ℝ) := by exact_mod_cast hJ
  refine lt_of_le_of_lt ?_ hbound
  apply (div_le_iff₀ hj).2
  have hcancel :
      ((k : ℝ) / R * (((T * Real.log T / (2 * Real.pi)) / (Ncount 0 T : ℝ)) /
        validFraction T k)) * ((Ncount 0 T - k : ℕ) : ℝ) =
        ((k : ℝ) * T * unfoldingScale T) / R := by
    unfold validFraction unfoldingScale
    field_simp [hn.ne', hj.ne', hR.ne', Real.pi_ne_zero] <;> ring
  rw [hcancel]
  exact (le_div_iff₀ hR).2 (forwardSpacingTailCount_mul_le hT.le hN k R)

/-- Empirical law of the unfolded gap vector, with the same finite valid-start ranks. -/
def unfoldedBlockLaw (T : ℝ) (d : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  rankLaw (Ncount 0 T - d) (fun j => WithLp.toLp 2
    (fun r : Fin d => (Real.log T / (2*Real.pi)) * cutoffGap T (j+r.val)))

theorem charFun_unfoldedBlockLaw {T : ℝ} {d : ℕ} (h : d < Ncount 0 T)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (unfoldedBlockLaw T d : Measure _) ξ =
      validBlockTransform T (fun r => Real.log T / (2*Real.pi) * ξ r) := by
  rw [charFun, unfoldedBlockLaw, integral_rankLaw (Nat.sub_pos_of_lt h)]
  simp only [validBlockTransform, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [blockPhase, OrdinateLagPhase.phase, one_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mul_comm Complex.I]
  congr 2
  apply congrArg ((↑) : ℝ → ℂ)
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- Lévy's continuity criterion for actual blocks along any heights tending to infinity.
The target may be the law of the first d gaps of the sine Palm process. -/
theorem unfoldedBlockLaw_tendsto_iff (d : ℕ) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n => unfoldedBlockLaw (T n) d) atTop (𝓝 μ) ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d), Tendsto (fun n => validBlockTransform (T n)
        (fun r => Real.log (T n) / (2*Real.pi) * ξ r)) atTop (𝓝 (charFun (μ : Measure _) ξ)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  apply forall_congr'
  intro ξ
  apply tendsto_congr'
  filter_upwards [hT.eventually (valid_eventually (fun _ => d) (fixedBlockFraction d))] with n hn
  exact charFun_unfoldedBlockLaw (by omega) ξ


/-- Real-height weak convergence is equivalent to both rounded energy limits
at every frequency. All quantifiers refer to one fixed block length. -/
theorem unfoldedBlockLaw_iff_critical_energies (p : Nat.Primes) (d : ℕ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun T => unfoldedBlockLaw T d) atTop (𝓝 μ) ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        let z := charFun (μ : Measure _) ξ
        Tendsto (fun T => twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) 1) atTop (𝓝 (2-2*z.re)) ∧
        Tendsto (fun T => twoTermBlockEnergy T (roundedBlockFrequencies p T ξ) (-Complex.I)) atTop
          (𝓝 (2-2*z.im)) := by
  constructor
  · intro h ξ
    apply (critical_block_energies_iff p ξ _).2
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro x hx
    exact (unfoldedBlockLaw_tendsto_iff d x hx μ).1 (h.comp hx) ξ
  · intro h
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro x hx
    apply (unfoldedBlockLaw_tendsto_iff d x hx μ).2
    intro ξ
    exact ((critical_block_energies_iff p ξ _).1 (h ξ)).comp hx

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.twoTermBlockEnergy_re_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoTermBlockEnergy_re_im

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.eventually_forwardSpacingTailFraction_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_forwardSpacingTailFraction_lt

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.unfoldedBlockLaw_iff_critical_energies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedBlockLaw_iff_critical_energies

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
