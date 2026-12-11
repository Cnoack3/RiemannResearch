import RiemannResearch.Analysis.PrimeMellinWindowEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential sensitivity of signed Mellin window energies

For growing frequencies one can test an upper exponential growth rate
instead of absolute decay. The lower bound is uniform in the Fejér bandwidth.
The positive-charge representation is from `PrimeMellinWindowEnergy`.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy

open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps MontgomeryFormFactor

/-- Once the exponential of the scaled displacement reaches four, the
squared mark gives an exponential lower bound at every positive bandwidth. -/
theorem exponential_le_windowEnergy {A T R u : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hR : 0 < R) (hu : 0 ≤ u)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) (he : 4 ≤ Real.exp (u * |ρ.re - 1 / 2|)) :
    Real.exp (u * |ρ.re - 1 / 2|) ^ 2 ≤
      16 * windowEnergy (windowHeights 0 T) (jumpExcess A u) R := by
  classical
  obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
  have hf : ρ ∈ ordinateFiber ρ.im :=
    Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, hp, le_rfl⟩, rfl⟩
  have hw : ρ.im ∈ windowHeights 0 T :=
    Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hp.le⟩, rfl⟩
  have hc : Real.exp (u * |ρ.re - 1 / 2|) ≤ 4 * coshDefect u ρ := by
    have ha : |u * (ρ.re - 1 / 2)| = u * |ρ.re - 1 / 2| := by
      rw [abs_mul, abs_of_nonneg hu]
    rw [coshDefect, ← Real.cosh_abs, ha, Real.cosh_eq]
    linarith only [he, Real.exp_pos (-(u * |ρ.re - 1 / 2|))]
  have hm : (1 : ℝ) ≤ zeroMult ρ := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  have hj : coshDefect u ρ ≤ jumpExcess A u ρ.im := by
    rw [jumpExcess, prime_jump_excess_eq hA hb]
    calc
      _ ≤ singleCharge u ρ := le_mul_of_one_le_left (coshDefect_nonneg u ρ) hm
      _ ≤ _ := Finset.single_le_sum (f := singleCharge u)
        (fun z _ => singleCharge_nonneg u z) hf
  calc
    _ ≤ (4 * jumpExcess A u ρ.im)^2 := pow_le_pow_left₀ (Real.exp_pos _).le
      (hc.trans (mul_le_mul_of_nonneg_left hj (by norm_num))) 2
    _ = 16 * jumpExcess A u ρ.im ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (height_sq_le_windowEnergy hw _
      (fun t _ => jumpExcess_nonneg hA hb u t) hR) (by norm_num)

/-- Cofinal subexponential upper budgets for any growing frequency and height
schedules characterize RH. The bandwidth may be chosen afresh for each test. -/
theorem cofinal_subexponential_windowEnergy_iff_RH {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅)
    {T u : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ R : ℝ, 0 < R ∧
      windowEnergy (windowHeights 0 (T n)) (jumpExcess A (u n)) R <
        Real.exp (u n * ε)) ↔ RiemannHypothesis := by
  have hrh := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hrh.mp
    intro B ρ hρ
    by_contra hoff
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hT.eventually (eventually_ge_atTop B)).and
        (hu.eventually (eventually_ge_atTop (15 / |ρ.re - 1 / 2|))))
    obtain ⟨n, hn, R, hR, hsmall⟩ := h _ hd N
    obtain ⟨hB, hi⟩ := hN n hn
    have hp : 0 ≤ u n := (div_nonneg (by norm_num : (0:ℝ) ≤ 15) hd.le).trans hi
    have he : 16 ≤ Real.exp (u n * |ρ.re - 1 / 2|) := by
      linarith only [(div_le_iff₀ hd).mp hi, Real.add_one_le_exp (u n * |ρ.re - 1 / 2|)]
    have hlow := exponential_le_windowEnergy hA hb hR hp
      (cutoff_subset_of_le hB hρ) ((by norm_num : (4:ℝ) ≤ 16).trans he)
    have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (u n * |ρ.re - 1 / 2|)).le
    nlinarith only [hsmall, hlow, hs]
  · intro h ε _ N
    obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop N).and
      (hu.eventually (eventually_gt_atTop 0))).exists
    refine ⟨n, hn, 1, zero_lt_one, ?_⟩
    rw [(interval_energy_zero_iff hA hb hp.ne' zero_lt_one 0 (T n)).mpr
      (fun ρ hρ _ => hrh.mpr h (T n) ρ hρ)]
    exact Real.exp_pos _

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
