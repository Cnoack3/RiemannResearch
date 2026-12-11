import RiemannResearch.Analysis.PrimeMellinExponentialWindow
import RiemannResearch.Analysis.PrimeMellinMarkReadout
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the largest observed horizontal displacement from window energy

The finite error bounds hold uniformly in the positive Fejér bandwidth.
The extra zero in the finite maximum handles empty cutoffs. Compare the
one-sided Mellin moment and its sample-size correction in `ActualMellinPeak`.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy

open ActualZeroOrdinate ActualZeroCoshMass OrdinateCollisionCertificate ZeroOrdinate

/-- The largest absolute displacement of the observed nontrivial zeros,
with the value zero on an empty prefix. -/
def maxDisplacement (T : ℝ) : ℝ :=
  (insert (0:ℝ) ((cutoff T).image (fun ρ => |ρ.re - 1/2|))).max'
    (Finset.insert_nonempty _ _)

theorem maxDisplacement_spec (T : ℝ) :
    0 ≤ maxDisplacement T ∧
    (∀ ρ ∈ cutoff T, |ρ.re - 1/2| ≤ maxDisplacement T) ∧
    (maxDisplacement T = 0 ∨ ∃ ρ ∈ cutoff T, |ρ.re - 1/2| = maxDisplacement T) := by
  let s := (cutoff T).image (fun ρ => |ρ.re - 1/2|)
  let S := insert (0:ℝ) s
  have hs : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨Finset.le_max' S 0 (Finset.mem_insert_self _ _), ?_, ?_⟩
  · intro ρ hρ
    exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun ρ : ℂ => |ρ.re - 1/2|) hρ))
  · rcases Finset.mem_insert.mp (Finset.max'_mem S hs) with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mp h)

/-- Dropping the Fejér weights costs at most the square of the total charge. -/
theorem windowEnergy_le_mass_sq (s : Finset ℝ) (d : ℝ → ℝ) (hd : ∀ t ∈ s, 0 ≤ d t)
    {R : ℝ} (hR : 0 < R) :
    windowEnergy s d R ≤ (∑ t ∈ s, d t)^2 := by
  classical
  rw [windowEnergy_eq s d hR, Fintype.sum_prod_type, ← Finset.sum_coe_sort s d,
    pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_of_le_one_right (mul_nonneg (hd _ i.property) (hd _ j.property))
  unfold sincSquared
  have h := Real.abs_sinc_le_one (R * ((i:ℝ) - (j:ℝ)) / 2)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Bounding every mark by the peak retains a factor vanishing exactly
when all the observed zeros are on the line. -/
theorem windowEnergy_le_maxDisplacement {A T R u : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hR : 0 < R) :
    windowEnergy (windowHeights 0 T) (jumpExcess A u) R ≤
      ((Ncount 0 T : ℝ) * (Real.cosh (u * maxDisplacement T) - 1)) ^ 2 := by
  have hsum : (∑ t ∈ windowHeights 0 T, jumpExcess A u t) = coshMass T u := by
    have hf : (cutoff T).filter (fun z => 0 ≤ z.im) = cutoff T :=
      Finset.filter_true_of_mem fun _ h => (mem_cutoff.mp h).2.1.le
    rw [windowHeights, hf]
    exact PrimeMellinMarkReadout.totalJumpExcess_eq hA hb T u
  apply (windowEnergy_le_mass_sq _ _ (fun t _ => jumpExcess_nonneg hA hb u t) hR).trans
  rw [hsum]
  apply pow_le_pow_left₀ (coshMass_nonneg T u)
  obtain ⟨hd, hm, _⟩ := maxDisplacement_spec T
  have hc := realSum_mono T (coshDefect u)
    (fun _ => 1 * (Real.cosh (u * maxDisplacement T) - 1)) (fun z hz => by
      rw [one_mul, coshDefect]
      apply sub_le_sub_right
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (hm z hz) (abs_nonneg u))
  rw [realSum_mul_const, realSum_one] at hc
  exact hc

/-- The exponential rate is twice the largest absolute displacement.
The upper and lower constants do not depend on the bandwidth. -/
theorem windowEnergy_growth_bounds {A T R u : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hR : 0 < R) (hu : 0 ≤ u) :
    let E := windowEnergy (windowHeights 0 T) (jumpExcess A u) R
    let x := u * maxDisplacement T
    Real.exp (2*x) / 16 ≤ 1 + E ∧
      1 + E ≤ (1 + (Ncount 0 T : ℝ)^2) * Real.exp (2*x) := by
  let E := windowEnergy (windowHeights 0 T) (jumpExcess A u) R
  let x := u * maxDisplacement T
  change Real.exp (2*x) / 16 ≤ 1 + E ∧
    1 + E ≤ (1 + (Ncount 0 T : ℝ)^2) * Real.exp (2*x)
  obtain ⟨hd, _, hm⟩ := maxDisplacement_spec T
  have hx : 0 ≤ x := mul_nonneg hu hd
  have hn : 0 ≤ E := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (diagonal_le_windowEnergy (windowHeights 0 T) (jumpExcess A u)
      (fun t _ => jumpExcess_nonneg hA hb u t) hR)
  rw [two_mul, Real.exp_add, ← pow_two]
  constructor
  · by_cases h : 4 ≤ Real.exp x
    · rcases hm with hz | ⟨ρ, hρ, he⟩
      · norm_num [x, hz] at h
      · have he' : u * |ρ.re - 1/2| = x := by simp only [he, x]
        have hρ' : 4 ≤ Real.exp (u * |ρ.re - 1/2|) := by rw [he']; exact h
        have hlo := exponential_le_windowEnergy hA hb hR hu hρ hρ'
        rw [he'] at hlo
        change Real.exp x ^ 2 ≤ 16 * E at hlo
        linarith only [hlo]
    · have h4 := pow_le_pow_left₀ (Real.exp_pos x).le (le_of_not_ge h) 2
      linarith only [h4, hn]
  · have hc : Real.cosh x - 1 ≤ Real.exp x := by
      have he := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
      rw [Real.cosh_eq]
      linarith only [he]
    have hupper : E ≤ ((Ncount 0 T : ℝ) * (Real.cosh x - 1))^2 :=
      windowEnergy_le_maxDisplacement hA hb hR
    have he := hupper.trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh x)))
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) 2)
    rw [mul_pow] at he
    have h1 : 1 ≤ Real.exp x ^ 2 := one_le_pow₀ (Real.one_le_exp hx)
    linarith only [he, h1]

/-- A logarithmic readout with explicit lower and upper errors. -/
theorem log_windowEnergy_bounds {A T R u : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hR : 0 < R) (hu : 0 < u) :
    let E := windowEnergy (windowHeights 0 T) (jumpExcess A u) R
    maxDisplacement T - Real.log 16 / (2*u) ≤ Real.log (1+E) / (2*u) ∧
      Real.log (1+E) / (2*u) ≤ maxDisplacement T +
        Real.log (1 + (Ncount 0 T : ℝ)^2) / (2*u) := by
  obtain ⟨hl, hr⟩ := windowEnergy_growth_bounds (T := T) hA hb hR hu.le
  have hp : 0 < Real.exp (2 * (u * maxDisplacement T)) / 16 := by positivity
  have hlow := Real.log_le_log hp hl
  have hhigh := Real.log_le_log (hp.trans_le hl) hr
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlow
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hhigh
  dsimp only
  have h2 : 0 < 2 * u := by positivity
  constructor
  · rw [le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
    linarith only [hlow]
  · rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
    linarith only [hhigh]

/-- Normalizing by the square of the population erases the fixed-frequency
signal unconditionally, uniformly over the choice of positive bandwidth.
This uses the fixed-frequency positive-charge limit, without a prime-side
growth assumption. -/
theorem normalized_windowEnergy_tendsto_zero {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (u : ℝ) {R : ℝ → ℝ}
    (hR : ∀ᶠ T in atTop, 0 < R T) :
    Tendsto (fun T => windowEnergy (windowHeights 0 T) (jumpExcess A u) (R T) /
      (Ncount 0 T : ℝ)^2) atTop (𝓝 0) := by
  have hlim := (PrimeMellinMarkReadout.normalized_jumpExcess_tendsto_zero hA hb u).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hR] with T hr
    apply div_nonneg _ (sq_nonneg _)
    exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (diagonal_le_windowEnergy (windowHeights 0 T) (jumpExcess A u)
        (fun t _ => jumpExcess_nonneg hA hb u t) hr)
  · filter_upwards [hR] with T hr
    have hf : (cutoff T).filter (fun z => 0 ≤ z.im) = cutoff T :=
      Finset.filter_true_of_mem fun _ h => (mem_cutoff.mp h).2.1.le
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hu := windowEnergy_le_mass_sq (windowHeights 0 T) (jumpExcess A u)
      (fun t _ => jumpExcess_nonneg hA hb u t) hr
    rw [windowHeights, hf] at hu ⊢
    exact hu

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
