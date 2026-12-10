import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Fourier pairings and their extremizers

Finite and countable weighted Cauchy–Schwarz estimates and the conjugate
coefficient witness for the signed row. Source: the quantitative FMZ endpoint note.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Fourier

/-- Finite form used both for absolute multipliers and for signed-mode norms. -/
theorem weighted_finset_bound {ι : Type*} (s : Finset ι) (f q w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hterm : ∀ i ∈ s, 0 ≤ f i * q i) :
    ∑ i ∈ s, f i * q i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2 * w i) * Real.sqrt (∑ i ∈ s, q i ^ 2 / w i) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => f i * q i) (f := fun i => f i ^ 2 * w i)
    (g := fun i => q i ^ 2 / w i)
    (fun i _ => mul_nonneg (sq_nonneg _) (hw i).le)
    (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (by
      intro i hi
      apply le_of_eq
      field_simp [(hw i).ne'])
  have hleft : 0 ≤ ∑ i ∈ s, f i ^ 2 * w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i).le
  calc
    _ = Real.sqrt ((∑ i ∈ s, f i * q i)^2) := (Real.sqrt_sq (Finset.sum_nonneg hterm)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_mul hleft _

/-- One reusable infinite Schwarz inequality. The second input is an inverse
weight multiplier sum, completely explicit in the frequency vector and cutoff. -/
theorem weighted_tsum_bound {ι : Type*} (f q w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hterm : ∀ i, 0 ≤ f i * q i)
    (he : Summable fun i => f i ^ 2 * w i) (hb : Summable fun i => q i ^ 2 / w i) :
    (∑' i, f i * q i) ≤
      Real.sqrt (∑' i, f i ^ 2 * w i) * Real.sqrt (∑' i, q i ^ 2 / w i) := by
  apply Real.tsum_le_of_sum_le hterm
  intro s
  refine (weighted_finset_bound s f q w hw (fun i _ => hterm i)).trans ?_
  exact mul_le_mul
    (Real.sqrt_le_sqrt (he.sum_le_tsum s fun i _ => mul_nonneg (sq_nonneg _) (hw i).le))
    (Real.sqrt_le_sqrt (hb.sum_le_tsum s fun i _ => div_nonneg (sq_nonneg _) (hw i).le))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The unnormalized Riesz witness for a complex-linear signed row. Scaling
by the square root of its energy gives a unit vector whenever that energy is
positive. This also works for the actual centered row at a single height. -/
def dualWitness {ι : Type*} (z : ι → ℂ) (w : ι → ℝ) (i : ι) : ℂ :=
  star (z i) / (w i : ℂ)

theorem dualWitness_energy {ι : Type*} (z : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (i : ι) :
    ‖dualWitness z w i‖^2 * w i = ‖z i‖^2 / w i := by
  rw [dualWitness, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i)]
  field_simp [(hw i).ne']

theorem dualWitness_pair {ι : Type*} (z : ι → ℂ) (w : ι → ℝ) :
    (∑' i, dualWitness z w i * z i) = ((∑' i, ‖z i‖^2 / w i : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [dualWitness, div_mul_eq_mul_div, Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

theorem summable_norm_mul_of_weighted_energy {ι : Type*} (a z : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (he : Summable fun i => ‖a i‖ ^ 2 * w i)
    (hz : Summable fun i => ‖z i‖ ^ 2 / w i) : Summable fun i => ‖a i‖ * ‖z i‖ := by
  apply (he.add hz).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul_iff_of_pos_right (hw i)).mp
  calc
    _ ≤ ‖a i‖^2 * w i * w i + ‖z i‖^2 := by
      nlinarith only [sq_nonneg (‖a i‖ * w i - ‖z i‖),
        mul_nonneg (mul_nonneg (norm_nonneg (a i)) (norm_nonneg (z i))) (hw i).le]
    _ = (‖a i‖^2 * w i + ‖z i‖^2 / w i)*w i := by
      rw [add_mul, div_mul_cancel₀ _ (hw i).ne']

/-- Weighted dual upper bound for genuine signed mode data. Use dualWitness_pair
for the reverse bound after normalization by the weighted norm of the row. -/
theorem signed_row_bound {ι : Type*} (a z : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (he : Summable fun i => ‖a i‖^2 * w i) (hz : Summable fun i => ‖z i‖^2 / w i) :
    ‖∑' i, a i * z i‖ ≤ Real.sqrt (∑' i, ‖a i‖^2 * w i) *
      Real.sqrt (∑' i, ‖z i‖^2 / w i) := by
  have hs := summable_norm_mul_of_weighted_energy a z w hw he hz
  have htriangle : ‖∑' i, a i * z i‖ ≤ ∑' i, ‖a i‖ * ‖z i‖ :=
    tsum_of_norm_bounded hs.hasSum (fun i => (norm_mul (a i) (z i)).le)
  exact htriangle.trans (weighted_tsum_bound (fun i => ‖a i‖) (fun i => ‖z i‖) w hw
    (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) he hz)

/-- Values of a complex Fourier pairing on the closed unit ball for the
squared energy weight. The summability condition is part of the domain. -/
def unitPairingValues {ι : Type*} (z : ι → ℂ) (w : ι → ℝ) : Set ℝ :=
  {r | ∃ a : ι → ℂ, (Summable fun i => ‖a i‖ ^ 2 * w i) ∧
    (∑' i, ‖a i‖ ^ 2 * w i) ≤ 1 ∧ ‖∑' i, a i * z i‖ = r}

/-- The optimal bound is attained, including when the row vanishes. -/
theorem isGreatest_unitPairingValues {ι : Type*} (z : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Summable fun i => ‖z i‖ ^ 2 / w i) :
    IsGreatest (unitPairingValues z w) (Real.sqrt (∑' i, ‖z i‖ ^ 2 / w i)) := by
  let D := ∑' i, ‖z i‖ ^ 2 / w i
  let V := Real.sqrt D
  have hD : 0 ≤ D := tsum_nonneg fun i => div_nonneg (sq_nonneg _) (hw i).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hsq : V ^ 2 = D := Real.sq_sqrt hD
  refine ⟨?_, ?_⟩
  · by_cases h : D = 0
    · refine ⟨fun _ => 0, by simp, by simp, ?_⟩
      change ‖∑' i, (0 : ℂ) * z i‖ = Real.sqrt D
      simp [h]
    · have hpos : 0 < V := Real.sqrt_pos.2 (lt_of_le_of_ne hD (Ne.symm h))
      let a := fun i => dualWitness z w i / (V : ℂ)
      have he (i : ι) : ‖a i‖ ^ 2 * w i = (‖z i‖ ^ 2 / w i) / V ^ 2 := by
        dsimp only [a]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hV, div_pow, ← dualWitness_energy z w hw i]
        ring
      refine ⟨a, (hz.div_const _).congr (fun i => (he i).symm), ?_, ?_⟩
      · simp_rw [he]
        rw [tsum_div_const, hsq]
        exact (div_self h).le
      · change ‖∑' i, (dualWitness z w i / (V : ℂ)) * z i‖ = V
        simp_rw [div_mul_eq_mul_div]
        rw [tsum_div_const, dualWitness_pair, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD, abs_of_nonneg hV]
        apply (div_eq_iff hpos.ne').2
        exact hsq.symm.trans (sq V)
  · rintro r ⟨a, ha, he, rfl⟩
    refine (signed_row_bound a z w hw ha hz).trans ?_
    calc
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right (by simpa using Real.sqrt_le_sqrt he) hV
      _ = _ := one_mul V

end RiemannResearch.Fourier
