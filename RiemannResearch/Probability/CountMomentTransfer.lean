import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transferring integer count moments with a single exponential tilt

Point probabilities converging under an eventually bounded generating
function at 2 give convergence of every fixed raw count moment. Finite
Bernoulli spectra have the required exponential estimate in terms of
their mean. The point probabilities may belong to different sample spaces.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Probability.CountMomentTransfer

theorem finite_spectral_pgf_le {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {z : ℝ} (hz : 0 ≤ z) :
    (∏ i, (1 - p i + z * p i)) ≤ Real.exp ((z-1) * ∑ i, p i) := by
  calc
    _ ≤ ∏ i, Real.exp ((z-1) * p i) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg (sub_nonneg.mpr (hp i).2) (mul_nonneg hz (hp i).1)
      · intro i _
        linarith [Real.add_one_le_exp ((z-1) * p i)]
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

/-- Atom convergence plus one bounded exponential tilt suffices for every
polynomial moment. The target sum is finite as well. -/
theorem moments_of_bounded_pgf (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hp : ∀ n k, 0 ≤ p n k) (hq : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k)))
    (Z : ℕ → ℝ) (hZ : ∀ n, HasSum (fun k => (2 : ℝ) ^ k * p n k) (Z n))
    (K : ℝ) (hK : ∀ᶠ n in atTop, Z n ≤ K) (r : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ r * q k) ∧
      Tendsto (fun n => ∑' k : ℕ, (k : ℝ) ^ r * p n k) atTop
        (𝓝 (∑' k : ℕ, (k : ℝ) ^ r * q k)) := by
  let major (k : ℕ) := ((k : ℝ) ^ r * (2 : ℝ)⁻¹ ^ k) * K
  have hm : Summable major :=
    (summable_pow_mul_geometric_of_norm_lt_one r (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)).mul_right K
  have hpt (k : ℕ) := (hq k).const_mul ((k : ℝ) ^ r)
  have hdom : ∀ᶠ n in atTop, ∀ k : ℕ, ‖(k : ℝ) ^ r * p n k‖ ≤ major k := by
    filter_upwards [hK] with n hn k
    have hk := (hZ n).summable.le_tsum k (fun k _ => mul_nonneg (by positivity) (hp n k))
    rw [(hZ n).tsum_eq] at hk
    have hb : p n k ≤ (2 : ℝ)⁻¹ ^ k * K := by
      rw [inv_pow, ← div_eq_inv_mul]
      apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).2
      exact (mul_comm _ _).le.trans (hk.trans hn)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hp n k))]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k : ℝ) ^ r)).trans_eq
      (mul_assoc _ _ _).symm
  constructor
  · apply hm.of_norm_bounded
    intro k
    exact le_of_tendsto (hpt k).norm (hdom.mono (fun n hn => hn k))
  · exact tendsto_tsum_of_dominated_convergence hm hpt hdom

/-- A single atom of positive limiting mass bounds the means from the
half-tilt. The double-tilt then gives the envelope for every count moment.
For a spectral Bernoulli product both tilt bounds follow from 1+x ≤ exp x. -/
theorem moments_of_two_tilts (p : ℕ → ℕ → ℝ) (q mean Z : ℕ → ℝ)
    (hp : ∀ n k, 0 ≤ p n k) (hq : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k)))
    (hatom : ∃ k, 0 < q k)
    (hsmall : ∀ n k, (1 / 2 : ℝ) ^ k * p n k ≤ Real.exp (-(mean n) / 2))
    (hbig : ∀ n, Z n ≤ Real.exp (mean n))
    (hZ : ∀ n, HasSum (fun k => (2 : ℝ) ^ k * p n k) (Z n)) (r : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ r * q k) ∧
      Tendsto (fun n => ∑' k : ℕ, (k : ℝ) ^ r * p n k) atTop
        (𝓝 (∑' k : ℕ, (k : ℝ) ^ r * q k)) := by
  obtain ⟨k, hk⟩ := hatom
  let a := (1 / 2 : ℝ) ^ k * (q k / 2)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  apply moments_of_bounded_pgf p q hp hq Z hZ (Real.exp (-2 * Real.log a)) _ r
  filter_upwards [(hq k).eventually_const_lt (show q k / 2 < q k by linarith)] with n hn
  have hh : a ≤ Real.exp (-(mean n) / 2) :=
    (mul_le_mul_of_nonneg_left hn.le (by positivity)).trans (hsmall n k)
  have hl := (Real.log_le_iff_le_exp ha).2 hh
  exact (hbig n).trans (Real.exp_le_exp.mpr (by linarith))

end RiemannResearch.Probability.CountMomentTransfer
