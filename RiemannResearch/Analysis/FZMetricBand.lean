import RiemannResearch.Analysis.FZWeightedSignal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# A summable frequency bound on the exponential grid

The exceptional set in the frequency variable is independent of the
circle center. Every mode in the packet is controlled simultaneously.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

def gridHeight (n : ℕ) := Real.exp (8 * (n : ℝ))

theorem gridHeight_tendsto : Tendsto gridHeight atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))

def bandTerm (c : ℝ) (n j k : ℕ) (α : ℝ) : ℝ :=
  if j = k then 0 else markEnergy (gridHeight n) c ((j : ℤ) - k) α / gridHeight n ^ 2

def bandEnergy (c : ℝ) (n : ℕ) (α : ℝ) :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, bandTerm c n j k α

theorem bandTerm_nonneg (c : ℝ) (n j k : ℕ) (α : ℝ) : 0 ≤ bandTerm c n j k α := by
  unfold bandTerm markEnergy
  split <;> positivity

theorem bandTerm_integrable (c : ℝ) (n j k : ℕ) : Integrable (bandTerm c n j k) := by
  unfold bandTerm
  by_cases h : j = k
  · simp [h]
  · simpa [h] using
      (markEnergy_integrable (gridHeight n) c ((j : ℤ) - k)).div_const (gridHeight n ^ 2)

theorem bandEnergy_nonneg (c : ℝ) (n : ℕ) (α : ℝ) : 0 ≤ bandEnergy c n α :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => bandTerm_nonneg c n j k α

theorem bandEnergy_integrable (c : ℝ) (n : ℕ) : Integrable (bandEnergy c n) :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    bandTerm_integrable c n j k

theorem bandEnergy_summable {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    Summable fun n : ℕ => ∫ α, bandEnergy c n α := by
  obtain ⟨B, hB, hE⟩ := markEnergy_integral hc
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_pow_mul_exp_neg_nat_mul 4 (show 0 < 8 * (1-c) by linarith)).mul_left
      (B * 64))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [gridHeight_tendsto.eventually hE] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (bandEnergy_nonneg c n))]
  let M := B * Real.log (gridHeight n) ^ 2 * gridHeight n *
    Real.exp (c * Real.log (gridHeight n)) / gridHeight n ^ 2
  have ht : 0 < gridHeight n := Real.exp_pos _
  have hM (j k : ℕ) : (∫ α, bandTerm c n j k α) ≤ M := by
    by_cases hj : j = k
    · simp only [bandTerm, hj, if_true, integral_zero]
      unfold M
      positivity
    simp only [bandTerm, hj, if_false, integral_div]
    exact div_le_div_of_nonneg_right (hn _ (by omega)) (sq_nonneg _)
  calc
    _ ≤ ∑ _j ∈ Finset.range n, ∑ _k ∈ Finset.range n, M := by
      unfold bandEnergy
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => bandTerm_integrable c n j k))]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => bandTerm_integrable c n j k)]
      exact Finset.sum_le_sum fun k _ => hM j k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, M, gridHeight, Real.log_exp]
      rw [show -(8 * (1-c)) * (n : ℝ) = c * (8 * n) - 8 * n by ring, Real.exp_sub]
      field_simp
      ring

theorem bandEnergy_ae {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᵐ α : ℝ, Summable (fun n => bandEnergy c n α) := by
  let f := fun (n : ℕ) (α : ℝ) => ENNReal.ofReal (bandEnergy c n α)
  have hf (n : ℕ) : AEMeasurable (f n) volume :=
    (bandEnergy_integrable c n).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ α, ∑' n, f n α) ≠ ⊤ := by
    rw [lintegral_tsum hf]
    have he (n : ℕ) : (∫⁻ α, f n α) = ENNReal.ofReal (∫ α, bandEnergy c n α) :=
      (ofReal_integral_eq_lintegral_ofReal (bandEnergy_integrable c n)
        (Eventually.of_forall (bandEnergy_nonneg c n))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (bandEnergy_nonneg c n))
      (bandEnergy_summable hc hc')]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf) hfin] with α hα
  have hh := ENNReal.summable_toReal hα.ne
  simpa only [f, ENNReal.toReal_ofReal (bandEnergy_nonneg c _ _)] using hh

/-- A uniform bound on every nonconstant frequency in the square packet. -/
def GoodBand (α c : ℝ) (n : ℕ) : Prop :=
  ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, j ≠ k →
    ‖markSignal (gridHeight n) c ((j : ℤ) - k) α‖ ≤ gridHeight n

theorem goodBand_ae {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᵐ α : ℝ, ∀ᶠ n : ℕ in atTop, GoodBand α c n := by
  filter_upwards [bandEnergy_ae hc hc'] with α hα
  filter_upwards [hα.tendsto_atTop_zero.eventually_lt_const (Real.exp_pos (-2 * |α|))]
    with n hn
  intro j hj k hk hjk
  have he : bandTerm c n j k α ≤ bandEnergy c n α :=
    (Finset.single_le_sum (f := fun b => bandTerm c n j b α)
      (fun b _ => bandTerm_nonneg c n j b α) hk).trans
    (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range n, bandTerm c n a b α)
      (fun a _ => Finset.sum_nonneg fun b _ => bandTerm_nonneg c n a b α) hj)
  have ht : 0 < gridHeight n := Real.exp_pos _
  have h := he.trans hn.le
  rw [bandTerm, if_neg hjk, markEnergy, div_le_iff₀ (by positivity)] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h (Real.exp_pos _)) ht.le

/-- info: 'RiemannResearch.Analysis.FZInterval.goodBand_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goodBand_ae

end RiemannResearch.Analysis.FZInterval
