/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TorusGramRate
import RiemannResearch.Analysis.TorusGramUniform
import RiemannResearch.Analysis.TorusGramIdentity
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.FMZTorusTranslation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Logarithmic second spectral moment for moving finite systems

The rank may change at every height. The expansion subtracts the coefficient
corresponding to the current list, so it needs no limiting label distribution.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZQuantitativeEndpoint PrimeTorusHaar

variable {d : ℕ} {I : Type*} [Fintype I]

/-- Translation-independent coefficient in the expansion with factor (log T)². -/
def spectralCoefficient (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) :=
  (2 * Real.pi) ^ 2 * pairSum α k a (fun u => ‖mainMode u‖^2)

open scoped Classical ArithmeticFunction in
/-- Value of the second spectral coefficient for a single difference.
The zero-frequency case has already gone into the Haar matrix. -/
def resonanceWeight (u : ℝ) : ℝ :=
  if u = 0 then 0 else if h : ∃ n : ℕ, |u| = Real.log (n : ℝ) then
    (Λ h.choose : ℝ) ^ 2 / (h.choose : ℝ) else 0

theorem mainMode_sq (u : ℝ) :
    (2 * Real.pi) ^ 2 * ‖mainMode u‖ ^ 2 = resonanceWeight u := by
  classical
  rw [mainMode_vonMangoldt, resonanceWeight]
  split_ifs with h hres
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, div_pow,
      mul_pow (2 * Real.pi) (Real.sqrt _) 2,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hπ : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    rw [← mul_div_assoc, mul_div_mul_left _ _ hπ]
  · simp

theorem spectralCoefficient_eq_vonMangoldt (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) :
    spectralCoefficient α k a = pairSum α k a resonanceWeight := by
  simp only [spectralCoefficient, pairSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mainMode_sq]

open scoped ArithmeticFunction in
theorem resonanceWeight_log (n : ℕ) (hn : 1 < n) :
    resonanceWeight (Real.log (n : ℝ)) = (Λ n : ℝ) ^ 2 / n := by
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have h : ∃ m : ℕ, |Real.log (n : ℝ)| = Real.log (m : ℝ) :=
    ⟨n, abs_of_pos hpos⟩
  rw [resonanceWeight, if_neg hpos.ne', dif_pos h]
  have he : Real.log (n:ℝ) = Real.log (h.choose:ℝ) :=
    (abs_of_pos hpos).symm.trans h.choose_spec
  have hm : 0 < h.choose := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, Real.log_zero] at he
    exact hpos.ne' he
  have hp : 0 < n := lt_trans Nat.zero_lt_one hn
  have hcast : (n : ℝ) = (h.choose : ℝ) := by
    simpa only [Real.exp_log (by exact_mod_cast hp : (0:ℝ) < n),
      Real.exp_log (by exact_mod_cast hm : (0:ℝ) < h.choose)] using congrArg Real.exp he
  rw [show h.choose = n from by exact_mod_cast hcast.symm]

theorem resonanceWeight_neg (u : ℝ) : resonanceWeight (-u) = resonanceWeight u := by
  have he : mainMode (-u) = star (mainMode u) := by
    by_cases h : u = 0 <;> simp [mainMode, orient, h]
  rw [← mainMode_sq, ← mainMode_sq, he, norm_star]

/-- A balanced pair tests exactly half the weight of its unsigned gap. -/
theorem balanced_pair_coefficient (α : Fin d → ℝ) (k : Bool → Mode d) (a : Bool → ℂ)
    (ha : ∀ i, ‖a i‖ ^ 2 = 1 / 2) :
    spectralCoefficient α k a = resonanceWeight (gap α k true false) / 2 := by
  have hz (i : Bool) : gap α k i i = 0 := by simp [gap]
  have hzero : resonanceWeight 0 = 0 := by simp [resonanceWeight]
  rw [spectralCoefficient_eq_vonMangoldt]
  simp only [pairSum, Fintype.sum_bool, ha, hz, hzero, gap_swap α k true false,
    resonanceWeight_neg]
  ring

theorem spectralCoefficient_eq_zero (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) :
    spectralCoefficient α k a = 0 ↔
      ∀ i j, a i ≠ 0 → a j ≠ 0 → mainMode (gap α k i j) = 0 := by
  simp only [spectralCoefficient, pairSum, mul_eq_zero,
    (by positivity : (2 * Real.pi) ^ 2 ≠ 0), false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)]
  constructor
  · intro h i j hi hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp
      (h i (Finset.mem_univ _)) j (Finset.mem_univ _)
    simpa [hi, hj] using h0
  · intro h i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : a i = 0
    · simp [hi]
    by_cases hj : a j = 0
    · simp [hj]
    simp [h i j hi hj]

def secondExcess [DecidableEq I] (α : Fin d → ℝ) (k : I → Mode d)
    (a : I → ℂ) (x : Torus (Fin d)) (T : ℝ) :=
  (∑ i, (empirical_hermitian α k a x T).eigenvalues i ^ 2) -
    (∑ i, (baseline_hermitian α k a x).eigenvalues i ^ 2)

theorem secondExcess_nonneg [DecidableEq I] (α : Fin d → ℝ) (k : I → Mode d)
    (a : I → ℂ) (x : Torus (Fin d)) {T : ℝ} (hn : 0 < Ncount 0 T) :
    0 ≤ secondExcess α k a x T := by
  rw [secondExcess, eigen_sq_eq_trace, eigen_sq_eq_trace,
    trace_sq_eq_hsSq _ (empirical_star α k a x T), trace_sq_eq_hsSq _ (baseline_star α k a x),
    Complex.ofReal_re, Complex.ofReal_re, hsSq_excess α k a x hn]
  unfold hsSq; positivity

private theorem rescale_limit :
    Tendsto (fun T : ℝ => (T * Real.log T / (Ncount 0 T : ℝ)) ^ 2)
      atTop (𝓝 ((2 * Real.pi) ^ 2)) := by
  have h := (tendsto_count_div_mainTerm.inv₀ one_ne_zero).const_mul (2 * Real.pi)
  rw [inv_one, mul_one] at h
  apply (h.pow 2).congr'
  filter_upwards [eventually_count_pos] with T hn
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [inv_div]
  field_simp

/-- At any rank and any translation, the second-order spectral gain has a
moving arithmetic main term. Only an upper bound for the budgets is used. -/
theorem moving_second_moment {L : Type*} (α : Fin d → ℝ) (k : L → Mode d)
    {s : ℝ} (hs : 1 < s) (hlaw : SecondMomentLaw α k s)
    (J : ℝ → Type) [∀ T, Fintype (J T)] [∀ T, DecidableEq (J T)]
    (p : ∀ T, J T → L) (a : ∀ T, J T → ℂ) (x : ℝ → Torus (Fin d))
    {B : ℝ} (hb : ∀ᶠ T in atTop, budget s (k ∘ p T) (a T) ≤ B) :
    Tendsto (fun T : ℝ => (Real.log T) ^ 2 * secondExcess α (k ∘ p T) (a T) (x T) T -
        spectralCoefficient α (k ∘ p T) (a T)) atTop (𝓝 0) := by
  let E := fun T => traceError α (k ∘ p T) (a T) (x T) T
  let H := fun T => pairSum α (k ∘ p T) (a T) (fun u => ‖mainMode u‖^2)
  let R := fun T : ℝ => (T * Real.log T / (Ncount 0 T : ℝ)) ^ 2
  let c := (2 * Real.pi) ^ 2
  let M := 1 / (Real.pi * Real.exp 1)
  have hE : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (B^2 + 1)
    have hd : 0 < δ := by unfold δ; positivity
    filter_upwards [hb, hlaw δ hd] with T hB hT
    rw [Real.dist_eq, sub_zero]
    refine (hT (J T) (p T) (a T) (x T)).trans_lt ?_
    calc
      _ ≤ δ * B^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold budget; positivity) hB 2) hd.le
      _ < δ * (B^2 + 1) := mul_lt_mul_of_pos_left (by linarith) hd
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hH : ∀ᶠ T in atTop, |H T| ≤ M^2 * B^2 := by
    filter_upwards [hb] with T hB
    have hs' : 0 ≤ s := by linarith
    refine (abs_pairSum_le α (k ∘ p T) (a T) (s := s) (δ := M^2)
      (f := fun u => ‖mainMode u‖^2) ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold budget; positivity) hB 2)
        (sq_nonneg _))
    intro i j
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mainMode_le _) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (one_le_cost hs' _) (one_le_cost hs' _))))
  have hR : Tendsto R atTop (𝓝 c) := rescale_limit
  have hRH : Tendsto (fun T => (R T - c) * H T) atTop (𝓝 0) := by
    have hz := (hR.sub_const c).abs.mul_const (M^2 * B^2)
    rw [sub_self, abs_zero, zero_mul] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hH] with T ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have h := (hR.mul hE).add hRH
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0:ℝ)] with T hn ht
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold E
  rw [traceError_eigenvalues]
  change R T * (((Ncount 0 T : ℝ) / T) ^ 2 * secondExcess α (k ∘ p T) (a T) (x T) T - H T) +
    (R T - c) * H T = _ - c * H T
  have hscale : R T * ((Ncount 0 T : ℝ) / T) ^ 2 = (Real.log T) ^ 2 := by
    unfold R; field_simp
  rw [mul_sub, ← mul_assoc, hscale]
  ring

/-- No separation assumption on a positive integer logarithm vector. -/
theorem integer_moving_second_moment (b : Fin d → ℕ) (hb : ∀ i, 0 < b i)
    {s : ℝ} (hs : 1 < s) (J : ℝ → Type) [∀ T, Fintype (J T)] [∀ T, DecidableEq (J T)]
    (k : ∀ T, J T → Mode d) (a : ∀ T, J T → ℂ) (x : ℝ → Torus (Fin d))
    {B : ℝ} (hB : ∀ᶠ T in atTop, budget s (k T) (a T) ≤ B) :
    Tendsto (fun T : ℝ => (Real.log T) ^ 2 *
        secondExcess (logDirection b) (k T) (a T) (x T) T -
        spectralCoefficient (logDirection b) (k T) (a T)) atTop (𝓝 0) :=
  moving_second_moment (logDirection b) id hs (integer_laws b hb hs id).2 J k a x hB

/-- info: 'RiemannResearch.Analysis.OrbitGram.integer_moving_second_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_moving_second_moment

end RiemannResearch.Analysis.OrbitGram
