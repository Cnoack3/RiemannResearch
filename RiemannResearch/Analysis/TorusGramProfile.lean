/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.TorusGramUniform
import RiemannResearch.Analysis.TorusGramIdentity
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.PrimeTorusFourierSeries
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Fixed profiles on infinite label sets

Uniformity over every admissible amplitude list and convergence for a single
list have different quantifiers. For a fixed list the exact obstruction is
the *squared pair mass* of the punctured window. The sum defining the
Hilbert–Schmidt error is proved summable before any limit is taken.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZQuantitativeEndpoint PrimeTorusHaar

variable {d : ℕ} {ι : Type*}

theorem summable_square_error (u : ι → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : Summable b) {T : ℝ} (ht : 0 < T) :
    Summable fun i => b i * ‖signedMode T (u i)‖ ^ 2 := by
  apply (h.mul_right (((Ncount 0 T : ℝ) / T + 1 / (Real.pi * Real.exp 1)) ^ 2)).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb i) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (norm_ordinateMode_le ht _) (norm_mainMode_le _))) 2)
    (hb i)

/-- Reduction for any positive envelope that dominates outside the near-zero window. -/
theorem square_error_iff_of_window (v w b : ι → ℝ)
    (hw1 : ∀ i, 1 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (he : Summable fun i => b i * (w i) ^ 2)
    {A : ℝ} (hA : 0 ≤ A) (hup : ∀ᶠ T : ℝ in atTop, ∀ i,
      ‖signedMode T (v i)‖ ≤ w i +
        if 0 < |v i| ∧ |v i| ≤ Real.exp (-(Real.log T / 4)) then A * Real.log T else 0) :
    Tendsto (fun T : ℝ => ∑' i, b i * ‖signedMode T (v i)‖ ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass v b X) atTop (𝓝 0) := by
  have hw0 i : 0 ≤ w i := zero_le_one.trans (hw1 i)
  have hsum : Summable b := Summable.of_nonneg_of_le hb
    (fun i => le_mul_of_one_le_right (hb i) (one_le_pow₀ (hw1 i))) he
  have hnear (X : ℝ) :
      Summable fun i => if 0 < |v i| ∧ |v i| ≤ Real.exp (-X) then b i else 0 := by
    apply Summable.of_nonneg_of_le _ _ hsum
    · intro i; split_ifs <;> first | exact hb i | exact le_rfl
    · intro i; split_ifs <;> first | exact hb i | exact le_rfl
  constructor
  · intro h
    obtain ⟨c, hc, hlow⟩ := signed_window_lower
    have hl : Tendsto (fun X : ℝ =>
        (∑' i, b i * ‖signedMode (Real.exp X) (v i)‖ ^ 2) / c^2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using
        (h.comp Real.tendsto_exp_atTop).div_const (c^2)
    apply squeeze_zero' _ _ hl
    · exact Eventually.of_forall fun X => mul_nonneg (sq_nonneg _) (tsum_nonneg fun i => by
        split_ifs <;> first | exact hb i | exact le_rfl)
    filter_upwards [hlow, eventually_ge_atTop (0:ℝ)] with X hx hX
    rw [le_div_iff₀ (by positivity : 0 < c^2), mul_comm _ (c^2), ← mul_assoc, nearZeroMass,
      ← tsum_mul_left]
    refine ((hnear X).mul_left _).tsum_le_tsum (fun i => ?_)
      (summable_square_error v hb hsum (Real.exp_pos X))
    split_ifs with hi
    · rw [mul_comm _ (b i), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hx _ hi.1 hi.2) 2) (hb i)
    · rw [mul_zero]; exact mul_nonneg (hb i) (sq_nonneg _)
  · intro h
    let D := fun T i => b i * (min ‖signedMode T (v i)‖ (w i)) ^ 2
    have hd (T i) : ‖D T i‖ ≤ b i * (w i) ^ 2 := by
      unfold D
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb i) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min (norm_nonneg _) (hw0 i))
        (min_le_right ..) 2) (hb i)
    have ht : Tendsto (fun T : ℝ => ∑' i, D T i) atTop (𝓝 (∑' _ : ι, (0:ℝ))) := by
      apply tendsto_tsum_of_dominated_convergence he _ (Eventually.of_forall hd)
      intro i
      have ht' : Tendsto (fun T => ‖signedMode T (v i)‖) atTop (𝓝 0) := by
        simpa [signedMode] using ((ordinateMode_limit (v i)).sub_const (mainMode (v i))).norm
      simpa [min_eq_left (hw0 i)] using
        ((ht'.min (tendsto_const_nhds (x := w i))).pow 2).const_mul (b i)
    simp only [tsum_zero] at ht
    have hX : Tendsto (fun T : ℝ => Real.log T / 4) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const (by norm_num)
    have he' := (ht.const_mul 2).add ((h.comp hX).const_mul (32 * A^2))
    simp only [mul_zero, add_zero, Function.comp_def] at he'
    refine squeeze_zero' (Eventually.of_forall fun T => tsum_nonneg fun i =>
      mul_nonneg (hb i) (sq_nonneg _)) ?_ he'
    filter_upwards [hup, eventually_gt_atTop (0:ℝ)] with T ht' hT
    let X := Real.log T / 4
    have hd' : Summable (D T) := he.of_norm_bounded (hd T)
    rw [nearZeroMass, ← mul_assoc (32 * A^2), ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (hd'.mul_left 2) ((hnear X).mul_left _)]
    refine (summable_square_error v hb hsum hT).tsum_le_tsum (fun i => ?_)
      ((hd'.mul_left _).add ((hnear X).mul_left _))
    let r := ‖signedMode T (v i)‖
    have hi := ht' i
    change r ≤ w i + if 0 < |v i| ∧ |v i| ≤ Real.exp (-X) then A * Real.log T else 0 at hi
    unfold D
    change b i * r^2 ≤ 2 * (b i * (min r (w i)) ^ 2) +
      32 * A^2 * X^2 * (if 0 < |v i| ∧ |v i| ≤ Real.exp (-X) then b i else 0)
    have hr : 0 ≤ r := norm_nonneg _
    have hd'' := hb i
    rcases le_total r (w i) with hle | hle
    · rw [min_eq_left hle]
      apply le_add_of_le_of_nonneg (le_mul_of_one_le_left (mul_nonneg hd'' (sq_nonneg r))
        (by norm_num))
      split_ifs <;> positivity
    · rw [min_eq_right hle]
      split_ifs at hi ⊢
      · have hu : r^2 ≤ 2 * (w i) ^ 2 + 32 * A^2 * X^2 := by
          unfold X
          nlinarith only [pow_le_pow_left₀ hr hi 2, sq_nonneg (w i - A * Real.log T)]
        exact (mul_le_mul_of_nonneg_left hu hd'').trans_eq (by ring)
      · rw [add_zero] at hi
        have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hi 2) hd''
        linarith only [hu, mul_nonneg hd'' (sq_nonneg (w i))]

theorem square_error_iff (α : Fin d → ℝ) {s : ℝ} (hs : 1 < s)
    (k : ι → Mode d) (w b : ι → ℝ) (hw : ∀ i, cost s (k i) ≤ w i)
    (hb : ∀ i, 0 ≤ b i) (he : Summable fun i => b i * (w i) ^ 2) :
    Tendsto (fun T : ℝ => ∑' i, b i * ‖signedMode T (angularHom α (k i))‖ ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass (fun i => angularHom α (k i)) b X)
        atTop (𝓝 0) := by
  obtain ⟨A, hA, hup⟩ := uniform_window α hs k w hw
  apply square_error_iff_of_window _ w b
    (fun i => (one_le_cost (by linarith : 0 ≤ s) _).trans (hw i)) hb he hA
  simpa only [one_mul] using hup 1 zero_lt_one

def pairWeight (a : ι → ℂ) (p : ι × ι) : ℝ := ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2

theorem residual_entry_sq (α : Fin d → ℝ) (k : ι → Mode d) (a : ι → ℂ)
    (x : Torus (Fin d)) {T : ℝ} (hn : 0 < Ncount 0 T) (p : ι × ι) :
    ‖residual α k a x T p.1 p.2‖ ^ 2 =
      pairWeight a p * ‖signedMode T (gap α k p.1 p.2)‖ ^ 2 := by
  rw [residual_eq α k a x hn]
  simp only [liftMode, Matrix.of_apply, feature, norm_mul, norm_star, norm_character_apply,
    mul_one, pairWeight, mul_pow]

/-- The finite-height sum of squares is genuine even on an infinite label set. -/
theorem residual_square_summable (α : Fin d → ℝ) (k : ι → Mode d) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖ ^ 2) (x : Torus (Fin d)) {T : ℝ} (ht : 0 < T)
    (hn : 0 < Ncount 0 T) :
    Summable fun p : ι × ι => ‖residual α k a x T p.1 p.2‖ ^ 2 := by
  simp only [residual_entry_sq α k a x hn]
  exact summable_square_error (fun p : ι × ι => gap α k p.1 p.2)
    (b := pairWeight a) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (ha.mul_of_nonneg ha (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)) ht

/-- One fixed square-summable Sobolev profile. The starting point may depend
arbitrarily on T. Only *weighted pair mass* near nonzero gaps matters. -/
theorem fixed_profile_iff (α : Fin d → ℝ) (k : ι → Mode d) (a : ι → ℂ)
    {s : ℝ} (hs : 1 < s) (ha : Summable fun i => (‖a i‖ * cost s (k i)) ^ 2)
    (x : ℝ → Torus (Fin d)) :
    Tendsto (fun T : ℝ => ∑' p : ι × ι, ‖residual α k a (x T) T p.1 p.2‖ ^ 2)
        atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass
        (fun p : ι × ι => gap α k p.1 p.2) (pairWeight a) X) atTop (𝓝 0) := by
  have he : Summable fun p : ι × ι => pairWeight a p * (pairCost s k p) ^ 2 := by
    apply (ha.mul_of_nonneg ha (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).congr
    intro p
    unfold pairCost pairWeight
    ring
  have hh := square_error_iff α hs (fun p : ι × ι => k p.1 - k p.2) (pairCost s k)
    (pairWeight a) (fun _ => cost_sub_le (by linarith) _ _)
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) he
  refine Iff.trans (tendsto_congr' ?_) hh
  filter_upwards [eventually_count_pos] with T hn
  exact tsum_congr (residual_entry_sq α k a (x T) hn)

/-- info: 'RiemannResearch.Analysis.OrbitGram.fixed_profile_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_profile_iff

end RiemannResearch.Analysis.OrbitGram
