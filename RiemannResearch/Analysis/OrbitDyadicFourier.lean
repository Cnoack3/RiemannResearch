import RiemannResearch.Analysis.OrbitHorizontalReadout
import RiemannResearch.Analysis.ActualSelbergSlopeRH
import RiemannResearch.Analysis.ActualDyadicInghamDetector
import RiemannResearch.Analysis.ActualPrimeTorusFMZRate
import RiemannResearch.Analysis.ActualRationalLandauLogPowers
import RiemannResearch.Analysis.DyadicZeroWasserstein
import Lean.Util.CollectAxioms

/-!
# Compact Orbit — dyadic counts and Fourier bias

For Z03, Z06, R01 and the transport record. The signed finite test below
retains diagonal centering and negative frequencies, with no weight on the
coefficients other than their absolute sum inside the specified box.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open HorizontalCircle

theorem orbit_inclusive_exact (hRH : RiemannHypothesis) (T σ : ℝ) :
    rightInclusiveCount T σ = if σ ≤ 1 / 2 then (Ncount 0 T : ℝ) else 0 := by
  by_cases hs : σ ≤ 1 / 2
  · rw [if_pos hs, ← realSum_one]
    unfold rightInclusiveCount realSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only [cutoff_on_line hRH hρ, if_pos hs]
  · rw [if_neg hs]
    unfold rightInclusiveCount realSum
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp only [cutoff_on_line hRH hρ, if_neg hs, mul_zero]

theorem orbit_window_exact (hRH : RiemannHypothesis) {S T : ℝ} (hst : S ≤ T) (σ : ℝ) :
    rightInclusiveWindow S T σ =
      if σ ≤ 1 / 2 then (Ncount 0 T : ℝ) - Ncount 0 S else 0 := by
  rw [rightInclusiveWindow_eq_sub hst, orbit_inclusive_exact hRH, orbit_inclusive_exact hRH]
  split <;> simp

theorem orbit_one_log (hRH : RiemannHypothesis) : DyadicInghamOneLog := by
  apply dyadicInghamOneLog_of_detectorExcess
  refine ⟨0, 2, le_rfl, by norm_num, ?_⟩
  intro S hS σ hσ hdepth hcount
  have hs : ¬σ ≤ 1 / 2 := by
    intro hs
    have he := le_antisymm hs hσ.1
    rw [he, sub_self, zero_mul] at hdepth
    norm_num at hdepth
  rw [orbit_window_exact hRH (by linarith : S ≤ 2 * S), if_neg hs] at hcount
  exact (lt_irrefl _ hcount).elim

/-- Every logarithmic power, uniformly in both indices and both orientations. -/
theorem orbit_box_modes (hRH : RiemannHypothesis) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ n → 1 ≤ m → Real.log (n : ℝ) ≤ Real.log T / 8 →
      Real.log (m : ℝ) ≤ Real.log T / 8 →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤ C / Real.log T ^ q := by
  obtain ⟨C, hc, he⟩ := eventually_rational_landau_error_le_inv_log_pow q
  refine ⟨C, hc, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T hT ht n m hn hm hln hlm
  have ht0 : 0 < T := by linarith
  have ht' : (T : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hpositive (a b : ℕ) (hb : 1 ≤ b) (hab : b < a)
      (ha : Real.log (a : ℝ) ≤ Real.log T / 8) :
      ‖ordinateSum T (Real.log ((a : ℝ) / (b : ℝ))) / (T : ℂ) +
        (rationalLandauMain a b : ℂ)‖ ≤ C / Real.log T ^ q := by
    have h := hT a b hb hab ha
    rw [raw_transfer_of_rh hRH, Complex.ofReal_mul, add_div, mul_div_cancel_left₀ _ ht'] at h
    exact h
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hne : n ≠ m := by omega
    simp only [centeredRationalOrdinate, rationalFMZMain, if_pos hmn,
      if_neg hne, sub_zero, sub_neg_eq_add]
    exact hpositive n m hm hmn hln
  · subst n
    have hz : centeredRationalOrdinate T m m / (T : ℂ) - rationalFMZMain m m = 0 := by
      simp [centeredRationalOrdinate, rationalFMZMain, hm0]
    rw [hz, norm_zero]
    exact div_nonneg hc.le (pow_nonneg (Real.log_pos ht).le _)
  · have hne : n ≠ m := by omega
    have hnot : ¬ m < n := by omega
    have hlog : Real.log ((n : ℝ) / (m : ℝ)) =
        -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hn0 hm0, Real.log_div hm0 hn0]
      ring
    have heq : centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m =
        star (ordinateSum T (Real.log ((m : ℝ) / (n : ℝ))) / (T : ℂ) +
          (rationalLandauMain m n : ℂ)) := by
      simp [centeredRationalOrdinate, rationalFMZMain, hnot, hnm, hne, hlog,
        ordinateSum_neg]
    rw [heq, norm_star]
    exact hpositive m n hn hnm hlm

/-- Coefficients and mode lists may change with T. -/
theorem orbit_finite_test (hRH : RiemannHypothesis) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (s : Finset ℕ)
      (a : ℕ → ℂ) (n m : ℕ → ℕ),
      (∀ i ∈ s, 1 ≤ n i ∧ 1 ≤ m i ∧ Real.log (n i : ℝ) ≤ Real.log T / 8 ∧
        Real.log (m i : ℝ) ≤ Real.log T / 8) →
      ‖∑ i ∈ s, a i * (centeredRationalOrdinate T (n i) (m i) / (T : ℂ) -
        rationalFMZMain (n i) (m i))‖ ≤ (∑ i ∈ s, ‖a i‖) * (C / Real.log T ^ q) := by
  obtain ⟨C,hc,he⟩ := orbit_box_modes hRH q
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with T hT s a n m h
  rw [Finset.sum_mul]
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul]
  obtain ⟨hn,hm,hl,hr⟩ := h i hi
  exact mul_le_mul_of_nonneg_left (hT _ _ hn hm hl hr) (norm_nonneg _)

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.DyadicZeroWasserstein
open ActualZeroOrdinate

/-- All horizontal test functions, at their exact finite mass. -/
theorem orbit_horizontal_sum (hRH : RiemannHypothesis) (U : ℝ) (f : ℝ → ℝ) :
    massSum U (fun ρ => f ρ.re) = ∑ _i : Occ U, f (1 / 2) := by
  unfold massSum
  apply Finset.sum_congr rfl
  intro i _
  have hz := i.1.property
  rw [Set.Finite.mem_toFinset] at hz
  simp only [RH_implies_on_line hRH hz.1]

theorem orbit_first_moment (hRH : RiemannHypothesis) : DyadicHorizontalFirstMoment := by
  refine ⟨0, le_rfl, Eventually.of_forall fun U => ?_⟩
  change massSum U (fun ρ => |ρ.re - 1 / 2|) ≤ _
  have he := orbit_horizontal_sum hRH U (fun x => |x - 1 / 2|)
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at he
  rw [zero_mul, he]

end RiemannResearch.Analysis.DyadicZeroWasserstein

namespace RiemannResearch.Analysis.ActualPrimeTorusFMZ
open ActualZeroOrdinate PrimePhaseTorus PrimeTorusHaar

theorem orbit_full_series {ι : Type*} (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (P : Finset ℕ) (a : ι → ℂ) (k : ι → ℕ → ℤ),
      (∀ p ∈ P, p.Prime) →
      Summable (fun i => ‖a i‖ * primeModeWeight P (k i) ^ 2) →
      ‖(sampleFunctional P T (fourierSeries a (fun i => fun p : P => k i p)) -
          (Ncount 0 T : ℂ) * haarIntegral
            (fourierSeries a (fun i => fun p : P => k i p))) / (T : ℂ) -
        haarIntegral (fourierSeries a (fun i => fun p : P => k i p) * primeDensity P)‖ ≤
        (K / Real.log T) *
          Fourier.weightedFourierMass a (fun i => primeModeWeight P (k i) ^ 2) := by
  exact eventually_fourierSeries_remainder_bound (by norm_num : (0 : ℝ) < 1)
    (uniformSelbergDensity_of_riemannHypothesis hRH 1)

open Lean in
run_cmd do
  for decl in [``orbit_one_log,
               ``orbit_finite_test,
               ``RiemannResearch.Analysis.DyadicZeroWasserstein.orbit_first_moment,
               ``orbit_full_series] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.ActualPrimeTorusFMZ
