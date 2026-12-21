import RiemannResearch.Analysis.FMZTorusTranslation
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.TorusOrbitHaar
import RiemannResearch.Analysis.PrimeTorusFourierSeries
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform signed errors for a coefficient envelope

Source: the user-provided critical signed ordinate law and its absolute
error criterion. The supremum over all coefficients bounded by the given
moduli is attained at every positive height, even for repeated frequencies.
This is the coordinatewise constraint, distinct from the energy ball of
FMZSignedRowNorm.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open PrimeTorusHaar FMZCriticalSobolev

/-- Exact maximum over the closed discs prescribed coefficient by coefficient. -/
theorem isGreatest_envelope_error {ι : Type*} {T : ℝ} (hT : 0 < T) (v : ι → ℝ)
    (a : ι → ℂ) (ha : Summable fun k => ‖a k‖) :
    IsGreatest {r : ℝ | ∃ b : ι → ℂ, (∀ k, ‖b k‖ ≤ ‖a k‖) ∧ ‖signedError T v b‖ = r}
      (∑' k, ‖a k‖ * ‖signedMode T (v k)‖) := by
  have hs := summable_signed_residual v a ha hT
  have hb (b : ι → ℂ) (h : ∀ k, ‖b k‖ ≤ ‖a k‖) : Summable fun k => ‖b k‖ :=
    ha.of_norm_bounded (fun k => by rw [norm_norm]; exact h k)
  constructor
  · let z := fun k => signedMode T (v k)
    let b := fun k => (‖a k‖ : ℂ) * (conj (z k) / (‖z k‖ : ℂ))
    have h (k) : ‖b k‖ ≤ ‖a k‖ := by
      by_cases hz : z k = 0
      · simp [b, hz]
      · simp [b, norm_ne_zero_iff.mpr hz]
    refine ⟨b,h,?_⟩
    have he : signedError T v b = ((∑' k, ‖a k‖ * ‖z k‖ : ℝ) : ℂ) := by
      rw [signedError_eq_tsum hT v b (hb b h), Complex.ofReal_tsum]
      apply tsum_congr
      intro k
      change (‖a k‖ : ℂ) * (conj (z k) / (‖z k‖ : ℂ)) * z k = _
      by_cases hz : z k = 0
      · simp [hz]
      rw [mul_assoc, div_mul_eq_mul_div, mul_comm (conj (z k)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
        Complex.ofReal_mul]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  · rintro r ⟨b,h,rfl⟩
    rw [signedError_eq_tsum hT v b (hb b h)]
    have hsum := summable_signed_residual v b (hb b h) hT
    have hn : Summable fun k => ‖b k * signedMode T (v k)‖ := by
      simpa only [norm_mul] using hsum
    apply (norm_tsum_le_tsum_norm hn).trans
    simp only [norm_mul]
    exact hsum.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)) hs

variable {d : ℕ}

/-- One height threshold for all dominated coefficient choices at once.
The reverse implication may choose different phases at each height. -/
theorem uniform_envelope_error_iff (α : Fin d → ℝ) (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (energy a)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : (Fin d → ℤ) → ℂ,
      (∀ k, ‖b k‖ ≤ ‖a k‖) → ‖signedError T (angularFrequency α) b‖ < ε) ↔
    Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
      atTop (𝓝 0) := by
  rw [← critical_wiener_error_iff α a ha]
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h ε hε, eventually_gt_atTop (0:ℝ)] with T he hT
    obtain ⟨b,hb,hmax⟩ :=
      (isGreatest_envelope_error hT (angularFrequency α) a (summable_norm_of_energy ha)).1
    rw [dist_zero_right, ← hmax, norm_norm]
    exact he b hb
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with T he hT b hb
    exact lt_of_le_of_lt
      ((isGreatest_envelope_error hT (angularFrequency α) a (summable_norm_of_energy ha)).2
        ⟨b,hb,rfl⟩) he

/-- Simultaneous over translated starting points and all continuous tests
dominated by one critical Fourier envelope. -/
theorem critical_torus_uniform_envelope (α : Fin d → ℝ) (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (energy a))
    (hsmall : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α)
      (fun k => ‖a k‖) X) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ f : C(Torus (Fin d), ℂ),
      (∀ k, ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖ ≤ ‖a k‖) →
      ∀ x : Torus (Fin d), ‖(ActualZeroOrdinate.sum T (fun ρ => f (torusLine α ρ.im + x)) -
        (Ncount 0 T : ℂ) * orbitProjection α x f) / (T : ℂ) - torusBias α f x‖ < ε := by
  intro ε hε
  filter_upwards [(uniform_envelope_error_iff α a ha).mpr hsmall ε hε,
    eventually_gt_atTop (0:ℝ)] with T he hT f hf x
  let c := UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ)
  have hc : Summable fun k => ‖c k‖ :=
    (summable_norm_of_energy ha).of_norm_bounded (fun k => by rw [norm_norm]; exact hf k)
  let b := fun k => c k * character k x
  have hb (k) : ‖b k‖ = ‖c k‖ := by simp only [b, norm_mul, norm_character_apply, mul_one]
  have hs : Summable fun k => ‖b k‖ := by simpa only [hb] using hc
  have h := he b (fun k => (hb k).trans_le (hf k))
  rw [signedError_eq_tsum hT _ _ hs] at h
  rw [torus_signed_error_eq α f hc x hT]
  exact h

open Lean in
run_cmd do
  for decl in [``isGreatest_envelope_error,
               ``uniform_envelope_error_iff,
               ``critical_torus_uniform_envelope] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.GeneralFrequencyFMZ
