import RiemannResearch.Analysis.PrimeBoundaryMaskAverage

/-!
# The seven original Landau horizontal corrections

The translated horizontal observable expands into the original signed Landau
corrections at frequencies zero through six times log p. This identifies
its degree-zero contribution and every genuine power of the fixed prime.
-/

noncomputable section
open Complex RiemannResearch.Analysis.ActualZeroOrdinate Zeta23 MeasureTheory
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeBoundaryMask

def harmonicCoefficient (u h c : ℝ) (k : ℕ) : ℂ :=
  ((coefficient (leftRadius u) (rightRadius u) k /
      Real.sinc ((k : ℝ) * u * h) : ℝ) : ℂ) *
    OrdinateLagPhase.phase (-((k : ℝ) * u)) c

theorem correctedWeight_eq_harmonics (u h c : ℝ) (s : ℂ) :
    correctedWeight u h c s = ∑ k ∈ Finset.range 7,
      harmonicCoefficient u h c k * Complex.exp ((((k : ℝ) * u : ℝ) : ℂ) * (s - 1 / 2)) := by
  unfold correctedWeight
  apply Finset.sum_congr rfl
  intro k _
  have he : Complex.exp ((((k : ℝ)*u : ℝ) : ℂ) * (s-1/2-(c : ℂ)*I)) =
      OrdinateLagPhase.phase (-((k : ℝ)*u)) c *
        Complex.exp ((((k : ℝ)*u : ℝ) : ℂ) * (s-1/2)) := by
    unfold OrdinateLagPhase.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  unfold harmonicCoefficient
  ring

private theorem continuous_horizontal_logDeriv {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) :
    Continuous (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + t * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro σ
  let s : ℂ := (σ : ℂ) + t * I
  have him : s.im = t := by simp [s]
  have ha := XiPrime.Hardy.analyticAt_riemannZeta
    (show s ≠ 1 by intro he; simp [he] at him; linarith)
  have hn : riemannZeta s ≠ 0 := fun hz => hgood s (positive_zero_in_strip hz (him.symm ▸ ht)) him
  exact (XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt ha hn).comp
    (x := σ) (f := fun y : ℝ => (y : ℂ) + t * I) (by fun_prop)

private theorem horizontal_slice_harmonics {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) (u h c : ℝ) :
    (∫ σ in (-1 : ℝ)..2, correctedWeight u h c ((σ : ℂ) + t * I) *
        logDeriv riemannZeta ((σ : ℂ) + t * I)) =
      ∑ k ∈ Finset.range 7, harmonicCoefficient u h c k *
        (∫ σ in (-1 : ℝ)..2, Complex.exp ((((k : ℝ) * u : ℝ) : ℂ) *
          ((σ : ℂ) + t * I - 1 / 2)) * logDeriv riemannZeta ((σ : ℂ) + t * I)) := by
  let f (k : ℕ) (σ : ℝ) := Complex.exp ((((k : ℝ) * u : ℝ) : ℂ) *
    ((σ : ℂ) + t * I - 1 / 2)) * logDeriv riemannZeta ((σ : ℂ) + t * I)
  have hf (k : ℕ) : Continuous (f k) := by
    apply Continuous.mul _ (continuous_horizontal_logDeriv ht hgood)
    fun_prop
  have he (σ : ℝ) :
      correctedWeight u h c ((σ : ℂ) + t * I) * logDeriv riemannZeta ((σ : ℂ) + t * I) =
        ∑ k ∈ Finset.range 7, harmonicCoefficient u h c k * f k σ := by
    rw [correctedWeight_eq_harmonics, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun k _ => ((hf k).const_mul _).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul]

/-- Exact identification of the signed horizontal sum with the original Landau sides. -/
theorem corrected_horizontal_eq_landau_harmonics {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (u h c : ℝ) :
    horizontalOf (correctedWeight u h c) A B = ∑ k ∈ Finset.range 7,
      harmonicCoefficient u h c k * horizontalLandauCorrection A B ((k : ℝ) * u) := by
  unfold horizontalOf horizontalLandauCorrection
  rw [horizontal_slice_harmonics hA hgoodA, horizontal_slice_harmonics hB hgoodB,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem primePower_frequency (p k : ℕ) : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log p := by
  rw [Nat.cast_pow, Real.log_pow]

theorem corrected_prime_horizontal_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (p : ℕ) (h c : ℝ) :
    horizontalOf (correctedWeight (Real.log p) h c) A B = ∑ k ∈ Finset.range 7,
      harmonicCoefficient (Real.log p) h c k *
        horizontalLandauCorrection A B (Real.log ((p ^ k : ℕ) : ℝ)) := by
  simpa only [primePower_frequency] using corrected_horizontal_eq_landau_harmonics
    hA hB hgoodA hgoodB (Real.log p) h c

end RiemannResearch.Analysis.PrimeBoundaryMask
