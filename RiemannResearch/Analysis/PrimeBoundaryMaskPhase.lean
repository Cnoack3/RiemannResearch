import RiemannResearch.Analysis.PrimeBoundaryMask
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector

/-!
# Quadratic phase error and the raw cutoff mass

The real part of the seven-term polynomial on a displaced unit phase
has second-order error. Its positive, multiplicity-weighted cutoff mass
detects even a single zero off the critical line.
-/

noncomputable section
open Complex Zeta23
open scoped BigOperators ComplexConjugate
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.OrdinateLagPhase

namespace RiemannResearch.Analysis.PrimeBoundaryMask

private theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ k * ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show z ^ k * z - 1 = (z ^ k - 1) * z + (z - 1) by ring]
    calc
      _ ≤ ‖(z ^ k - 1) * z‖ + ‖z - 1‖ := norm_add_le ..
      _ ≤ (k : ℝ) * ‖z - 1‖ + ‖z - 1‖ := by
        rw [norm_mul, hz, mul_one]
        exact add_le_add ih le_rfl
      _ = _ := by push_cast; ring

private theorem norm_sub_one_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  calc
    _ = ‖z‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 - 2 * (z * conj 1).re := by
      simpa only [Complex.sq_norm] using Complex.normSq_sub z 1
    _ = _ := by simp [hz]; ring

/-- The real projection of the k-th harmonic has quadratic error for any unit phase. -/
theorem abs_re_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    |(z ^ k).re - 1| ≤ (k : ℝ) ^ 2 * ‖z - 1‖ ^ 2 / 2 := by
  have hp : ‖z ^ k‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h := norm_sub_one_sq hp
  have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_pow_sub_one_le hz k) 2
  rw [abs_of_nonpos (by nlinarith [sq_nonneg ‖z ^ k - 1‖])]
  nlinarith

private theorem coefficient_cast (a b : ℝ) {k : ℕ} (hk : k ∈ Finset.range 7) :
    coefficient (a : ℂ) (b : ℂ) k = ((coefficient a b k : ℝ) : ℂ) := by
  have h := Finset.mem_range.mp hk
  interval_cases k <;> simp [coefficient]

theorem re_mask_eq_sum (a b x : ℝ) (z : ℂ) :
    (mask (a : ℂ) (b : ℂ) (x * z)).re =
      ∑ k ∈ Finset.range 7, coefficient a b k * x ^ k * (z ^ k).re := by
  rw [mask_eq_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coefficient_cast a b hk, mul_pow]
  simp only [← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- An explicit uniform coefficient valid for all real radii x between zero and X. -/
def curvature (a b X : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 7, |coefficient a b k| * X ^ k * (k : ℝ) ^ 2) / 2

theorem curvature_nonneg (a b : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ curvature a b X := by
  unfold curvature
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun k _ => by positivity

/-- The quantitative phase error uses the whole polynomial with its signed coefficients. -/
theorem abs_re_mask_sub_le (a b : ℝ) {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |(mask (a : ℂ) (b : ℂ) (x * z)).re - mask a b x| ≤
      curvature a b X * ‖z - 1‖ ^ 2 := by
  have hX₀ : 0 ≤ X := hx.trans hX
  rw [re_mask_eq_sum, mask_eq_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range 7, |coefficient a b k * x ^ k * (z ^ k).re -
        coefficient a b k * x ^ k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ Finset.range 7, (|coefficient a b k| * X ^ k * (k : ℝ) ^ 2) *
        (‖z - 1‖ ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro k _
      rw [show coefficient a b k * x ^ k * (z ^ k).re - coefficient a b k * x ^ k =
        coefficient a b k * x ^ k * ((z ^ k).re - 1) by ring, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hx k)]
      calc
        _ ≤ (|coefficient a b k| * X ^ k) * ((k : ℝ) ^ 2 * ‖z - 1‖ ^ 2 / 2) := by
          apply mul_le_mul _ (abs_re_pow_sub_one_le hz k) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hX k) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]; unfold curvature; ring

/-- The actual exponent of a zero at most half a strip-width from the critical line. -/
theorem abs_re_phased_mark_sub_le {u d : ℝ} (hu : 0 ≤ u) (hd : d ≤ 1 / 2) (t : ℝ) :
    |(mask (leftRadius u : ℂ) (rightRadius u : ℂ)
        ((Real.exp (u * d) : ℝ) * phase u t)).re - mark u d| ≤
      curvature (leftRadius u) (rightRadius u) (Real.exp (u / 2)) * (u * t) ^ 2 := by
  have he : Real.exp (u * d) ≤ Real.exp (u / 2) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hd hu]
  have hp : ‖phase u t - 1‖ ≤ |u * t| := by
    simpa [phase, abs_mul] using phase_norm_sub_le u t 0
  apply (abs_re_mask_sub_le (leftRadius u) (rightRadius u) (Real.exp_pos _).le he
    (norm_phase u t)).trans
  apply mul_le_mul_of_nonneg_left _ (curvature_nonneg _ _ (Real.exp_pos _).le)
  simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hp 2

/-- Unnormalized cutoff mass, indexed by actual zeta zeros with analytic multiplicity. -/
def cutoffMass (T u : ℝ) : ℝ := realSum T (fun ρ => mark u (ρ.re - 1 / 2))

theorem cutoffMass_nonneg (T u : ℝ) : 0 ≤ cutoffMass T u :=
  realSum_nonneg T _ fun ρ _ => mark_nonneg u (ρ.re - 1 / 2)

theorem cutoffMass_monotone (u : ℝ) : Monotone (fun T => cutoffMass T u) := by
  intro S T hST
  unfold cutoffMass realSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hST)
  exact fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (mark_nonneg u (ρ.re - 1 / 2))

theorem cutoffMass_eq_zero_iff {u : ℝ} (hu : 0 < u) (T : ℝ) :
    cutoffMass T u = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  constructor
  · intro he ρ hρ
    have hs : (zeroMult ρ : ℝ) * mark u (ρ.re - 1 / 2) ≤ cutoffMass T u :=
      Finset.single_le_sum (fun σ _ => mul_nonneg (Nat.cast_nonneg _)
        (mark_nonneg u (σ.re - 1 / 2))) hρ
    by_contra hd
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (displacement_lt_half hρ)
    have hp := mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ))
      (mark_pos hu hlo.le hhi.le (sub_ne_zero.mpr hd))
    linarith
  · intro h
    unfold cutoffMass realSum
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp [h ρ hρ, mark_zero]

/-- A single fixed positive frequency is sufficient for the exact finite detector. -/
theorem cofinal_cutoffMass_small_iff_RH {u : ℝ} (hu : 0 < u) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ cutoffMass T u < ε) ↔
      RiemannHypothesis := by
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · intro h H
    apply (cutoffMass_eq_zero_iff hu H).mp
    apply le_antisymm _ (cutoffMass_nonneg H u)
    by_contra! hp
    obtain ⟨T, hHT, hs⟩ := h (cutoffMass H u) hp H
    exact hs.not_ge (cutoffMass_monotone u hHT)
  · intro h ε hε B
    exact ⟨B, le_rfl, ((cutoffMass_eq_zero_iff hu B).mpr (h B)).trans_lt hε⟩

end RiemannResearch.Analysis.PrimeBoundaryMask
