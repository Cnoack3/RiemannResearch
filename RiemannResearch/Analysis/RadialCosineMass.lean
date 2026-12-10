import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering bounded-frequency cosine tests from rational interval masses

The distribution functions may vary with the external parameter. Positivity of the
underlying measures permits a fixed rational mesh on each compact radial interval.
Integration by parts then gives an explicit error uniform in the cosine frequency.
Source: the logarithmic prime-pair interval-mass argument in the project catalog.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.RadialCosineMass

/-- A rational mesh controls the whole compact interval, including its endpoints. -/
theorem eventually_uniform_primitive {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ᶠ x in l, MonotoneOn (F x) (Ici 0))
    (hq : ∀ q : ℚ, 0 ≤ q → Tendsto (fun x => F x q) l (𝓝 (c * q)))
    (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ t ∈ Icc (0 : ℝ) R, |F x t - c * t| ≤ ε := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (2 * c / ε)
  let N := m + 1
  have hn : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hmesh : c / N ≤ ε / 2 := by
    have hh := (div_lt_iff₀ hε).mp hm'
    apply (div_le_iff₀ hn).2
    dsimp [N]
    push_cast
    nlinarith
  have hgrid : ∀ᶠ x in l, ∀ j ∈ Finset.range (R*N+2),
      |F x ((j : ℝ)/N) - c*((j : ℝ)/N)| < ε/2 := by
    apply (Finset.eventually_all _).2
    intro j _
    have ht := (Metric.tendsto_nhds.1 (hq ((j : ℚ)/N) (by positivity)))
      (ε/2) (half_pos hε)
    simpa [Real.dist_eq] using ht
  filter_upwards [hm, hgrid] with x hx hg
  intro t ht
  let j := ⌊t*N⌋₊
  have hlow : (j : ℝ)/N ≤ t :=
    (div_le_iff₀ hn).2 (Nat.floor_le (mul_nonneg ht.1 hn.le))
  have hhigh : t < ((j+1 : ℕ) : ℝ)/N := by
    apply (lt_div_iff₀ hn).2
    simpa [j] using Nat.lt_floor_add_one (t*(N : ℝ))
  have hj : j ≤ R*N := by
    apply (Nat.le_of_lt_succ ?_)
    apply (Nat.floor_lt (mul_nonneg ht.1 hn.le)).2
    push_cast
    linarith [mul_le_mul_of_nonneg_right ht.2 hn.le]
  have gl := abs_lt.mp (hg j (Finset.mem_range.mpr (by omega)))
  have gu := abs_lt.mp (hg (j+1) (Finset.mem_range.mpr (by omega)))
  have fl := hx (show (0 : ℝ) ≤ (j : ℝ)/N by positivity) ht.1 hlow
  have fu := hx ht.1 (show (0 : ℝ) ≤ ((j+1 : ℕ) : ℝ)/N by positivity) hhigh.le
  have hd : c * (((j+1 : ℕ) : ℝ)/N) = c*((j : ℝ)/N) + c/N := by
    push_cast
    ring
  have cl := mul_le_mul_of_nonneg_left hlow hc
  have cu := mul_le_mul_of_nonneg_left hhigh.le hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact signed boundary term and interior term for a cosine probe. -/
theorem cosine_integral_by_parts (f : ℝ → ℝ) (hf : Continuous f) (k R : ℝ) :
    (∫ t in (0 : ℝ)..R, Real.cos (k*t) * f t) =
      Real.cos (k*R) * (∫ t in (0 : ℝ)..R, f t) +
        ∫ t in (0 : ℝ)..R, (k * Real.sin (k*t)) * (∫ y in (0 : ℝ)..t, f y) := by
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, f y
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (k*x)) (-(k*Real.sin (k*t))) t := by
    have hl : HasDerivAt (fun x : ℝ => k*x) k t := hasDerivAt_const_mul k
    simpa only [neg_mul, mul_comm (Real.sin _) k] using hl.cos
  have hp (t : ℝ) : HasDerivAt P (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hc : Continuous (fun x : ℝ => -(k * Real.sin (k*x))) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (fun x _ => hd x) (fun x _ => hp x) (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hz : P 0 = 0 := by simp [P]
  simpa only [hz, mul_zero, sub_zero, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add, P]
    using h

/-- A uniform cumulative error e on [0,R] costs at most (1+|k|R)e. -/
theorem abs_cosine_integral_le (f : ℝ → ℝ) (hf : Continuous f) {R e : ℝ}
    (hR : 0 ≤ R) (k : ℝ)
    (hP : ∀ t ∈ Icc (0 : ℝ) R, |∫ y in (0 : ℝ)..t, f y| ≤ e) :
    |∫ t in (0 : ℝ)..R, Real.cos (k*t) * f t| ≤ (1 + |k| * R)*e := by
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, f y
  have hB : |Real.cos (k*R) * P R| ≤ e := by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one _) (hP R ⟨hR, le_rfl⟩)
      (abs_nonneg _) zero_le_one
  have hI : |∫ t in (0 : ℝ)..R, (k * Real.sin (k*t)) * P t| ≤ R * (|k| * e) := by
    rw [← Real.norm_eq_abs]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := |k| * e)
      (f := fun t : ℝ => (k * Real.sin (k*t)) * P t) ?_) ?_
    · intro t ht
      rw [uIoc_of_le hR] at ht
      simp only [Real.norm_eq_abs, abs_mul]
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg k))
        (hP t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (by positivity)
    · simp [abs_of_nonneg hR, mul_comm]
  rw [cosine_integral_by_parts f hf]
  exact (abs_add_le _ _).trans (by dsimp [P] at hI hB; nlinarith)

end RiemannResearch.Analysis.RadialCosineMass
