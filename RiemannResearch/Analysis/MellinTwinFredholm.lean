import RiemannResearch.Analysis.MellinBoundaryWindow
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RiemannResearch.Analysis.SineParityFredholm
import RiemannResearch.Analysis.SineFredholmSmallWidth
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving sine determinant test for the twin count

Source: user-provided growing-window argument. The comparator is the actual
Fredholm series in SineParityFredholm, with the conventional negative
multiplier for thinning. We use only the coefficient bounds. No probability
law for prime factors or ordinates is assumed. The mean-square comparison
and the independent determinant deficit are explicit open inputs.
-/

noncomputable section
open MeasureTheory Set Filter
namespace RiemannResearch.Analysis.MellinTwinFredholm
open MellinBoundary CalibratedTwins

/-- The band projection on the Mellin frequency interval. The diagonal
value m / B is included by the definition of sinc. -/
def projection (B m ξ η : ℝ) : ℝ :=
  m / B * Real.sinc (Real.pi * (m / B * (ξ - η)))

/-- Every fixed-order minor rescales with the Jacobian of its k variables. -/
theorem sine_minor {k : ℕ} (B m : ℝ) (x : Fin k → ℝ) :
    (Matrix.of fun i j => projection B m (x i) (x j)).det =
      (m / B)^k * (PrimeCountingWindow.stationarySineGram
        (fun i => m / B * x i)).det := by
  have he : (Matrix.of fun i j => projection B m (x i) (x j)) =
      (m / B) • PrimeCountingWindow.stationarySineGram (fun i => m / B * x i) := by
    ext i j
    simp only [projection, PrimeCountingWindow.stationarySineGram, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sub]
  rw [he, Matrix.det_smul, Fintype.card_fin]

theorem sine_minor_bounds {k : ℕ} {B m : ℝ} (hB : 0 < B) (hm : 0 ≤ m)
    (x : Fin k → ℝ) :
    let d := (Matrix.of fun i j => projection B m (x i) (x j)).det
    0 ≤ d ∧ d ≤ (m / B)^k := by
  dsimp only
  rw [sine_minor]
  have h := PrimeCountingWindow.stationarySineGram_det_bounds (fun i => m / B * x i)
  exact ⟨mul_nonneg (by positivity) h.1, mul_le_of_le_one_right (by positivity) h.2⟩

/-- Unit intensity on a window of length m, with multiplier -γ. -/
def gap (m γ : ℝ) := SineParity.determinant (Ioc 0 m) (-γ)

theorem gap_bound {m : ℝ} (hm : 0 ≤ m) (γ : ℝ) :
    |gap m γ - 1| ≤ Real.exp (|γ| * m) - 1 := by
  let a (k : ℕ) := (-γ)^k * SineParity.coeff (Ioc 0 m) k
  let b (k : ℕ) := (|γ| * m)^k / k.factorial
  have ha : Summable a := SineParity.summable_coeff hm (Subset.rfl) (-γ)
  have hb : HasSum b (Real.exp (|γ| * m)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (|γ| * m)
  have h₀ : SineParity.coeff (Ioc 0 m) 0 = 1 :=
    PrimeCountingWindow.sineWindowCoefficient_zero m
  have ht : Summable (fun k => a (k+1)) := (summable_nat_add_iff 1).mpr ha
  have hs : Summable (fun k => b (k+1)) := (summable_nat_add_iff 1).mpr hb.summable
  have hdom (k : ℕ) : ‖a (k+1)‖ ≤ b (k+1) := by
    have h := SineParity.coeff_bounds hm (Subset.rfl) (k+1)
    simp only [a, b, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg h.1, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hbnd := (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum hdom hs)
  rw [Real.norm_eq_abs] at hbnd
  have hA : gap m γ = 1 + ∑' k, a (k+1) := by
    change (∑' k, a k) = _
    rw [← ha.sum_add_tsum_nat_add 1]
    simp [a, h₀]
  have hB : Real.exp (|γ| * m) = 1 + ∑' k, b (k+1) := by
    rw [← hb.tsum_eq, ← hb.summable.sum_add_tsum_nat_add 1]
    simp [b]
  rw [hA, hB, add_sub_cancel_left, add_sub_cancel_left]
  exact hbnd

/-- A deterministic margin with arbitrary comparison error. -/
theorem log_margin {m γ d δ e : ℝ} (hm : 0 ≤ m) (hγ : 0 ≤ γ)
    (hδ : e < δ) (hd : d ≤ 1 - δ) (he : |gap m γ - d| ≤ e) :
    Real.log (1 + δ - e) ≤ γ * m := by
  have hb := gap_bound hm γ
  rw [abs_of_nonneg hγ] at hb
  rw [Real.log_le_iff_le_exp (by linarith : 0 < 1 + δ - e)]
  linarith [(abs_le.mp hb).1, (abs_le.mp he).2]

/-- The dyadic arithmetic parameter. There is no zero-count normalization
left in this prime-side count. -/
def thinning (weight : ℝ) (X : ℕ) :=
  weight * (Real.log X)^2 / X * (count (Finset.Ioc X (2*X)) : ℝ)

/-- A set of positive relative measure cannot be entirely exceptional.
The error estimate is needed only on the candidate set, not its complement. -/
theorem window_hit {G : ℝ → ℂ} {m U α δ C : ℝ} {E : Set ℝ}
    {d γ : ℝ → ℝ}
    (hm : 1 ≤ m) (hU : m^4 * (1 + energy G (m^3)) ≤ U)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsize : 3*C < α * (δ/2)^2 * m^2)
    (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hmass : α * U ≤ volume.real E)
    (hgap : ∀ t ∈ E, d t ≤ 1 - δ)
    (hγ : ∀ t ∈ E, 0 ≤ γ t)
    (hi : IntegrableOn (fun t => (gap m (γ t) - d t)^2) E)
    (herr : (∫ t in E, (gap m (γ t) - d t)^2) ≤ C * U * budget G m U) :
    ∃ t ∈ E, Real.log (1 + δ/2) ≤ γ t * m := by
  have hm0 : 0 < m := by linarith
  have he : 0 ≤ energy G (m^3) := integral_nonneg fun _ => sq_nonneg _
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hb := mul_le_mul_of_nonneg_left (cubic_budget G hm hU) (mul_nonneg hC hu.le)
  have hsmall : C * U * (3/m^2) < α * U * (δ/2)^2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < m^2)]
    linarith only [mul_lt_mul_of_pos_right hsize hu]
  by_contra! hn
  have hlarge : (∫ _ in E, (δ/2)^2) ≤ ∫ t in E, (gap m (γ t) - d t)^2 := by
    have hc : IntegrableOn (fun _ : ℝ => (δ/2)^2) E := integrableOn_const hf
    apply integral_mono_ae hc hi
    filter_upwards [ae_restrict_mem (μ := volume) hE] with t ht
    have h : δ/2 ≤ |gap m (γ t) - d t| := by
      by_contra! h
      have hlog := log_margin hm0.le (hγ t ht) (by linarith : δ/2 < δ)
        (hgap t ht) h.le
      rw [show 1 + δ - δ/2 = 1 + δ/2 by ring] at hlog
      exact (hn t ht).not_ge hlog
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h 2
  rw [setIntegral_const, smul_eq_mul] at hlarge
  exact (lt_of_le_of_lt (herr.trans hb) hsmall).not_ge
    ((mul_le_mul_of_nonneg_right hmass (sq_nonneg _)).trans hlarge)

/-- Both the independent deficit and the transfer error are required on
cofinally large blocks. X maps each logarithmic location to a dyadic start. -/
theorem twins_of_windows (G : ℝ → ℂ) (X : ℝ → ℕ) (weight : ℝ) (hweight : 0 ≤ weight)
    (h : ∀ N : ℕ, ∃ (m U α δ C : ℝ) (E : Set ℝ) (d : ℝ → ℝ),
      1 ≤ m ∧ m^4 * (1 + energy G (m^3)) ≤ U ∧ 0 < δ ∧ 0 ≤ C ∧
      3*C < α * (δ/2)^2 * m^2 ∧ MeasurableSet E ∧ volume E ≠ ⊤ ∧
      α * U ≤ volume.real E ∧ (∀ t ∈ E, N ≤ X t ∧ d t ≤ 1 - δ) ∧
      IntegrableOn (fun t => (gap m (thinning weight (X t)) - d t)^2) E ∧
      (∫ t in E, (gap m (thinning weight (X t)) - d t)^2) ≤ C * U * budget G m U) :
    Twins := by
  intro N
  obtain ⟨m,U,α,δ,C,E,d,hm,hU,hδ,hC,hs,hE,hf,hv,hd,hi,he⟩ := h N
  obtain ⟨t, ht, hlog⟩ := window_hit (γ := fun t => thinning weight (X t))
    (d := d) hm hU hδ hC hs hE hf hv (fun t ht => (hd t ht).2)
    (by intro t _; unfold thinning; positivity) hi he
  have hp : 0 < count (Finset.Ioc (X t) (2 * X t)) := by
    by_contra! hn
    rw [thinning, Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, zero_mul] at hlog
    exact (Real.log_pos (by linarith : 1 < 1 + δ/2)).not_ge hlog
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp hp
  obtain ⟨hx, hpair⟩ := Finset.mem_filter.mp hmem
  exact ⟨p, (hd t ht).1.trans_lt (Finset.mem_Ioc.mp hx).1, hpair⟩

end RiemannResearch.Analysis.MellinTwinFredholm
