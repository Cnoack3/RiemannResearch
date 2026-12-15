import RiemannResearch.Analysis.FZGaussianFourier
import RiemannResearch.Analysis.FZFlatFaces
import RiemannResearch.Analysis.FZProgressionMoment
import Mathlib.Tactic

/-!
# A Gaussian weight on the actual mollified critical product

Bounds are uniform over all integer endpoints from 2 to the height.
The exponential decay is in the prescribed Fourier harmonic.
-/

noncomputable section
open Set MeasureTheory Filter Metric Zeta23
open scoped Real FourierTransform ComplexConjugate Topology
namespace RiemannResearch.Analysis.FZInterval

theorem zeta_middle_strip :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 →
      ‖riemannZeta s‖ ≤ D * (1 + |s.im|) := by
  let K := closedBall (0 : ℂ) 2 ∩ {s : ℂ | s.re ≤ 3 / 4}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_re continuous_const)
  have h : ContinuousOn riemannZeta K := by
    intro s hs
    exact (analyticAt_riemannZeta (by
      have h' : s.re ≤ 3 / 4 := hs.2
      rintro rfl
      norm_num at h')).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn h
  let D := max 7 C
  have hd : 7 ≤ D := le_max_left _ _
  refine ⟨D, by linarith, ?_⟩
  intro s hs hs'
  by_cases hhi : 1 ≤ |s.im|
  · have hu := RvM.riemannZeta_linear_growth (by norm_num : (0 : ℝ) < 1 / 4) hs hhi
    norm_num at hu
    nlinarith
  have hx : s ∈ K := by
    refine ⟨?_, hs'⟩
    rw [mem_closedBall_iff_norm, sub_zero]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]
    linarith
  exact (hC s hx).trans ((le_max_right 7 C).trans
    (le_mul_of_one_le_right (by linarith : 0 ≤ D) (le_add_of_nonneg_right (abs_nonneg _))))

def criticalArg (α : ℝ) (z : ℂ) := (1 / 2 : ℂ) + Complex.I * (z / α)

def analyticTaper (α : ℝ) (X : ℕ) (z : ℂ) :=
  riemannZeta (criticalArg α z) * flatMollifier 1 X (criticalArg α z)

def weightedTaper (α S : ℝ) (X : ℕ) (z : ℂ) :=
  Complex.exp (-(z / ↑(α * S)) ^ 2) * analyticTaper α X z * conj (analyticTaper α X (conj z))

theorem arg_re (α : ℝ) (z : ℂ) : (criticalArg α z).re = 1 / 2 - z.im / α := by
  simp [criticalArg, Complex.div_ofReal_re, Complex.div_ofReal_im, sub_eq_add_neg]

theorem arg_im (α : ℝ) (z : ℂ) : (criticalArg α z).im = z.re / α := by
  simp [criticalArg, Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem arg_strip {α : ℝ} (ha : 0 < α) {z : ℂ} (hz : |z.im| ≤ α / 4) :
    1 / 4 ≤ (criticalArg α z).re ∧ (criticalArg α z).re ≤ 3 / 4 := by
  rw [arg_re]
  have hx : |z.im / α| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  constructor <;> linarith

theorem analyticTaper_diff {α : ℝ} (ha : 0 < α) {z : ℂ} (hz : |z.im| ≤ α / 4) (X : ℕ) :
    DifferentiableAt ℂ (analyticTaper α X) z := by
  have hn : criticalArg α z ≠ 1 := by
    have h := (arg_strip ha hz).2
    intro he
    rw [he, Complex.one_re] at h
    linarith
  have h : DifferentiableAt ℂ (criticalArg α) z := by unfold criticalArg; fun_prop
  exact ((analyticAt_riemannZeta hn).mul (flat_analytic 1 X _)).differentiableAt.comp z h

theorem weightedTaper_diff {α : ℝ} (ha : 0 < α) (S : ℝ) (X : ℕ)
    {z : ℂ} (hz : |z.im| ≤ α / 4) : DifferentiableAt ℂ (weightedTaper α S X) z := by
  have h := (analyticTaper_diff ha (z := conj z) (by simpa using hz) X).conj_conj
  rw [starRingEnd_self_apply] at h
  exact ((show DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-(w / ↑(α * S)) ^ 2)) z
    by fun_prop).mul (analyticTaper_diff ha hz X)).mul h

theorem weightedTaper_real (α S : ℝ) (X : ℕ) (x : ℝ) :
    weightedTaper α S X x = ↑(Real.exp (-(x / (α * S)) ^ 2) * ‖taperProduct X (x / α)‖ ^ 2) := by
  have he : analyticTaper α X x = taperProduct X (x / α) := by
    simp [analyticTaper, criticalArg, taperProduct, linePoint]
  rw [weightedTaper, Complex.conj_ofReal, he, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem gaussian_norm_le {α S : ℝ} (ha : 0 < α) (hs : 1 ≤ S) (x y : ℝ)
    (hy : |y| ≤ α / 4) :
    ‖Complex.exp (-(((x : ℂ) + y * Complex.I) / ↑(α * S)) ^ 2)‖ ≤
      Real.exp (1 - (x / (α * S)) ^ 2) := by
  have hs' := zero_lt_one.trans_le hs
  have h : |y / (α * S)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < α * S), div_le_iff₀ (by positivity : 0 < α * S)]
    nlinarith
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, sq, Complex.mul_re]
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, add_zero, sub_zero, zero_add, mul_one]
  nlinarith [sq_abs (y / (α * S)), abs_nonneg (y / (α * S))]

theorem pay_growth {S t : ℝ} (hs : 1 ≤ S) :
    (1 + |t|) ^ 2 ≤ 4 * S ^ 2 * Real.exp ((t / S) ^ 2 / 2) := by
  have hs' := zero_lt_one.trans_le hs
  have h := Real.add_one_le_exp ((t / S) ^ 2 / 2)
  have he : S ^ 2 * (t / S) ^ 2 = t ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg S),
    sq_nonneg (|t| - 1), sq_abs t]

theorem weightedTaper_band :
    ∃ C : ℝ, 0 < C ∧ ∀ {α S : ℝ} {X : ℕ}, 0 < α → 1 ≤ S → 1 < X → (X : ℝ) ≤ S →
      GaussianBand (weightedTaper α S X) (C * S ^ 4) (1 / (2 * (α * S) ^ 2)) (α / 4) := by
  obtain ⟨D, hd, hD⟩ := zeta_middle_strip
  refine ⟨4 * Real.exp 1 * D ^ 2, by positivity, ?_⟩
  intro α S X ha hs hx hX
  have hs' := zero_lt_one.trans_le hs
  refine ⟨fun _ hz => weightedTaper_diff ha S X hz, ?_⟩
  intro x y hy
  let B := D * (1 + |x / α|) * S
  have hb : 0 ≤ B := by unfold B; positivity
  have h (z : ℂ) (hz : |z.im| ≤ α / 4) (he : z.re = x) : ‖analyticTaper α X z‖ ≤ B := by
    obtain ⟨h1, h2⟩ := arg_strip ha hz
    rw [analyticTaper, norm_mul]
    have ht := hD _ h1 h2
    rw [arg_im, he] at ht
    have hm := (flatMollifier_le le_rfl hx (show 0 ≤ (criticalArg α z).re by linarith)).trans hX
    exact mul_le_mul ht hm (norm_nonneg _) (by positivity)
  let z := (x : ℂ) + y * Complex.I
  have h₁ := h z (by simpa [z] using hy) (by simp [z])
  have h₂ := h (conj z) (by simpa [z] using hy) (by simp [z])
  rw [weightedTaper, mul_assoc, norm_mul, norm_mul, Complex.norm_conj]
  refine (mul_le_mul (gaussian_norm_le ha hs x y hy)
    (mul_le_mul h₁ h₂ (norm_nonneg _) hb) (by positivity) (Real.exp_nonneg _)).trans ?_
  let w := x / (α * S)
  have hp : (1 + |x / α|) ^ 2 ≤ 4 * S ^ 2 * Real.exp (w ^ 2 / 2) := by
    have hw : w = (x / α) / S := by unfold w; ring
    rw [hw]
    exact pay_growth hs
  calc
    _ = (Real.exp (1 - w ^ 2) * D ^ 2 * S ^ 2) * (1 + |x / α|) ^ 2 := by unfold B w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (4 * Real.exp 1 * D ^ 2) * S ^ 4 *
          Real.exp (-(1 / (2 * (α * S) ^ 2)) * x ^ 2) := by
      have he : -(1 / (2 * (α * S) ^ 2)) * x ^ 2 = -(w ^ 2 / 2) := by
        unfold w
        ring
      have he' : Real.exp (1 - w ^ 2) * Real.exp (w ^ 2 / 2) =
          Real.exp 1 * Real.exp (-(w ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      linear_combination 4 * D ^ 2 * S ^ 4 * he'

#print axioms weightedTaper_band

end RiemannResearch.Analysis.FZInterval
