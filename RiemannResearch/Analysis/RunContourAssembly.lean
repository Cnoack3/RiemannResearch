import RiemannResearch.Analysis.RunOddLimit
import RiemannResearch.Analysis.RunHeatTrace
import RiemannResearch.Analysis.RunRectangle
import RiemannResearch.Analysis.RunBoundary
import RiemannResearch.Analysis.RunContourGeometry
import RiemannResearch.Analysis.ComplexLittlewoodBoundary

/-!
# Fixed-slope contour convergence

The rectangle is chosen once per slope. On the left and both horizontal
sides the Gaussian never grows with h. On the right the tails decay
exponentially. The compact rectangle accounts for the pole and exactly
the finite spectrum used in the progression argument.
-/

noncomputable section
open Filter Complex Zeta23
open scoped Topology ComplexConjugate

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate GaussianPrimePowerTest

private theorem sides (f : ℂ → ℂ) (T : ℝ) :
    (RectangleIntegral' f ((-T : ℝ) * I) ((2:ℂ)+(T:ℂ)*I)).re =
      ((∫ x : ℝ in 0..2, f (x + (-T : ℝ)*I)).im -
       (∫ x : ℝ in 0..2, f (x + T*I)).im +
       (∫ t in -T..T, f (2 + t*I)).re -
       (∫ t in -T..T, f (t*I)).re) / (2 * Real.pi) := by
  rw [rectangleIntegral'_re_eq_im_div]
  simp [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]

private theorem compact_sides {j : ℕ} (hj : 4 ≤ j)
    {T : ℝ} (ht : 2*(j:ℝ) < T) (hreg : ∀ z, IsNontrivialZero z → z.im ≠ T)
    {a b : ℝ} (hab : a ≤ b) (p : ℝ → ℂ) (hp : Continuous p)
    (hs : ∀ x ∈ Set.Icc a b, 0 ≤ (p x).re ∧ (p x).re ≤ 2 ∧
      ((p x).re = 0 ∨ |(p x).im| = T)) :
    Tendsto (fun h : ℝ => (∫ x in a..b, runKernel j h (p x)) / (runScale j h : ℂ))
      atTop (𝓝 0) := by
  have hT : 0 < T := lt_of_le_of_lt (by positivity) ht
  refine runEdgeLimit hj hab p hp ?_ ?_
  · intro x hx
    obtain ⟨hl,_,he⟩ := hs x hx
    exact runRegular hT hreg hl he
  · intro x hx
    obtain ⟨hl,hr,he⟩ := hs x hx
    exact runExponent hj ht hl hr he

/-- The analytic comparison uses only one compact rectangle at each j. -/
theorem fixedContour : FixedContour := by
  intro j hj
  obtain ⟨T,ht,hc,hreg⟩ := runHeight j
  have hT : 0 < T := lt_of_le_of_lt (by positivity) ht
  have hor (y : ℝ) (hy : |y| = T) :=
    compact_sides hj ht hreg (by norm_num : (0:ℝ) ≤ 2) (fun x => (x:ℂ) + y*I)
      (by fun_prop) (by
        intro x hx
        simpa [hy] using hx)
  have bot := (Complex.continuous_im.tendsto _).comp (hor (-T) (by rw [abs_neg, abs_of_pos hT]))
  have top := (Complex.continuous_im.tendsto _).comp (hor T (abs_of_pos hT))
  have left := (Complex.continuous_re.tendsto _).comp
    (compact_sides hj ht hreg (neg_le_self hT.le) (fun t => (t:ℂ)*I)
      (by fun_prop) (by intro x _; simp))
  have hv := (((bot.sub top).sub left).div_const (2 * Real.pi)).sub (runRightTail hj ht)
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, zero_div] at hv
  apply hv.congr'
  filter_upwards with h
  have he := runRectangle_identity (a := 0) (by norm_num) le_rfl hT hreg (heatTransform h (h / j))
    (by unfold heatTransform; fun_prop) (runHeat_conj j h)
  rw [Complex.ofReal_zero, zero_add, hc, runHeatTrace] at he
  change (RectangleIntegral' (runKernel j h) _ _).re = _ at he
  rw [sides] at he
  have hri (z : ℂ) (r : ℝ) : (z / (r:ℂ)).im = z.im / r := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv]
  have hrr (z : ℂ) (r : ℝ) : (z / (r:ℂ)).re = z.re / r := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Function.comp_apply, hri, hrr, runContourError]
  have aux (d B U V L Z M R Q : ℝ) (hr : R ≠ 0)
      (hid : (B - U + V - L) / d = M - R*Z) :
      (B/R-U/R-L/R)/d - (Q-V/d)/R = (M-Q)/R-Z := by
    rw [show M = (B-U+V-L)/d + R*Z by linarith only [hid]]
    rw [sub_div (_ + R*Z) Q, add_div, mul_div_cancel_left₀ _ hr]
    ring
  exact aux _ _ _ _ _ _ _ _ _ (runScale_pos j h).ne' he

#print axioms fixedContour

end RiemannResearch.Analysis.PrimeRuns
