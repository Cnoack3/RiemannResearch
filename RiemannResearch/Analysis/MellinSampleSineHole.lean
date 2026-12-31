import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SineVoidInterval
import RiemannResearch.Probability.SineProcessExistence
import RiemannResearch.Probability.OrderedPalmPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hole probabilities for the ordinary sine process

Source: *Mellin sampling at zeta ordinates*, page 2. The ordinary sine
void determinant on a translated interval of length 2D is at most
exp(-2D). For a simultaneous hole one prescribed center suffices.
-/

noncomputable section
open Filter MeasureTheory Set
namespace RiemannResearch.Analysis.MellinSampleTails
open PrimeCountingWindow UnitProbe
open RiemannResearch.Probability.OrderedPalm

theorem ordinary_hole_at (q : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    (ordinarySine : Measure Config).real {ω | ∀ i, D < |pos ω i - q|} ≤
      Real.exp (-2*D) := by
  have hs : {ω | ∀ i, D < |pos ω i - q|} ⊆ void (Ioc (q-D) (q+D)) := by
    intro ω hω i hi
    exact (hω i).not_ge (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩)
  apply (measureReal_mono hs).trans
  rw [ordinarySine_spec.1.interval, show q+D-(q-D) = 2*D by ring, neg_mul]
  exact (sineFredholmVoid_bounds (by positivity)).2

theorem ordinary_centered_hole {D : ℝ} (hD : 0 < D) :
    (ordinarySine : Measure Config).real {ω | ∀ i, D < |pos ω i|} ≤
      Real.exp (-2*D) := by
  simpa only [sub_zero] using ordinary_hole_at 0 hD.le

theorem ordinary_shifted_hole {S : Finset ℝ} (hS : S.Nonempty) {D : ℝ} (hD : 0 ≤ D) :
    (ordinarySine : Measure Config).real (shiftedHole pos S D) ≤ Real.exp (-2*D) := by
  obtain ⟨q,hq⟩ := hS
  have hm : shiftedHole pos S D ⊆ {ω | ∀ i, D < |pos ω i - q|} := fun ω hω i => hω i q hq
  exact (measureReal_mono hm).trans (ordinary_hole_at q hD)

theorem ordinary_hole_bound {S : Finset ℝ} (hS : S.Nonempty) :
    ∀ᶠ D : ℝ in atTop,
      (ordinarySine : Measure Config).real (shiftedHole pos S D) ≤ 4 * (D^2)⁻¹ :=
  sine_hole hS (fun _ h => ordinary_centered_hole h)

theorem measurable_shifted_hole (S : Finset ℝ) (D : ℝ) :
    MeasurableSet (shiftedHole pos S D) := by
  have he : shiftedHole pos S D =
      ⋂ i : ℤ, ⋂ q : S, {ω | D < |pos ω i - q.val|} := by
    ext ω
    simp [shiftedHole]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
    measurableSet_lt measurable_const ((measurable_pos i).sub measurable_const).abs

/-- The simultaneous hole for a product of the actual unit readings. -/
def sineHole (s : Finset Center) (D : ℝ) : Set Config :=
  {ω | ∀ i, ∀ q ∈ s, D < |pos ω i - loc q|}

theorem sineHole_eq (s : Finset Center) (D : ℝ) :
    sineHole s D = shiftedHole pos (s.image loc) D := by
  ext ω
  constructor
  · intro h i q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    exact h i r hr
  · intro h i q hq
    exact h i _ (Finset.mem_image_of_mem loc hq)

theorem measurable_sineHole (s : Finset Center) (D : ℝ) :
    MeasurableSet (sineHole s D) := by
  rw [sineHole_eq]
  exact measurable_shifted_hole _ _

theorem sineHole_bound {s : Finset Center} (hs : s.Nonempty) :
    ∀ᶠ D : ℝ in atTop, (ordinarySine : Measure Config).real (sineHole s D) ≤ 4 * (D^2)⁻¹ := by
  simp_rw [sineHole_eq]
  exact ordinary_hole_bound (hs.image loc)

end RiemannResearch.Analysis.MellinSampleTails
