import RiemannResearch.Analysis.FiniteDirichletTaylor
import RiemannResearch.Analysis.ContourLeftMesh
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ReciprocalHeightExclusion

/-!
# Fully finite arithmetic samples for a signed Landau rectangle

Every side is replaced by a finite uniform left mesh. The logarithmic
derivative at every mesh point is the quotient of two finite Dirichlet
Taylor polynomials from FiniteDirichletTaylor. Their coefficients involve
integer powers and logarithms, including composite indices. The three
cutoffs are nested. After choosing a sufficiently fine mesh take a large
Taylor degree, then a sufficiently long Dirichlet head. The latter cutoffs
may depend on the preceding ones. At a regular height the nested limit is
the exact Landau zero sum with analytic multiplicity. The approximants
contain no zeta values, contour integrals, zero data or other infinite sums.

The quotient uses Lean's convention for division by zero at exceptional
finite truncations. At a fixed regular contour and mesh each approximate
denominator is eventually nonzero by the convergence to the actual zeta
value. No rate uniform in the height or the frequency is asserted.
-/

noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FiniteLandauRectangle

open ActualZeroOrdinate ContourLeftMesh FiniteDirichletTaylor

abbrev arithmeticFilter : Filter (ℕ × ℕ × ℕ) := nested atTop cutoffs

private def edgeValue (u : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((u : ℂ)*(s-1/2))*logDeriv riemannZeta s

/-- Each mesh point uses a finite arithmetic logarithmic derivative. -/
def finiteEdgeValue (u : ℝ) (b : ℕ × ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((u : ℂ)*(s-1/2))*finiteLogDeriv b s

private def regularPoint (s : ℂ) : Prop :=
  -1 ≤ s.re ∧ s.re ≤ 2 ∧ 1 ≤ s.im ∧ riemannZeta s ≠ 0

private theorem edgeValue_continuousAt (u : ℝ) {s : ℂ} (hs : regularPoint s) :
    ContinuousAt (edgeValue u) s := by
  have hs1 : s ≠ 1 := by
    intro h
    have h1 := hs.2.2.1
    rw [h, Complex.one_im] at h1
    linarith
  have hζ : AnalyticAt ℂ riemannZeta s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact differentiableAt_riemannZeta hz
  have hw : ContinuousAt (fun z : ℂ => Complex.exp ((u : ℂ)*(z-1/2))) s := by fun_prop
  exact hw.mul (hζ.deriv.div hζ hs.2.2.2).continuousAt

private theorem finiteEdgeValue_tendsto (u : ℝ) {s : ℂ} (hs : regularPoint s) :
    Tendsto (fun b => finiteEdgeValue u b s) cutoffs (𝓝 (edgeValue u s)) :=
  tendsto_const_nhds.mul (finiteLogDeriv_tendsto hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)

/-- A uniform left mesh of finite readings on a parameterized side. -/
def finiteSide (u : ℝ) (curve : ℝ → ℂ) (a b : ℝ) (k : ℕ × ℕ × ℕ) : ℂ :=
  leftMesh (fun t => finiteEdgeValue u k.2 (curve t)) a b k.1

private theorem finiteSide_tendsto (u : ℝ) (curve : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous curve) (hr : ∀ t ∈ Set.Icc a b, regularPoint (curve t)) :
    Tendsto (finiteSide u curve a b) arithmeticFilter
      (𝓝 (∫ t in a..b, edgeValue u (curve t))) := by
  have h : ContinuousOn (fun t => edgeValue u (curve t)) (Set.Icc a b) := by
    intro t ht
    exact ((edgeValue_continuousAt u (hr t ht)).comp hc.continuousAt).continuousWithinAt
  apply tendsto_nested (leftMesh_tendsto hab h)
  intro n
  exact leftMesh_tendsto_of_pointwise hab (fun t ht => finiteEdgeValue_tendsto u (hr t ht)) n

def verticalPath (σ : ℂ) (t : ℝ) : ℂ := σ + t * I

def horizontalPath (t : ℝ) (σ : ℝ) : ℂ := (σ : ℂ) + t * I

private theorem vertical_tendsto {H : ℝ} (hH : 1 ≤ H) (u : ℝ)
    (σ : ℂ) (hσ : σ = -1 ∨ σ = 2) :
    Tendsto (finiteSide u (verticalPath σ) 1 H) arithmeticFilter
      (𝓝 (∫ t in (1:ℝ)..H, edgeValue u (verticalPath σ t))) := by
  apply finiteSide_tendsto u (verticalPath σ) hH (by unfold verticalPath; fun_prop)
  intro t ht
  have hy : (verticalPath σ t).im = t := by
    rcases hσ with h | h <;> simp [verticalPath,h]
  have hx : (verticalPath σ t).re = -1 ∨ (verticalPath σ t).re = 2 := by
    rcases hσ with h | h <;> simp [verticalPath,h]
  have hi : 1 ≤ (verticalPath σ t).im := by rw [hy]; exact ht.1
  have hn : riemannZeta (verticalPath σ t) ≠ 0 := by
    intro h
    have hz := positive_zero_in_strip h (by linarith)
    rcases hx with hj | hj <;> linarith [hz.2.1,hz.2.2]
  rcases hx with hj | hj <;> exact ⟨by linarith,by linarith,hi,hn⟩

private theorem horizontal_tendsto {t : ℝ} (ht : 1 ≤ t)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) (u : ℝ) :
    Tendsto (finiteSide u (horizontalPath t) (-1) 2) arithmeticFilter
      (𝓝 (∫ σ in (-1:ℝ)..2, edgeValue u (horizontalPath t σ))) := by
  apply finiteSide_tendsto u (horizontalPath t) (by norm_num : (-1:ℝ) ≤ 2)
    (by unfold horizontalPath; fun_prop)
  intro σ hσ
  have hx : (horizontalPath t σ).re = σ := by simp [horizontalPath]
  have hy : (horizontalPath t σ).im = t := by simp [horizontalPath]
  have hi : 1 ≤ (horizontalPath t σ).im := by rw [hy]; exact ht
  refine ⟨by rw [hx]; exact hσ.1,by rw [hx]; exact hσ.2,hi,?_⟩
  intro h
  exact hreg _ (positive_zero_in_strip h (by linarith)) hy

/-- Complete signed rectangle reading. All three coordinates of k are
finite natural numbers. Signs implement right minus left, bottom minus top. -/
def finiteLandauRectangle (H u : ℝ) (k : ℕ × ℕ × ℕ) : ℂ :=
  (1/(2*Real.pi) : ℂ)*finiteSide u (verticalPath 2) 1 H k -
  (1/(2*Real.pi) : ℂ)*finiteSide u (verticalPath (-1)) 1 H k +
  (1/(2*Real.pi*I) : ℂ)*(finiteSide u (horizontalPath 1) (-1) 2 k -
    finiteSide u (horizontalPath H) (-1) 2 k)

private theorem one_regular : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ 1 := by
  intro ρ hρ he
  have hm : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hρ, by linarith, he.le⟩
  simp [ActualZeroReciprocalConstant.cutoff_one_empty] at hm

/-- At every regular upper endpoint the complete nested arithmetic
limit is the signed, multiplicity-weighted Landau prefix. -/
theorem finiteLandauRectangle_tendsto {H : ℝ} (hH : 1 ≤ H)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H) (u : ℝ) :
    Tendsto (finiteLandauRectangle H u) arithmeticFilter (𝓝 (landauSum H u)) := by
  have hl := landauSum_sub_eq_four_sides 1 H u (by norm_num) hH one_regular hreg
  have h0 : landauSum 1 u = 0 := by
    simp [landauSum, ActualZeroOrdinate.sum, ActualZeroReciprocalConstant.cutoff_one_empty]
  rw [h0, sub_zero] at hl
  rw [hl]
  have hv₁ := (vertical_tendsto hH u 2 (Or.inr rfl)).const_mul (1/(2*Real.pi) : ℂ)
  have hv₂ := (vertical_tendsto hH u (-1) (Or.inl rfl)).const_mul (1/(2*Real.pi) : ℂ)
  have hh₁ := horizontal_tendsto (le_refl (1:ℝ)) one_regular u
  have hh₂ := horizontal_tendsto hH hreg u
  exact (hv₁.sub hv₂).add ((hh₁.sub hh₂).const_mul (1/(2*Real.pi*I) : ℂ))

/-- info: 'RiemannResearch.Analysis.FiniteLandauRectangle.finiteLandauRectangle_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteLandauRectangle_tendsto

end RiemannResearch.Analysis.FiniteLandauRectangle
