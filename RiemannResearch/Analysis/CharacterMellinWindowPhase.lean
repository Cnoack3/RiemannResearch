import RiemannResearch.Analysis.EulerWindowCompression
import RiemannResearch.Probability.GramNormalizedWindowLaw
import RiemannResearch.Probability.ContinuousProjectionKernel
import RiemannResearch.RH.BurnolZeroFactors
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# What a critical-line window Gram can detect about a fixed zero

Burnol's half-plane factor inserts a zero on the right of the line while its
boundary action preserves the full Gram and every window Gram. The companion
is an analytic multiplier construction. Its arithmetic identification as
another Dirichlet L-function is neither used nor asserted.

An actual zero *on* the line has a different effect on a pointwise kernel:
it forces the diagonal to vanish for every finite centered dictionary.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate BigOperators ComplexOrder

namespace RiemannResearch.ImprimitiveEuler.WindowPhase
open RiemannResearch.RH.Burnol RiemannResearch.WindowComparison
open ProbabilityTheory.ContinuousProjectionDPP

private theorem denominator_ne {ρ s : ℂ} (hρ : 1 / 2 < ρ.re) (hs : 1 / 2 ≤ s.re) :
    s - (1 - star ρ) ≠ 0 := by
  intro hz
  have he := congrArg Complex.re (sub_eq_zero.mp hz)
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re] at he
  linarith

/-- The rational multiplier is analytic at every point in the closed right half-plane. -/
theorem factor_analyticAt {ρ s : ℂ} (hρ : 1 / 2 < ρ.re) (hs : 1 / 2 ≤ s.re) :
    AnalyticAt ℂ (halfPlaneFactor ρ) s := by
  change AnalyticAt ℂ (fun z : ℂ => (z - ρ) / (z - (1 - star ρ))) s
  exact (analyticAt_id.sub analyticAt_const).div
    (analyticAt_id.sub analyticAt_const) (denominator_ne hρ hs)

def insertZero (ρ : ℂ) (f : ℂ → ℂ) (s : ℂ) : ℂ := halfPlaneFactor ρ s * f s

theorem insertZero_analyticAt {ρ s : ℂ} (hρ : 1 / 2 < ρ.re) (hs : 1 / 2 ≤ s.re)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) : AnalyticAt ℂ (insertZero ρ f) s :=
  (factor_analyticAt hρ hs).mul hf

@[simp] theorem insertZero_self (ρ : ℂ) (f : ℂ → ℂ) : insertZero ρ f ρ = 0 := by
  simp [insertZero, halfPlaneFactor]

theorem factor_unit {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (x : ℝ) :
    ‖halfPlaneFactor ρ (critical x)‖ = 1 := by
  have h := halfPlaneFactor_boundary_normSq ρ (critical x) (critical_re x)
    (denominator_ne hρ (le_of_eq (critical_re x).symm))
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (halfPlaneFactor ρ (critical x))]

def boundaryTwist {n : ℕ} (ρ : ℂ) (v : Fin n → ℝ → ℂ) (i : Fin n) (x : ℝ) : ℂ :=
  halfPlaneFactor ρ (critical x) * v i x

/-- Entrywise equality, on any frequency set and also on the full line. -/
theorem twist_gramOn {n : ℕ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (v : Fin n → ℝ → ℂ) (W : Set ℝ) :
    gramOn (boundaryTwist ρ v) W = gramOn v W := by
  ext i j
  change (∫ x in W, star (boundaryTwist ρ v i x) * boundaryTwist ρ v j x) =
    ∫ x in W, star (v i x) * v j x
  apply integral_congr_ae
  filter_upwards with x
  let B := halfPlaneFactor ρ (critical x)
  have hB : ‖B‖ = 1 := factor_unit hρ x
  have hu : star B * B = 1 := by simp [Complex.conj_mul', hB]
  change star (B * v i x) * (B * v j x) = _
  rw [star_mul]
  calc
    _ = (star B * B) * (star (v i x) * v j x) := by ring
    _ = _ := by rw [hu, one_mul]

private theorem congr_compression {n : ℕ} {G G' H H' : Mat (Fin n)}
    (g : G.PosDef) (g' : G'.PosDef) (eg : G = G') (eh : H = H') :
    compression g H = compression g' H' := by
  subst G'
  subst H'
  rfl

/-- In particular every coefficient of every finite window Fredholm determinant agrees. -/
theorem twist_compression {n : ℕ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (v : Fin n → ℝ → ℂ) (W : Set ℝ) (g : (fullGram v).PosDef)
    (g' : (fullGram (boundaryTwist ρ v)).PosDef) :
    compression g' (gramOn (boundaryTwist ρ v) W) = compression g (gramOn v W) :=
  congr_compression g' g (twist_gramOn hρ v univ) (twist_gramOn hρ v W)

theorem twist_fredholm {n : ℕ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (v : Fin n → ℝ → ℂ) (W : Set ℝ) (g : (fullGram v).PosDef) (z : ℂ) :
    let g' : (fullGram (boundaryTwist ρ v)).PosDef := by
      change (gramOn (boundaryTwist ρ v) univ).PosDef
      rw [twist_gramOn hρ]
      exact g
    (1 + z • compression g' (gramOn (boundaryTwist ρ v) W)).det =
      (1 + z • compression g (gramOn v W)).det := by
  intro g'
  rw [twist_compression hρ v W g g']

/-- The critical-line restrictions of analytic companions coincide with the boundary twist. -/
theorem inserted_boundary {n : ℕ} (ρ : ℂ) (f : Fin n → ℂ → ℂ) (i : Fin n) (x : ℝ) :
    insertZero ρ (f i) (critical x) =
      boundaryTwist ρ (fun j y => f j (critical y)) i x := rfl

/-- A pointwise diagonal near one excludes a critical-line zero at that point. -/
theorem kernel_zero_at_character_zero {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r t : Fin n → ℝ) (c d : Fin n → ℂ) (J : Mat (Fin n)) {x : ℝ}
    (hz : χ.LFunction (critical x) = 0) :
    kernel (combineFeatures (fun i => pairedAngular χ (r i) (t i) (c i) (d i)) J) x x = 0 := by
  have hb := (centered_hasMellin_LFunction χ (s := critical x)
    (by rw [critical_re]; norm_num) (Or.inr (by rw [critical_re]; norm_num))).2
  have he : angularBase χ x = 0 := by simpa [angularBase, hz] using hb
  simp [kernel, combineFeatures, pairedAngular, he]

theorem locally_nonvanishing_of_diagonal {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r t : Fin n → ℝ) (c d : Fin n → ℂ) (J : Mat (Fin n)) (W : Set ℝ) (scale : ℂ)
    (h : ∀ x ∈ W, ‖scale *
      kernel (combineFeatures (fun i => pairedAngular χ (r i) (t i) (c i) (d i)) J) x x - 1‖ < 1) :
    ∀ x ∈ W, χ.LFunction (critical x) ≠ 0 := by
  intro x hx hz
  have hb := h x hx
  rw [kernel_zero_at_character_zero χ r t c d J hz] at hb
  simpa using hb

end RiemannResearch.ImprimitiveEuler.WindowPhase
