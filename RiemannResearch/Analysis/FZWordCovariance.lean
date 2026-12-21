import RiemannResearch.Analysis.FZWordStrips
import RiemannResearch.Analysis.FZDyadicInterior
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZShiftSecond
import Mathlib.Tactic

/-!
# Low covariances on disjoint intervals

For x ≥ y the limiting kernel is y + y³/3 - x y². The difference
at two high endpoints gives a negative covariance whenever all
four sums of endpoints lie in the known band.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


theorem edgeWave_limit (hRH : RiemannHypothesis) {x y : ℝ}
    (hy : 0 ≤ y) (hx : y ≤ x) (hu : x + y ≤ 1) :
    Tendsto (fun T => edgeForm T (edgeWave x) (edgeWave y)) atTop
      (𝓝 (y + y^3/3 - x*y^2)) := by
  have h (z : ℝ) (h₁ : 0 ≤ z) (h₂ : z ≤ 1) :
      Tendsto (fun T => tentPower T z) atTop (𝓝 (z+z^3/3)) :=
    tent_limit_closed hRH h₁ h₂
  have h₀ := ((h x (by linarith) (by linarith)).add (h y hy (by linarith))).sub
    (((h (x+y) (by linarith) hu).add (h (x-y) (by linarith) (by linarith))).div_const 2)
  simp_rw [edgeWave_gram _ hy hx]
  convert h₀ using 2
  ring

theorem strip_wave_limit (hRH : RiemannHypothesis) {a b y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ a) (hb : a ≤ b) (hu : b + y ≤ 1) :
    Tendsto (fun T => edgeForm T (edgeStrip a b) (edgeWave y)) atTop
      (𝓝 (-((b-a)*y^2))) := by
  have h := (edgeWave_limit hRH hy (ha.trans hb) hu).sub
    (edgeWave_limit hRH hy ha (by linarith))
  have he (T : ℝ) : edgeForm T (edgeStrip a b) (edgeWave y) =
      edgeForm T (edgeWave b) (edgeWave y) - edgeForm T (edgeWave a) (edgeWave y) := by
    rw [edgeForm_symm,edgeForm_strip,edgeForm_symm T _ (edgeWave b),
      edgeForm_symm T _ (edgeWave a)]
  simp_rw [he]
  convert h using 2
  ring

theorem strip_cross_limit (hRH : RiemannHypothesis) {a b x s : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) (ha : x + s ≤ a) (hb : a ≤ b) (hu : b + (x + s) ≤ 1) :
    Tendsto (fun T => edgeForm T (edgeStrip a b) (edgeStrip x (x+s))) atTop
      (𝓝 (-((b-a)*(2*x+s)*s))) := by
  have h := (strip_wave_limit hRH (add_nonneg hx hs) ha hb hu).sub
    (strip_wave_limit hRH hx (by linarith : x ≤ a) hb (by linarith))
  simp_rw [edgeForm_strip]
  convert h using 2
  ring

theorem strip_self_limit (hRH : RiemannHypothesis) {x s : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hu : 2 * (x + s) ≤ 1) :
    Tendsto (fun T => edgeForm T (edgeStrip x (x+s)) (edgeStrip x (x+s))) atTop
      (𝓝 (s + s^3/3 - (2*x+s)*s^2)) := by
  have h₁ := edgeWave_limit hRH hx le_rfl (by linarith)
  have h₂ := edgeWave_limit hRH (add_nonneg hx hs) le_rfl (by linarith)
  have h₃ := edgeWave_limit hRH hx (show x ≤ x+s by linarith) (by linarith)
  have he (T : ℝ) : edgeForm T (edgeStrip x (x+s)) (edgeStrip x (x+s)) =
      edgeForm T (edgeWave (x+s)) (edgeWave (x+s)) + edgeForm T (edgeWave x) (edgeWave x)
        - 2*edgeForm T (edgeWave (x+s)) (edgeWave x) := by
    rw [edgeForm_strip,edgeForm_symm T _ (edgeWave (x+s)),edgeForm_strip,
      edgeForm_symm T (edgeStrip x (x+s)) (edgeWave x),edgeForm_strip,
      edgeForm_symm T (edgeWave x) (edgeWave (x+s))]
    ring
  simp_rw [he]
  convert ((h₂.add h₁).sub (h₃.const_mul 2)) using 2
  ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeWave_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeWave_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.strip_cross_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strip_cross_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.strip_self_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strip_self_limit

end RiemannResearch.Analysis.AnnularPairs
