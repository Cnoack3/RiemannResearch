import RiemannResearch.Analysis.FZWordStrips
import RiemannResearch.Analysis.FZWordCovariance
import Mathlib.Tactic

/-!
# A weighted sum on a partition of the low band

Add one interval [x,x+s] at a time with weight 2x+s. Each new
covariance is computed against the whole previous sum. The two
polynomials record the first and second moments of this comparison.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


def stripTrial (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, v => stripTrial s n v + (2*(n*s)+s)*edgeStrip (n*s) (n*s+s) v

def stripMass (u s : ℝ) := 4*u^3/3 - u*s^2/3

def stripCost (u s : ℝ) :=
  stripMass u s - 16*u^5/15 + 4*u^3*s^2/9 - 2*u*s^4/45

theorem stripMass_step (u s : ℝ) :
    stripMass (u+s) s = stripMass u s + (2*u+s)^2*s := by
  unfold stripMass
  ring

theorem stripCost_step (u s : ℝ) :
    stripCost (u+s) s = stripCost u s - 2*(2*u+s)*s*stripMass u s +
      (2*u+s)^2 * (s+s^3/3-(2*u+s)*s^2) := by
  unfold stripCost stripMass
  ring

theorem trial_cross_limit (hRH : RiemannHypothesis) {a b s : ℝ} (n : ℕ)
    (hs : 0 ≤ s) (ha : n * s ≤ a) (hb : a ≤ b) (hu : b + n * s ≤ 1) :
    Tendsto (fun T => edgeForm T (edgeStrip a b) (stripTrial s n)) atTop
      (𝓝 (-((b-a)*stripMass (n*s) s))) := by
  induction n with
  | zero =>
    simp [stripTrial,edgeForm,pairMean,stripMass]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ha hu ⊢
    have hx : 0 ≤ (n : ℝ)*s := by positivity
    have h := (ih (by linarith) (by linarith)).add
      ((strip_cross_limit hRH hx hs ha hb hu).const_mul (2*(n*s)+s))
    simp_rw [show stripTrial s (n+1) =
        (fun v => stripTrial s n v + (2*(n*s)+s)*edgeStrip (n*s) (n*s+s) v) from rfl,
      edgeForm_add]
    rw [stripMass_step]
    convert h using 2
    ring

theorem trial_cost_limit (hRH : RiemannHypothesis) {s : ℝ} (n : ℕ)
    (hs : 0 ≤ s) (hu : 2 * (n * s) ≤ 1) :
    Tendsto (fun T => edgeForm T (stripTrial s n) (stripTrial s n)) atTop
      (𝓝 (stripCost (n*s) s)) := by
  induction n with
  | zero =>
    simp [stripTrial,edgeForm,pairMean,stripCost,stripMass]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu ⊢
    have hx : 0 ≤ (n : ℝ)*s := by positivity
    have h₁ := ih (by linarith)
    have h₂ := trial_cross_limit hRH (a:=n*s) (b:=n*s+s) n hs le_rfl
      (by linarith) (by linarith)
    have h₃ := strip_self_limit hRH hx hs hu
    have h := (h₁.add (h₂.const_mul (2*(2*(n*s)+s)))).add
      (h₃.const_mul ((2*(n*s)+s)^2))
    simp_rw [show stripTrial s (n+1) =
        (fun v => stripTrial s n v + (2*(n*s)+s)*edgeStrip (n*s) (n*s+s) v) from rfl,
      edgeForm_square,edgeForm_symm _ (stripTrial s n) (edgeStrip (n*s) (n*s+s))]
    rw [stripCost_step]
    convert h using 2
    ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.stripCost_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripCost_step

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trial_cross_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trial_cross_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trial_cost_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trial_cost_limit

end RiemannResearch.Analysis.AnnularPairs
