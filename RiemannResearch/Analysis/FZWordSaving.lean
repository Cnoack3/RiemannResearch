import RiemannResearch.Analysis.FZWordStrips
import RiemannResearch.Analysis.FZWordTrial
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZEdgeHigh
import Mathlib.Tactic

/-!
# A finite majorant and the limiting gain for every c+r below two

Fix the width and the number of low intervals before the height tends
to infinity. Refining the partition only after that limit avoids any
assumption about rates in the known low-frequency theorem.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


def stripMajor (T r c s t : ℝ) (n : ℕ) :=
  let f := edgeStrip ((c-r)/2) ((c+r)/2)
  let g := stripTrial s n
  shiftedPairs T r 0 + 2*t/r * edgeForm T f g + t^2 * edgeForm T g g

def stripGain (u s t : ℝ) := 2*t*stripMass u s - t^2*stripCost u s

theorem stripMajor_exact {r : ℝ} (hr : 0 < r) (T c s t : ℝ) (n : ℕ) :
    let f := edgeStrip ((c-r)/2) ((c+r)/2)
    let g := stripTrial s n
    let h := fun v => f v + r*t*g v
    r^2*(stripMajor T r c s t n - shiftedPairs T r c) = edgeForm T h h := by
  dsimp only [stripMajor]
  rw [edgeForm_square,edgeStrip_exact,
    show (c+r)/2 - (c-r)/2 = r by ring,show (c-r)/2 + (c+r)/2 = c by ring]
  field_simp
  ring

theorem stripMajor_limit (hRH : RiemannHypothesis) {r c s : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (n : ℕ) (hs : 0 ≤ s)
    (hu : (c + r) / 2 + n * s ≤ 1) (t : ℝ) :
    Tendsto (fun T => stripMajor T r c s t n) atTop
      (𝓝 (1/r+r/3 - stripGain (n*s) s t)) := by
  have hx : 0 ≤ (n : ℝ)*s := by positivity
  have h₁ := shifted_center hRH hr (by linarith)
  have h₂ := trial_cross_limit hRH (a:=(c-r)/2) (b:=(c+r)/2) n hs
    (by linarith) (by linarith) hu
  have h₃ := trial_cost_limit hRH n hs (by linarith)
  unfold stripMajor
  convert (h₁.add (h₂.const_mul (2*t/r))).add (h₃.const_mul (t^2)) using 2
  unfold stripGain
  field_simp
  ring

def stripSaving (d : ℝ) := 5*d^3/(30-6*d^2)

theorem stripSaving_eq {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    stripGain (d/2) 0 (5/(5-d^2)) = stripSaving d := by
  have h : 0 < 5-d^2 := by nlinarith
  unfold stripSaving stripGain stripCost stripMass
  rw [show 30-6*d^2 = 6*(5-d^2) by ring]
  field_simp
  ring

theorem stripSaving_limit {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    Tendsto (fun n : ℕ => stripGain (d/2) (d/2/n) (5/(5-d^2))) atTop (𝓝 (stripSaving d)) := by
  rw [← stripSaving_eq hd hu]
  have hc : ContinuousAt (fun s => stripGain (d/2) s (5/(5-d^2))) 0 := by
    unfold stripGain stripCost stripMass
    fun_prop
  exact hc.tendsto.comp (tendsto_natCast_atTop_atTop.const_div_atTop (d/2))

theorem shifted_strip_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c + r ≤ 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ 1/r+r/3 - stripSaving (2-c-r) + ε := by
  let d := 2-c-r
  have hd : 0 ≤ d := by unfold d; linarith
  have hd' : d ≤ 1 := by unfold d; linarith
  obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((stripSaving_limit hd hd').eventually_const_le
      (sub_lt_self _ (half_pos he)))).exists
  let s := d/2/n
  let t := 5/(5-d^2)
  have hs : 0 ≤ s := by unfold s; positivity
  have hn' : (n : ℝ)*s = d/2 := mul_div_cancel₀ _ (by positivity)
  have hx : (c + r) / 2 + n * s ≤ 1 := by rw [hn']; unfold d; linarith
  have h := stripMajor_limit hRH hr hc n hs hx t
  rw [hn'] at h
  change stripSaving d - ε/2 ≤ stripGain (d/2) s t at hg
  filter_upwards [h.eventually_le_const (lt_add_of_pos_right _ (half_pos he)),
    eventually_gt_atTop (1 : ℝ)] with T hT ht
  have hb : 0 ≤ r^2 * (stripMajor T r c s t n - shiftedPairs T r c) := by
    rw [stripMajor_exact hr]
    exact edgeForm_nonneg ht _
  have hq := nonneg_of_mul_nonneg_right hb (by positivity : 0 < r^2)
  change shiftedPairs T r c ≤ 1/r+r/3 - stripSaving d + ε
  linarith only [hg,hT,hq]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.stripMajor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripMajor_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.stripMajor_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripMajor_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.stripSaving_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripSaving_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_strip_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_strip_of_RH

end RiemannResearch.Analysis.AnnularPairs
