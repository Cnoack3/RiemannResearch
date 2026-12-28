import RiemannResearch.Analysis.LogZetaTwinBand
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four triangular statistics of a centered log-prime band

Source: Mixed paper 4664. The triangular comparison is motivated by
B. Rodgers, Arithmetic consequences of the GUE conjecture for zeta zeros,
(10), (13), Theorem 2.4, https://brad-rodgers.github.io/gueandarith.MMJ.03312024.pdf.
The fixed-test limit from that paper is not used. Our frequencies are
scaled by 2X+2. We use the filtered weights of LogZetaTwinBand and allow
any finite background. The signed comparison retains both cross terms.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.RodgersTwinBand
open LogZetaTwinBand SignedJumpRigidity TentSpectralPairing TentFourierIntegral
open CalibratedTwins (count Twins)
open TwinPowerTransfer (block)
open MarkedFourierTail (tentTransform)

def combine (v : ℝ → ℝ) := 4 * v 2 - 5 * v (5/2) - 7 * v (7/2) + 8 * v 4

private theorem one_side {x : ℝ} (hx : 0 ≤ x) :
    combine (fun a => tent a x / a) = plateau (x-1) + plateau (-x-1) := by
  have hn : plateau (-x-1) = 0 := by
    unfold plateau
    rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num)]
  rw [hn, add_zero]
  unfold combine tent plateau
  simp only [abs_of_nonneg hx]
  rcases le_total x 2 with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith : (0:ℝ) ≥ 2-2 * -(x-1-2)),
        min_eq_right (by norm_num), max_eq_left (by linarith : (0:ℝ) ≤ 2-x),
        max_eq_left (by linarith : (0:ℝ) ≤ 5/2-x), max_eq_left (by linarith : (0:ℝ) ≤ 7/2-x),
        max_eq_left (by linarith : (0:ℝ) ≤ 4-x)]
    ring
  rw [max_eq_right (by linarith : 2-x ≤ 0)]
  rcases le_total x (5/2) with h' | h'
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith : (0:ℝ) ≤ 2-2 * -(x-1-2)),
        min_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ 5/2-x),
        max_eq_left (by linarith : (0:ℝ) ≤ 7/2-x), max_eq_left (by linarith : (0:ℝ) ≤ 4-x)]
    ring
  rw [max_eq_right (by linarith : 5/2-x ≤ 0)]
  rcases le_total x (7/2) with ht | ht
  · have hb : |x-1-2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [min_eq_left (le_max_of_le_right (by linarith)),
        max_eq_left (by linarith : (0:ℝ) ≤ 7/2-x), max_eq_left (by linarith : (0:ℝ) ≤ 4-x)]
    ring
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith : 7/2-x ≤ 0)]
  rcases le_total x 4 with hf | hf
  · rw [max_eq_right (by linarith : (0:ℝ) ≤ 2-2 * (x-1-2)),
        min_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ 4-x)]
    ring
  rw [max_eq_left (by linarith : 2-2 * (x-1-2) ≤ 0),
      min_eq_right (by norm_num), max_eq_right (by linarith : 4-x ≤ 0)]
  ring

/-- Both orientations of the original one-sided Fourier window. -/
theorem kernel (x : ℝ) :
    combine (fun a => tent a x / a) = plateau (x-1) + plateau (-x-1) := by
  rcases le_total 0 x with h | h
  · exact one_side h
  have he := one_side (neg_nonneg.mpr h)
  simp only [tent,abs_neg,neg_neg] at he
  rw [add_comm]
  exact he

def atoms (X : ℕ) : Measure ℝ :=
  ∑ n ∈ window X, ENNReal.ofReal (weight n) • Measure.dirac (freq X n)

instance (X : ℕ) : IsFiniteMeasure (atoms X) := by
  constructor
  unfold atoms
  induction window X using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn, Measure.add_apply]
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_, ih⟩
    simp [Measure.smul_apply, Measure.dirac_apply]

theorem sample (X : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂atoms X = ∑ n ∈ window X, weight n * f (freq X n) := by
  unfold atoms
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro n _
    have hw : 0 ≤ weight n := by rw [weight_eq]; split <;> positivity
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]
  · intro n _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def raw (X : ℕ) (a : ℝ) := cross (atoms X) (atoms X) (tent a) / a

theorem uncentered (X : ℕ) :
    combine (raw X) = 2 * correlation X := by
  have atPair (p q : ℕ) :
      weight p * (weight q * combine (fun a => tent a (freq X q - freq X p) / a)) =
        contribution X p q + contribution X q p := by
    rw [kernel, neg_sub]
    unfold contribution gap
    ring
  have hs := congrArg (fun f : ℕ → ℕ → ℝ =>
      ∑ p ∈ window X, ∑ q ∈ window X, f p q)
      (funext fun p => funext fun q => atPair p q)
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun p q => contribution X q p)] at hs
  rw [(integral_eq X).2, two_mul, ← hs]
  unfold combine raw cross
  simp only [sample,Finset.sum_div,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

/-- The centered energy computed from the difference of Fourier amplitudes. -/
def spectral (X : ℕ) (ν : Measure ℝ) (a : ℝ) :=
  (∫ ξ, tentTransform a ξ * power (atoms X) ν ξ) / a

def restore (X : ℕ) (ν : Measure ℝ) (a : ℝ) :=
  (cross (atoms X) ν (tent a) + cross ν (atoms X) (tent a) - cross ν ν (tent a)) / a

theorem at_scale (X : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] {a : ℝ} (ha : 0 ≤ a) :
    spectral X ν a + restore X ν a = raw X a := by
  rw [spectral, (centered_spectral (atoms X) ν ha).2, centered, restore, raw]
  ring

theorem centered_identity (X : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    combine (spectral X ν) + combine (restore X ν) = 2 * correlation X := by
  rw [← uncentered]
  unfold combine
  rw [← at_scale X ν (by norm_num : (0:ℝ) ≤ 2),
      ← at_scale X ν (by norm_num : (0:ℝ) ≤ 5/2),
      ← at_scale X ν (by norm_num : (0:ℝ) ≤ 7/2),
      ← at_scale X ν (by norm_num : (0:ℝ) ≤ 4)]
  ring

theorem crossing {X : ℕ} (hx : 3 ≤ X) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    -combine (restore X ν) < combine (spectral X ν) ↔ 0 < count (block X) := by
  rw [← positive_iff hx]
  have h := centered_identity X ν
  constructor <;> intro h' <;> linarith

theorem cofinal (ν : ℕ → Measure ℝ) [∀ X, IsFiniteMeasure (ν X)] :
    Twins ↔ ∃ᶠ X : ℕ in atTop, -combine (restore X (ν X)) < combine (spectral X (ν X)) := by
  rw [cofinal_iff]
  have h (X : ℕ) : 0 < correlation X ↔
      -combine (restore X (ν X)) < combine (spectral X (ν X)) := by
    have he := centered_identity X (ν X)
    constructor <;> intro h' <;> linarith
  simp_rw [h]

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.sample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.uncentered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uncentered

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.at_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_scale

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.centered_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_identity

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing

/-- info: 'RiemannResearch.Analysis.RodgersTwinBand.cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal

end RiemannResearch.Analysis.RodgersTwinBand
