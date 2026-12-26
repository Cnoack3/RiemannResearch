import RiemannResearch.Analysis.DyadicSineFirstIntensity
import RiemannResearch.Analysis.ActualOrdinatePathRectangles
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-sided comparison criterion for physical zeta correlations

Use the ordered factorial tests of Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441, Theorem 2(i). Only orders two and
higher enter. For each order, a lower estimate on positive probes and an
upper estimate on dominating probes suffice. The upper estimate need only
hold up to a prescribed error, with the dominating probe chosen before T.
These are research obligations. The theorem does not assume that the
observed zero process is determinantal.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight
open ActualOrdinatePath MontgomeryPositiveGap

variable {k : ℕ}
local notation "E" => (Fin (k+1) → ℝ)

private theorem label_summable {f : E → ℝ} (hs : HasCompactSupport f)
    {T : ℝ} (hT : 1 < T) (t : ℝ) :
    Summable (fun e : Fin (k+1) ↪ ℤ => f (fun i => scaledPosition T t (e i))) := by
  classical
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport f) from hs).isBounded.exists_norm_le
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  let J := Ico (signedCutoff (t - C / unfoldingScale T - 1))
    (signedCutoff (t + C / unfoldingScale T))
  have hJ : J.Finite := finite_Ico _ _
  apply summable_of_hasFiniteSupport
  refine ((Set.Finite.pi (fun _ : Fin (k+1) => hJ)).preimage
    (f := fun e : Fin (k+1) ↪ ℤ => (e : Fin (k+1) → ℤ))
    Function.Embedding.coe_injective.injOn).subset ?_
  intro e he i _
  let x := fun j => scaledPosition T t (e j)
  have hx : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from he)
  have ha : |x i| ≤ C := (show |x i| ≤ ‖x‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans (hC x hx)
  have hb : |signedOrdinate (e i) - t| ≤ C / unfoldingScale T :=
    (le_div_iff₀ hL).mpr (by simpa [x, scaledPosition, abs_mul, abs_of_pos hL, mul_comm] using ha)
  change e i ∈ Ico _ _
  rw [mem_Ico, ← not_lt, ← signedOrdinate_le_iff_cutoff, ← signedOrdinate_le_iff_cutoff]
  constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]

private theorem sine_integrable {f : E → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x : E =>
      f x * Matrix.det (fun i j => Real.sinc (Real.pi * (x i - x j)))) := by
  let d := fun x : E => Matrix.of (fun i j => Real.sinc (Real.pi * (x i - x j)))
  have hd : Continuous d := continuous_pi (fun i => continuous_pi (fun j =>
    Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))))
  exact (hc.mul hd.matrix_det).integrable_of_hasCompactSupport (hs.mul_right)

private theorem remainder_sub {f g : E → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (gc : Continuous g) (gs : HasCompactSupport g) {T : ℝ} (hT : 1 < T) :
    sineRemainder (f - g) T = sineRemainder f T - sineRemainder g T := by
  have hp : 0 < T := zero_lt_one.trans hT
  have he (t : ℝ) : physicalTest (f-g) T t = physicalTest f T t - physicalTest g T t :=
    (label_summable hs hT t).tsum_sub (label_summable gs hT t)
  unfold sineRemainder sineIntegral
  simp_rw [expected_eq_intervalMean hp, he, Pi.sub_apply, sub_mul]
  rw [intervalIntegral.integral_sub (physicalTest_intervalIntegrable hc hs hT)
    (physicalTest_intervalIntegrable gc gs hT),
    integral_sub (sine_integrable hc hs) (sine_integrable gc gs)]
  ring

/-- Bounded windows only. Order one is supplied by the actual zeta count. -/
def LowerSineTests : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ f : (Fin (k+1) → ℝ) → ℝ,
    Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, -ε ≤ sineRemainder f T

/-- The majorant may vary with the tolerance. A single positive exhaustion
per order is enough if its rescalings eventually dominate each probe. -/
def UpperSineCovers : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ f : (Fin (k+1) → ℝ) → ℝ,
    Continuous f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
    ∃ g, Continuous g ∧ HasCompactSupport g ∧ (∀ x, |f x| ≤ g x) ∧
      ∀ᶠ T in atTop, sineRemainder g T ≤ ε

/-- The opposite inequality for all tests follows by testing only positive
functions and subtracting from the upper envelope. -/
theorem conditionI_iff_lower_and_covers :
    ConditionI ↔ LowerSineTests ∧ UpperSineCovers := by
  rw [conditionI_iff_sineRemainder_tendsto_zero]
  constructor
  · intro h
    constructor
    · intro k _ f hc hs _ ε hε
      exact ((h k f hc hs).eventually_const_lt (neg_neg_of_pos hε)).mono fun _ ht => ht.le
    · intro k _ f hc hs ε hε
      refine ⟨fun x => |f x|, hc.abs, hs.abs, fun _ => le_rfl, ?_⟩
      exact ((h k _ hc.abs hs.abs).eventually_lt_const hε).mono fun _ ht => ht.le
  · rintro ⟨hl,hu⟩ k f hc hs
    by_cases hk : k = 0
    · subst k
      exact first_sineRemainder_tendsto_zero f hc hs
    have hk' := Nat.pos_of_ne_zero hk
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : 0 < ε/3 := by positivity
    obtain ⟨g,gc,gs,hd,hb⟩ := hu k hk' f hc hs _ he
    have hx := hl k hk' (g-f) (gc.sub hc) (gs.sub hs)
      (fun x => sub_nonneg.mpr ((le_abs_self _).trans (hd x))) _ he
    have hy := hl k hk' (g+f) (gc.add hc) (gs.add hs)
      (fun x => by
        rw [Pi.add_apply]
        linarith [(abs_le.mp (hd x)).1]) _ he
    filter_upwards [eventually_gt_atTop (1:ℝ),hb,hx,hy] with T hT hg hx' hy'
    have hp := remainder_sub (gc.add hc) (gs.add hs) hc hs hT
    rw [add_sub_cancel_right] at hp
    rw [remainder_sub gc gs hc hs hT] at hx'
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith

#print axioms conditionI_iff_lower_and_covers

end RiemannResearch.Analysis.AriasRodgersHeight
