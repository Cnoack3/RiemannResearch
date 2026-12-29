import RiemannResearch.Analysis.OrdinateBandResolvent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RiemannResearch.Analysis.JacobiMajorLimit
import RiemannResearch.Analysis.JacobiLagSeries
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# One-frequency rigidity for the actual complementary arc

The dyadic phases lie in a common semicircle when |t| log 2 < π.
In that band, convergence to the negative profile even at one frequency
is equivalent to vanishing normalized twin mass. This is an obstruction
to strict saving, not a proof of the required sign.
-/
noncomputable section
open Finset Filter Zeta23 MeasureTheory
open RiemannResearch.NumberTheory.GRHProgressions
open scoped Topology
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi TwinDelta TwinPowerTransfer CalibratedTwins

def normalizedMinor (R : ℕ → ℕ → ℝ) (X : ℕ) (t : ℝ) : ℂ :=
  (massScale X : ℂ) * arc X (R X) (mellinTest X t) (majorSet X (quarterCut X))ᶜ

theorem half_band_lower {X : ℕ} (hx : 0 < X) {t : ℝ} (ht : |t| * Real.log 2 < Real.pi) :
    Real.cos (|t| * Real.log 2 / 2) * (delta X : ℝ) ≤ ‖twinWave X t‖ := by
  let c := Real.cos (|t| * Real.log 2 / 2)
  let w := Complex.exp (↑(-(t * Real.log 2 / 2)) * Complex.I)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
      zero_mul, sub_zero, Real.exp_zero]
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have h (n : ℕ) (hn : n ∈ block X) : c ≤ (w * mellinTest X t n).re := by
    have hlo : 1 ≤ (n:ℝ)/X := by
      rw [le_div_iff₀ hX, one_mul]
      exact_mod_cast (mem_Ioc.mp hn).1.le
    have hhi : (n:ℝ)/X ≤ 2 := by
      rw [div_le_iff₀ hX]
      exact_mod_cast (mem_Ioc.mp hn).2
    let y := Real.log ((n:ℝ)/X)
    have hy : |y - Real.log 2 / 2| ≤ Real.log 2 / 2 := by
      have hy₁ : 0 ≤ y := Real.log_nonneg hlo
      have hy₂ : y ≤ Real.log 2 := Real.log_le_log (by linarith : 0 < (n:ℝ)/X) hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have he : w * mellinTest X t n =
        Complex.exp (↑(t * (y - Real.log 2 / 2)) * Complex.I) := by
      unfold w mellinTest y
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he,Complex.exp_ofReal_mul_I_re,← Real.cos_abs]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg t)).trans_eq (by ring)
  have hh : c * (delta X : ℝ) ≤ (w * twinWave X t).re := by
    rw [delta_sum,Nat.cast_sum,twinWave,mul_sum,mul_sum,Complex.re_sum]
    refine sum_le_sum fun n hn => ?_
    rw [← mul_assoc,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (h n hn) (Nat.cast_nonneg _)
  exact hh.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,hw,one_mul]))

variable {η : ℕ → ℝ} {P : ℕ → Packet}

theorem actual_minor_cancellation_iff (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    {t : ℝ} (ht : |t| * Real.log 2 < Real.pi) :
    Tendsto (fun X => normalizedMinor (fun n => read n (η n) (P n)) X t) atTop
        (𝓝 (-((lagSeries : ℂ) * dyadicProfile t))) ↔
      Tendsto twinMass atTop (𝓝 0) := by
  let R := fun n => read n (η n) (P n)
  let A := fun X => normalizedMajor R quarterCut X t
  let N := fun X => normalizedMinor R X t
  let B := fun X => (massScale X : ℂ) * twinWave X t
  have hs : ∀ᶠ X in atTop, A X + N X = B X := by
    filter_upwards [hp, uniform_ball rh] with X h hu
    unfold A N B normalizedMajor normalizedMinor R
    rw [← mul_add]
    exact congrArg ((massScale X : ℂ) * ·) (arc_split (hu _ h.1 _ h.2) (major_measurable _ _) _)
  have hA := actual_normalized_limit rh grh hp t
  have hw (X) : ‖B X‖ = massScale X * ‖twinWave X t‖ := by
    unfold B
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (massScale_nonneg _)]
  constructor
  · intro hn
    have hab := hA.add hn
    rw [add_neg_cancel] at hab
    have hb : Tendsto B atTop (𝓝 0) := hab.congr' hs
    let c := Real.cos (|t| * Real.log 2 / 2)
    have hc : 0 < c := by
      have hl : 0 ≤ |t| * Real.log 2 := by positivity
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
    have hm := hb.norm.div_const c
    rw [norm_zero,zero_div] at hm
    refine squeeze_zero' (Eventually.of_forall twinMass_nonneg) ?_ hm
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    rw [le_div_iff₀ hc,hw,twinMass,mul_assoc,mul_comm (delta X : ℝ)]
    exact mul_le_mul_of_nonneg_left (half_band_lower hx ht) (massScale_nonneg X)
  · intro hm
    have hb : Tendsto B atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun X => ?_) hm
      rw [hw]
      exact mul_le_mul_of_nonneg_left (twinWave_bound X t) (massScale_nonneg X)
    have h := hb.sub hA
    rw [zero_sub] at h
    exact h.congr' (hs.mono fun X hX => by change B X - A X = N X; rw [← hX,add_sub_cancel_left])

theorem strict_excludes_cancellation (rh : RiemannHypothesis) (grh : Goldbach.GRH)
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hs : MinorSaving (fun n => read n (η n) (P n)) quarterCut T (3 * Real.pi * lagSeries ^ 2))
    {t : ℝ} (ht : |t| * Real.log 2 < Real.pi) :
    ¬ Tendsto (fun X => normalizedMinor (fun n => read n (η n) (P n)) X t) atTop
      (𝓝 (-((lagSeries : ℂ) * dyadicProfile t))) := by
  rw [actual_minor_cancellation_iff rh grh hp ht]
  intro h
  obtain ⟨c,hc,hf⟩ := (twins_of_strict_saving rh grh hp hT hs).1
  obtain ⟨X,hx,hl⟩ := (hf.and_eventually (h.eventually (Iio_mem_nhds hc))).exists
  exact (not_lt.mpr hx) hl

/-- The exact packet of the ordinate band needs no external stability
certificate. We take the constant positive smoothing parameter 1. -/
theorem bandPacket_capture (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    (∀ t : ℝ, Tendsto (fun X =>
        normalizedMajor (fun n => read n 1 (bandPacket n)) quarterCut X t)
      atTop (𝓝 ((lagSeries : ℂ) * dyadicProfile t))) ∧
    (∫ t, ‖(lagSeries : ℂ) * dyadicProfile t‖ ^ 2) = 3 * Real.pi * lagSeries ^ 2 ∧
    FixedCapture (fun n => read n 1 (bandPacket n)) quarterCut (3 * Real.pi * lagSeries ^ 2) := by
  have hp : ∀ᶠ X : ℕ in atTop, 0 < (1:ℝ) ∧ Near X 1 (bandPacket X) := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    exact ⟨one_pos,center_near hX one_pos⟩
  exact ⟨actual_normalized_limit rh grh (η := fun _ => 1) (P := bandPacket) hp,
    profile_energy lagSeries,actual_fixedCapture rh grh (η := fun _ => 1) (P := bandPacket) hp⟩

run_cmd do
  for decl in [``bandPacket_capture, ``half_band_lower,
      ``actual_minor_cancellation_iff, ``strict_excludes_cancellation] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
