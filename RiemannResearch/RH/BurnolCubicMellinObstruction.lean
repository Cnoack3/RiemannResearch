import RiemannResearch.RH.BurnolCubicRowCorrelations
import RiemannResearch.RH.LocalizedMellinObstruction
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A localized Mellin obstruction for the cubic interior

The exact fitted head shifts the lower endpoint of the Mellin test to N+1.
A right zero forces polynomial growth of the actual interior, even after
subtracting its vanishing far tail. Cofinal subpower upper bounds suffice for
RH. No such upper bounds are assumed in computing the finite obstruction.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto CoefficientStabilization

theorem localized_mellin_floor {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : (1/2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    ((2 * s.re - 1) / ‖s‖ ^ 2) * ((N : ℝ) + 1) ^ (2 * s.re - 1) - 16 / N ≤
      interior N := by
  have hb := legal_exact_head_residual_power_lower {j : ℕ | 0 < j} (fun _ hj => hj)
    (closedSpace_le_legalClosure (trial_legal N)) (N+1) (Nat.succ_pos _)
    (fun j hj hjN => (trial_value N j).trans (value_head hN hj (by omega))) s hs hs1 hz
  rw [error_split hN] at hb
  push_cast at hb
  linarith only [hb, far_le hN]

private theorem scalePower_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ a) atTop atTop := by
  have hb : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop ha).comp hb

theorem eventually_power_lt_interior {s : ℂ} (hs : (1/2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a < 2 * s.re - 1) :
    ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) ^ a < interior N := by
  let c := (2 * s.re - 1) / ‖s‖ ^ 2
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hc : 0 < c := div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hs0))
  have ht := scalePower_atTop (sub_pos.mpr ha')
  filter_upwards [ht.eventually (eventually_gt_atTop (2 / c)), eventually_ge_atTop (16:ℕ)]
    with N hlarge hN
  let B : ℝ := (N : ℝ) + 1
  have hb : 0 < B := by dsimp [B]; positivity
  change 2 / c < B ^ (2 * s.re - 1 - a) at hlarge
  have hfac : 2 < c * B ^ (2 * s.re - 1 - a) := by
    simpa only [mul_comm c] using (div_lt_iff₀ hc).mp hlarge
  have heq : B ^ (2 * s.re - 1) = B ^ (2 * s.re - 1 - a) * B ^ a := by
    rw [← Real.rpow_add hb]; ring_nf
  have hbig : 2 * B ^ a < c * B ^ (2 * s.re - 1) := by
    rw [heq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hfac (Real.rpow_pos_of_pos hb a)
  have hone : 1 ≤ B ^ a := Real.one_le_rpow (by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) N]) ha
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hf : 16 / (N:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hfloor := localized_mellin_floor (by omega : 0 < N) hs hs1 hz
  change c * B ^ (2 * s.re - 1) - 16 / (N:ℝ) ≤ interior N at hfloor
  change B ^ a < interior N
  linarith only [hbig,hone,hf,hfloor]

theorem interior_atTop_of_right_zero {s : ℂ} (hs : (1/2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) : Tendsto interior atTop atTop := by
  let a := s.re - 1/2
  have ha : 0 < a := sub_pos.mpr hs
  have hb := eventually_power_lt_interior hs hs1 hz ha.le (by dsimp [a]; linarith)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(scalePower_atTop ha).eventually (eventually_ge_atTop b),hb]
    with N hn h using hn.trans h.le

theorem separatedSum_atTop_of_right_zero {s : ℂ} (hs : (1/2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    Tendsto (fun N => separatedSum N (bandWidth N)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hi := (interior_atTop_of_right_zero hs hs1 hz).eventually (eventually_ge_atTop (b+1))
  have he := interior_sub_separated_tendsto_zero.eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hi,he] with N hn hh
  change b+1 ≤ interior N at hn
  change interior N - separatedSum N (bandWidth N) < 1 at hh
  linarith only [hn,hh]

/-- Different powers may use different cofinal cutoffs. This is a sufficient
test for RH; it does not show that the cubic residual converges under RH. -/
theorem riemannHypothesis_of_cofinal_subpower
    (h : ∀ a : ℝ, 0 < a → ∃ᶠ N : ℕ in atTop, interior N ≤ ((N : ℝ) + 1) ^ a) :
    RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mpr
  intro s hs hright hz
  have hs1 : s ≠ 1 := by intro e; norm_num [e] at hright
  let a := s.re - 1/2
  have ha : 0 < a := sub_pos.mpr hs
  obtain ⟨N,hN⟩ := ((h a ha).and_eventually
    (eventually_power_lt_interior hs hs1 hz ha.le (by dsimp [a]; linarith))).exists
  exact (not_lt_of_ge hN.1) hN.2

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.localized_mellin_floor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.localized_mellin_floor

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_atTop_of_right_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.interior_atTop_of_right_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.separatedSum_atTop_of_right_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.separatedSum_atTop_of_right_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.riemannHypothesis_of_cofinal_subpower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.riemannHypothesis_of_cofinal_subpower
