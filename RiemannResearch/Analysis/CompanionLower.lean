import RiemannResearch.Analysis.CompanionEndpoint
import RiemannResearch.Analysis.VerticalWindowCounts
import RiemannResearch.Analysis.SquarefreeXiCompanion
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer

/-!
# Lower estimates at the endpoint of the squarefree companion

The deficit is a sum over positive ordinates only after dividing by two.
The first lower estimate uses the repository's two disjoint certificates,
without importing tables of zero heights.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.CompanionEndpoint
open SquarefreeXiCompanion ActualZeroReciprocalConstant ActualZeroOrdinate
open XiFirstOrdinateCertificate XiEvenGridZeroWindow VerticalWindows
open MontgomeryFixedAnchorFejer

def target : ℝ :=
  Real.exp (1 + Real.eulerMascheroniConstant / 2) / (2 * Real.sqrt Real.pi)

theorem target_eq : target = Real.exp (reciprocalConstant / 2) := by
  have he : Real.exp (Real.log (4 * Real.pi) / 2) = 2 * Real.sqrt Real.pi := by
    rw [← Real.log_sqrt (by positivity),Real.exp_log (by positivity),
      Real.sqrt_mul (by norm_num)]
    norm_num
  rw [target,reciprocalConstant,
    show (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 by ring,
    Real.exp_sub,he]

theorem log_identity :
    Real.log ‖companion 1‖ = reciprocalConstant / 2 - deficit / 2 := by
  unfold deficit
  ring

theorem norm_identity :
    ‖companion 1‖ = target * Real.exp (-(deficit / 2)) := by
  have hn : 0 < ‖companion 1‖ := norm_pos_iff.mpr (by
    intro h
    have he := ((companion_zero_iff_zeta _).mp h).2.2
    simp at he)
  rw [target_eq, ← Real.exp_add, ← sub_eq_add_neg, ← log_identity, Real.exp_log hn]

theorem lower_iff_simple :
    target ≤ ‖companion 1‖ ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [simple_iff_norm,← target_eq]
  have hu : ‖companion 1‖ ≤ target := by
    rw [norm_identity]
    exact mul_le_of_le_one_right (by rw [target_eq]; positivity)
      (Real.exp_le_one_iff.mpr (by linarith [deficit_nonneg]))
  exact ⟨fun h => le_antisymm hu h,fun h => h.ge⟩

private theorem bar_mem (ρ : NontrivialZero) : IsNontrivialZero (conj ρ.val) := by
  have hz : IsNontrivialZero ρ.val := ρ.property
  refine ⟨?_,hz.2.1,hz.2.2⟩
  rw [Zeta23.riemannZeta_conj hz.not_trivial.2,hz.1,map_zero]

def bar : NontrivialZero ≃ NontrivialZero where
  toFun ρ := ⟨conj ρ.val,bar_mem ρ⟩
  invFun ρ := ⟨conj ρ.val,bar_mem ρ⟩
  left_inv ρ := Subtype.ext (starRingEnd_self_apply ρ.val)
  right_inv ρ := Subtype.ext (starRingEnd_self_apply ρ.val)

theorem bar_im (ρ : NontrivialZero) : (bar ρ).val.im = -ρ.val.im :=
  Complex.conj_im _

theorem bar_mult (ρ : NontrivialZero) : zeroMult (bar ρ).val = zeroMult ρ.val := by
  have hz : IsNontrivialZero ρ.val := ρ.property
  change zeroMult (conj ρ.val) = _
  simp only [zeroMult, analyticOrderAt_zeta_conj hz.not_trivial.2]

theorem im_ne (ρ : NontrivialZero) : ρ.val.im ≠ 0 := by
  intro hi
  have he : ρ.val = (ρ.val.re : ℂ) := by apply Complex.ext <;> simp [hi]
  exact RH.riemannZeta_ofReal_ne_zero ρ.val.re ρ.property.2.1 ρ.property.2.2.ne
    ((congrArg riemannZeta he).symm.trans ρ.property.1)

def posPart (f : NontrivialZero → ℝ) (ρ : NontrivialZero) : ℝ :=
  if 0 < ρ.val.im then f ρ else 0

theorem posPart_sum {f : NontrivialZero → ℝ} {a : ℝ}
    (hs : HasSum f a) (he : ∀ ρ, f (bar ρ) = f ρ) :
    HasSum (posPart f) (a / 2) := by
  have hp : Summable (posPart f) := by
    apply (hs.summable.indicator {ρ | 0 < ρ.val.im}).congr
    intro ρ
    by_cases h : 0 < ρ.val.im <;> simp [posPart,Set.indicator,h]
  have hn : HasSum (fun ρ => posPart f (bar ρ)) (∑' ρ, posPart f ρ) :=
    (bar.hasSum_iff (f := posPart f)).mpr hp.hasSum
  have hadd : HasSum f ((∑' ρ, posPart f ρ) + ∑' ρ, posPart f ρ) := by
    apply (hp.hasSum.add hn).congr_fun
    intro ρ
    rw [posPart, posPart, bar_im, he]
    rcases lt_or_gt_of_ne (im_ne ρ) with h|h
    · rw [if_neg h.not_gt,if_pos (neg_pos.mpr h),zero_add]
    · rw [if_pos h,if_neg (neg_neg_of_pos h).not_gt,add_zero]
  have h : a / 2 = ∑' ρ, posPart f ρ := by linarith [hs.unique hadd]
  rw [h]
  exact hp.hasSum

theorem bar_weight (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    weight (bar ρ) = weight ρ := by
  rw [weight_on_line rh,weight_on_line rh,bar_im,neg_sq]

theorem log_sum_positive (rh : RiemannHypothesis) :
    HasSum (posPart weight) (Real.log ‖companion 1‖) := by
  have h := posPart_sum weight_summable.hasSum (bar_weight rh)
  rwa [← log_norm_companion, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

def loss (ρ : NontrivialZero) : ℝ := ((zeroMult ρ.val : ℝ) - 1) * weight ρ

theorem loss_sum_positive (rh : RiemannHypothesis) :
    HasSum (posPart loss) (deficit / 2) := by
  apply posPart_sum (f := loss) deficit_sum
  intro ρ
  rw [loss,loss,bar_weight rh,bar_mult]

theorem log_lower (rh : RiemannHypothesis) :
    86889950 / 12611068517 < Real.log ‖companion 1‖ := by
  classical
  obtain ⟨z,hz,_⟩ := unique_first_ordinate
  have hc : z ∈ cutoff 15 := by simp [hz]
  obtain ⟨hz₀,hz₁,_⟩ := mem_cutoff.mp hc
  have hlow := first_lt_359_div_25 hc
  obtain ⟨w,hw₁,hw₂⟩ := second_ordinate rh
  let r : NontrivialZero := ⟨z,hz₀⟩
  let s : NontrivialZero := ⟨w.val,w.property⟩
  have hne : r ≠ s := by
    intro he
    have hi : z.im = w.val.im := congrArg (fun u : NontrivialZero => u.val.im) he
    linarith
  have hs := log_sum_positive rh
  have hu := hs.summable.sum_le_tsum ({r,s} : Finset NontrivialZero)
    (fun i _ => by unfold posPart; split_ifs <;> first | exact (weight_pos i).le | exact le_rfl)
  rw [hs.tsum_eq,Finset.sum_pair hne,posPart,posPart,if_pos hz₁,
    if_pos (show 0 < s.val.im by change 0 < w.val.im; linarith),
    weight_on_line rh,weight_on_line rh] at hu
  have h1 : 1 / (1 / 4 + (359 / 25 : ℝ)^2) < 1 / (1 / 4 + z.im^2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have h2 : 1 / (1 / 4 + (221 / 10 : ℝ)^2) < 1 / (1 / 4 + w.val.im^2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact lt_of_eq_of_lt (by norm_num) ((add_lt_add h1 h2).trans_le hu)

theorem norm_lower (rh : RiemannHypothesis) :
    Real.exp (86889950 / 12611068517) < ‖companion 1‖ := by
  have hn : 0 < ‖companion 1‖ := norm_pos_iff.mpr (by
    intro h
    have he := ((companion_zero_iff_zeta _).mp h).2.2
    simp at he)
  exact (Real.exp_lt_exp.mpr (log_lower rh)).trans_eq (Real.exp_log hn)

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.lower_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_iff_simple

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.log_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_lower

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.norm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_lower

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.loss_sum_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_sum_positive

end RiemannResearch.Analysis.CompanionEndpoint
