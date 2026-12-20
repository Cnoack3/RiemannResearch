import RiemannResearch.Analysis.FZTentLower
import RiemannResearch.Analysis.FZFejerSecants
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZCappedSubunit
import RiemannResearch.Analysis.FZCappedPacket
import Mathlib.Tactic

/-!
# The endpoint of the dyadic loss problem

The Landau bound is used strictly below one. A finite-height doubling
inequality controls the last secant and permits passage to one.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPrimeTrace

theorem subunit_tent_lower (hRH : RiemannHypothesis) {r y : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hy : y < r+r^3/3) :
    ∀ᶠ T : ℝ in atTop, y < tentPower T r := by
  have hcont : Continuous (fun v : ℝ => r + (r-v)^3/3 - (1+v)*y) := by fun_prop
  have hη : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < r + (r-v)^3/3 - (1+v)*y :=
    (hcont.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_const_lt (by linarith only [hy])
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, v < r :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hr
  obtain ⟨η,hη',he,hηr⟩ := (hη.and (hpos.and hsmall)).exists
  let b := r-η
  have hb : 0 < b := sub_pos.mpr hηr
  have hbr : b < r := sub_lt_self _ he
  obtain ⟨C,hC⟩ := packed_lower hRH hb hbr hr' he
  have hcost : Tendsto (fun T => tailCost C T r η) atTop (𝓝 0) := by
    have h := (landauCost_vanish C hr').const_mul (2*(1+1/η))
    rw [mul_zero] at h
    exact h
  have hlim := ((centerRadius_zero.const_sub r).mul
    (captured_center_limit.sub (centralResidual_zero.const_mul (1+1/η)))).add
    (((captured_cell_limit hr').const_mul 2).mul (coeffTotal_limit hb))
  have hlim' := hlim.sub ((centerRadius_zero.const_sub r).mul hcost)
  have hlt := hlim'.eventually_const_lt
    (show (1+η)*y < (r-0)*(1-(1+1/η)*0) + 2*1*(b^3/6) - (r-0)*0 by
      unfold b
      linarith only [hη'])
  filter_upwards [hlt,hC,eventually_gt_atTop (1:ℝ),centerRadius_zero.eventually_le_const hr]
    with T hh hp ht hc
  have hl := Real.log_pos ht
  have hc' : 0 < centerRadius T := by unfold centerRadius; positivity
  have hnn : 0 ≤ tentPower T (centerRadius T) := by
    rw [tentPower_integral T hc']
    exact intervalIntegral.integral_nonneg hc'.le fun x hx =>
      mul_nonneg (sub_nonneg.mpr hx.2) (folded_positive ht x)
  have h₁ := mul_le_mul_of_nonneg_left (central_lower ht he) (sub_nonneg.mpr hc)
  have h₂ := congrArg (fun x : ℝ => (1+η)*x) (tentPower_increment T hc' hr)
  have h₃ := mul_nonneg (show 0 ≤ 1+η by positivity) hnn
  apply (mul_lt_mul_iff_right₀ (show 0 < 1+η by positivity)).mp
  linarith only [hh,hp,h₁,h₂,h₃]

theorem subunit_tent_limit (hRH : RiemannHypothesis) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun T => tentPower T r) atTop (𝓝 (r+r^3/3)) := by
  refine tendsto_order.2 ⟨fun _ => subunit_tent_lower hRH hr hr',?_⟩
  intro y hy
  filter_upwards [subunit_tent_upper hRH hr hr' (half_pos (sub_pos.mpr hy))] with T ht
  rw [tentModel,if_pos hr'] at ht
  linarith only [ht,hy]

theorem doubling_unit {T : ℝ} (ht : 1 < T) :
    tentPower T 2 ≤ 4 * tentPower T 1 := by
  have h := dyadicLoss_nonneg ht 2
  norm_num [dyadicLoss] at h
  exact h

theorem last_secant {T t : ℝ} (ht : 1 < T) (hp : 0 < t) (hu : t ≤ 1) :
    (1-3*(1-t))*tentPower T 1 ≤ tentPower T t ∧ tentPower T t ≤ tentPower T 1 := by
  obtain ⟨ha,hb⟩ := tentPower_secants ht hp hu
  have hc := (tentPower_secants ht zero_lt_one (show (1:ℝ) ≤ 2 by norm_num)).1
  have hd := doubling_unit ht
  have hf := intervalIntegral.integral_nonneg (μ:=volume) hp.le
    (fun x _ => folded_positive ht x)
  constructor
  · have h : (∫ x in (0:ℝ)..1, foldedZeroPower T x) ≤ 3*tentPower T 1 := by
      linarith only [hc,hd]
    linarith only [hb,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
  · linarith only [ha,mul_nonneg (sub_nonneg.mpr hu) hf]

theorem unit_tent_limit (hRH : RiemannHypothesis) :
    Tendsto (fun T => tentPower T 1) atTop (𝓝 (4/3)) := by
  have hu : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  have hp : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one
  have hc : Tendsto (fun t : ℝ => t+t^3/3) (𝓝[<] 1) (𝓝 (4/3)) := by
    have h : Continuous (fun t : ℝ => t+t^3/3) := by fun_prop
    convert (h.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto using 2
    norm_num
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,ht₀,ht₁⟩ := ((hc.eventually_const_lt hy).and (hp.and hu)).exists
    filter_upwards [subunit_tent_lower hRH ht₀ ht₁ ht,eventually_gt_atTop (1:ℝ)] with T h ht'
    exact h.trans_le (last_secant ht' ht₀ ht₁.le).2
  intro y hy
  have hs : Tendsto (fun t : ℝ => 1-3*(1-t)) (𝓝[<] 1) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => 1-3*(1-t)) := by fun_prop
    simpa using (h.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto
  have he := hc.eventually_lt (hs.mul_const y) (by simpa using hy)
  obtain ⟨t,ht,ht₀,ht₁,hp'⟩ :=
    (he.and (hp.and (hu.and (hs.eventually_const_lt zero_lt_one)))).exists
  filter_upwards [(subunit_tent_limit hRH ht₀ ht₁).eventually_lt_const ht,
    eventually_gt_atTop (1:ℝ)] with T h ht'
  exact (mul_lt_mul_iff_right₀ hp').mp ((last_secant ht' ht₀ ht₁.le).1.trans_lt h)

theorem tent_limit_le_one (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    Tendsto (fun T => tentPower T r) atTop (𝓝 (r+r^3/3)) := by
  rcases hu.eq_or_lt with h|h
  · subst r
    convert unit_tent_limit hRH using 2
    norm_num
  exact subunit_tent_limit hRH hr h

theorem dyadicLoss_unit (hRH : RiemannHypothesis) :
    Tendsto (fun T => dyadicLoss T 1) atTop (𝓝 (5/6)) := by
  have h := ((subunit_tent_limit hRH (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)).const_mul 4).sub (unit_tent_limit hRH)
  norm_num at h
  exact h

theorem dyadicLossLower_iff_above_one (hRH : RiemannHypothesis) :
    DyadicLossLower ↔ ∀ r : ℝ, 1 < r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, lossModel r - ε ≤ dyadicLoss T r := by
  refine ⟨fun h r hr => h r hr.le,?_⟩
  intro h r hr ε he
  rcases hr.eq_or_lt with hr|hr
  · subst r
    exact (dyadicLoss_unit hRH).eventually_const_le (by
      norm_num [lossModel,tentModel]
      linarith)
  exact h r hr ε he

theorem chord_lower (hRH : RiemannHypothesis) {r ε : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (2-r)^2*(r+4)/6 + (r-1)*dyadicLoss T 2 - ε ≤ dyadicLoss T r := by
  have h := ((tent_limit_le_one hRH (by linarith : 0 < r/2) (by linarith)).const_mul 4).sub
    ((unit_tent_limit hRH).const_mul (3*r-2))
  have hm : (2-r)^2*(r+4)/6 - ε < 4*(r/2+(r/2)^3/3) - (3*r-2)*(4/3) := by
    linarith only [he]
  filter_upwards [h.eventually_const_le hm,eventually_gt_atTop (1:ℝ)] with T hu ht
  have ha := (tentPower_secants ht zero_lt_one hr).2
  have hb := (tentPower_secants ht (zero_lt_one.trans_le hr) hr').1
  have hl := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr')
  have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)
  simp only [dyadicLoss,show (2:ℝ)/2 = 1 by norm_num]
  linarith only [hu,hl,hh]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.subunit_tent_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subunit_tent_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadicLoss_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicLoss_unit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadicLossLower_iff_above_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicLossLower_iff_above_one

/-- info: 'RiemannResearch.Analysis.AnnularPairs.chord_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_lower

end RiemannResearch.Analysis.AnnularPairs
