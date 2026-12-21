import RiemannResearch.Analysis.FZDyadicEndpoint
import RiemannResearch.Analysis.FZFejerSecants
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZEdgeSharp
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# The precise spectral obligation at radius two

The sharp edge bound gives the upper half of the unweighted mass limit.
Secants from below give the other half. After subtraction, only the
triangle on [1,2] remains.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPrimeTrace

theorem folded_unit_mass (hRH : RiemannHypothesis) :
    Tendsto (fun T => ∫ x in (0:ℝ)..1, foldedZeroPower T x) atTop (𝓝 2) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    have hu : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
    have hp : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one
    have hc : Continuous (fun t : ℝ => 1 + (1+t+t^2)/3) := by fun_prop
    have h := (hc.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto.eventually_const_lt
      (show y < 1 + (1+(1:ℝ)+1^2)/3 by linarith)
    obtain ⟨t,ht,ht₀,ht₁⟩ := (h.and (hp.and hu)).exists
    have hs : (1-t)*y < 4/3 - (t+t^3/3) := by
      linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr ht₁)]
    have hm := (unit_tent_limit hRH).sub (subunit_tent_limit hRH ht₀ ht₁)
    filter_upwards [hm.eventually_const_lt hs,eventually_gt_atTop (1:ℝ)] with T hw ht'
    exact (mul_lt_mul_iff_right₀ (sub_pos.mpr ht₁)).mp
      (hw.trans_le (tentPower_secants ht' ht₀ ht₁.le).2)
  intro y hy
  have h := lowZeroPowerUpper_of_RH hRH 0 1 le_rfl zero_lt_one le_rfl _
    (half_pos (sub_pos.mpr hy))
  have hi : (∫ x in (0:ℝ)..1, 2*x) = 1 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    norm_num
  rw [initialSpectralAtom,if_pos rfl,hi] at h
  filter_upwards [h] with T ht
  linarith only [ht,hy]

def secondTriangle (T : ℝ) := ∫ x in (1:ℝ)..2, (2-x) * foldedZeroPower T x

theorem dyadic_two_split (T : ℝ) :
    dyadicLoss T 2 + secondTriangle T =
    3*tentPower T 1 - (∫ x in (0:ℝ)..1, foldedZeroPower T x) := by
  have h := tentPower_increment T zero_lt_one (by norm_num : (0:ℝ) < 2)
  rw [dyadicLoss,show (2:ℝ)/2 = 1 by norm_num,secondTriangle]
  linarith only [h]

theorem dyadic_two_balance (hRH : RiemannHypothesis) :
    Tendsto (fun T => dyadicLoss T 2 + secondTriangle T) atTop (𝓝 2) := by
  simp_rw [dyadic_two_split]
  have h := ((unit_tent_limit hRH).const_mul 3).sub (folded_unit_mass hRH)
  norm_num at h
  exact h

theorem dyadic_two_iff (hRH : RiemannHypothesis) (a : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, a - ε ≤ dyadicLoss T 2) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, secondTriangle T ≤ 2 - a + ε := by
  constructor
  · intro h ε he
    filter_upwards [h _ (half_pos he),(dyadic_two_balance hRH).eventually_le_const
      (show (2:ℝ) < 2+ε/2 by linarith)] with T hl hu
    linarith only [hl,hu]
  · intro h ε he
    filter_upwards [h _ (half_pos he),(dyadic_two_balance hRH).eventually_const_le
      (show (2:ℝ)-ε/2 < 2 by linarith)] with T hu hl
    linarith only [hl,hu]

theorem dyadicLossLower_two_iff (hRH : RiemannHypothesis) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, lossModel 2 - ε ≤ dyadicLoss T 2) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, secondTriangle T ≤ 1 + ε := by
  rw [show lossModel 2 = 1 by norm_num [lossModel,tentModel],dyadic_two_iff hRH]
  norm_num

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadicLossLower_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicLossLower_two_iff

end RiemannResearch.Analysis.AnnularPairs
