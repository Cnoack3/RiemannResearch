import RiemannResearch.Analysis.ConreyBaluyotTransitionTwists

/-!
# Short Gaussian padding for the mollified density transition

Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), §3.3,
uses a Gaussian padding proportional to its width times the logarithm
of the dyadic height. On the transition strip the required power
depends on the abscissa. Two translated Gaussians bound the omitted
mass and give a shorter padding tailored to the displacement.
https://hdl.handle.net/1802/32855
-/

noncomputable section
open Complex Set MeasureTheory
open scoped BigOperators

namespace Real

/-- Bound the two tails by translating their normalized densities towards
the two endpoints. The exponential has the full Gaussian precision. -/
theorem one_sub_gaussianWindow_le_shifted {a A B H t : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hAt : A + H ≤ t) (htB : t ≤ B - H) :
    1 - gaussianWindow a A B t ≤ 2 * Real.exp (-a * H ^ 2) := by
  let c := Real.exp (-a * H ^ 2)
  let G := fun u : ℝ => c * (gaussianDensity a ((t - H) - u) +
                              gaussianDensity a ((t + H) - u))
  have hgi (x : ℝ) : Integrable (fun u : ℝ => gaussianDensity a (x - u)) :=
    (integrable_gaussianDensity ha).comp_sub_left x
  have hG : Integrable G := ((hgi (t-H)).add (hgi (t+H))).const_mul _
  have hp : ∀ u ∈ (Ioc A B)ᶜ, gaussianDensity a (t-u) ≤ G u := by
    intro u hu
    have h : u ≤ A ∨ B < u := by
      simpa only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] using hu
    have shift (x : ℝ) (hx : H^2 + x^2 ≤ (t-u)^2) :
        gaussianDensity a (t-u) ≤ c * gaussianDensity a x := by
      dsimp [gaussianDensity,c]
      rw [← mul_div_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hx ha.le]
    dsimp only [G]
    rw [mul_add]
    have hc : 0 ≤ c := Real.exp_nonneg _
    rcases h with hl | hr
    · have hu : 0 ≤ t-H-u := by linarith only [hl,hAt]
      have hx := shift ((t-H)-u) (by nlinarith only [mul_nonneg hH hu])
      linarith only [hx, mul_nonneg hc (gaussianDensity_nonneg a ((t+H)-u))]
    · have hu : 0 ≤ u-t-H := by linarith only [hr,htB]
      have hx := shift ((t+H)-u) (by nlinarith only [mul_nonneg hH hu])
      linarith only [hx, mul_nonneg hc (gaussianDensity_nonneg a ((t-H)-u))]
  have hb := integral_mono_ae (μ := volume.restrict (Ioc A B)ᶜ)
    (hgi t).integrableOn hG.integrableOn
    ((ae_restrict_iff' measurableSet_Ioc.compl).mpr (Filter.Eventually.of_forall hp))
  have hcomp := integral_add_compl (s := Ioc A B) measurableSet_Ioc hG
  have hpos : 0 ≤ ∫ u in Ioc A B, G u := integral_nonneg (fun u =>
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (gaussianDensity_nonneg _ _)
                                               (gaussianDensity_nonneg _ _)))
  have hnorm (x : ℝ) : (∫ u : ℝ, gaussianDensity a (x-u)) = 1 := by
    rw [integral_sub_left_eq_self, integral_gaussianDensity ha]
  have hfull : (∫ u : ℝ, G u) = 2 * c := by
    simp only [G,integral_const_mul,integral_add (hgi (t-H)) (hgi (t+H)),hnorm]
    ring
  have he := gaussianWindow_add_complement ha (show A ≤ B by linarith) t
  rw [hfull] at hcomp
  change 1 - gaussianWindow a A B t ≤ 2 * c
  linarith only [he,hb,hcomp,hpos]

end Real

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- Corrected center average with r Gaussian widths of padding on each side. -/
def shortPaddedGaussianCore (σ y ε l Δ S r : ℝ) : ℝ :=
  ∫ x in (S-Δ*r)..(2*S+Δ*r), Real.truncatedGaussianMoment (1/Δ^2)
    (fun t => ‖mollifiedZeta σ y ε ((l:ℂ) + (t:ℂ)*I)‖^2) S (2*S) x

/-- The primitive fraction expansion, signed pole and exterior-source correction
with variable padding. The Gaussian width and padding ratio are independent. -/
theorem shortPaddedGaussianCore_eq_primitiveTwists (σ ε r : ℝ) {y l Δ S : ℝ}
    (hy : 0 < y) (hl : 1 / 4 ≤ l) (hl1 : l < 1) (hΔ : 0 < Δ) (hS : 0 ≤ S)
    (angle : ℝ → ℕ × ℕ → ℝ)
    (ha : ∀ u, ∀ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
      angle u q ∈ Ioo 0 Real.pi) :
    shortPaddedGaussianCore σ y ε l Δ S r =
      ∫ u in (S-Δ*r)..(2*S+Δ*r),
        ((∑ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
          primitiveTwistWeight (gaussianMollifierIndexPairs y ε)
            (gaussianMollifierTwistWeight σ y l) q *
            primitiveGaussianRayPair l Δ u (angle u q) q) -
          ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) * mollifiedGaussianPoleCoeff σ y ε l Δ u).re -
        ∫ t in (Ioc S (2*S))ᶜ, Real.gaussianDensity (1/Δ^2) (t-u) *
          ‖mollifiedZeta σ y ε ((l:ℂ) + (t:ℂ)*I)‖^2 := by
  unfold shortPaddedGaussianCore
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← mollifiedGaussianMoment_eq_primitiveTwists σ ε u hy (by linarith only [hl]) hl1
    hΔ (angle u) (ha u), Complex.ofReal_re,
    mollifiedGaussianMoment_source_tail_identity σ y ε hl hl1.ne hΔ hS]
  ring

/-- Quantitative two-sided comparison for every padding ratio and physical width. -/
theorem shortPaddedGaussianCore_bounds (σ y ε l : ℝ) {Δ S r : ℝ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) :
    (1 - 2 * Real.exp (-r^2)) * mollifiedSecondMoment σ y ε l S (2*S) ≤
      shortPaddedGaussianCore σ y ε l Δ S r ∧
    shortPaddedGaussianCore σ y ε l Δ S r ≤ mollifiedSecondMoment σ y ε l S (2*S) := by
  let f := fun t : ℝ => ‖mollifiedZeta σ y ε ((l:ℂ) + (t:ℂ)*I)‖^2
  have hf : ContinuousOn f (uIcc S (2*S)) :=
    (continuousOn_mollifiedZeta_vertical σ y ε l hS (by linarith)).norm.pow 2
  have hpad := mul_nonneg hΔ.le hr
  have hAB : S-Δ*r ≤ 2*S+Δ*r := by linarith
  have hs : S ≤ 2*S := by linarith
  have hprec : 0 < 1/Δ^2 := by positivity
  let win := Real.gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r)
  have hfub := Real.integral_mul_gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r) S (2*S) f hf
  change (∫ t in S..2*S, f t * win t) = shortPaddedGaussianCore σ y ε l Δ S r at hfub
  have hw : Continuous win := Real.continuous_gaussianWindow _ _ _
  change (1 - 2 * Real.exp (-r^2)) * (∫ t in S..2*S, f t) ≤ _ ∧
    _ ≤ ∫ t in S..2*S, f t
  rw [← hfub, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hs (continuousOn_const.mul hf).intervalIntegrable
      (hf.mul hw.continuousOn).intervalIntegrable
    intro t ht
    have ht' := Real.one_sub_gaussianWindow_le_shifted hprec hpad
      (show S-Δ*r+Δ*r ≤ t by linarith only [ht.1])
      (show t ≤ 2*S+Δ*r-Δ*r by linarith only [ht.2])
    rw [show -(1/Δ^2)*(Δ*r)^2 = -r^2 by field_simp] at ht'
    change (1 - 2 * Real.exp (-r^2))*f t ≤ f t*win t
    rw [mul_comm (f t)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [win]
    linarith only [ht']
  · apply intervalIntegral.integral_mono_on hs (hf.mul hw.continuousOn).intervalIntegrable
      hf.intervalIntegrable
    intro t _
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.gaussianWindow_mem_Icc hprec hAB t).2

/-- At loss exponent w the padding cost is only sqrt(log 4 + w log S) widths.
The price in the dyadic upper constant is 2C+1, independently of S and w. -/
theorem mollifiedSecondMoment_le_of_shortPaddedGaussianCore (σ y ε l : ℝ)
    {Δ S r w C : ℝ} (hΔ : 0 < Δ) (hS : 1 ≤ S) (hr : 0 ≤ r) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hbudget : Real.log 4 + w * Real.log S ≤ r ^ 2)
    (hm : shortPaddedGaussianCore σ y ε l Δ S r ≤ S + C * S ^ (1 - w)) :
    mollifiedSecondMoment σ y ε l S (2*S) ≤ S+(2*C+1)*S^(1-w) := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hb := (shortPaddedGaussianCore_bounds σ y ε l hΔ hSpos hr).1.trans hm
  let L := 2 * Real.exp (-r^2)
  have hL : L ≤ (1/2)*S^(-w) := calc
    _ ≤ 2 * Real.exp (-(Real.log 4 + w*Real.log S)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbudget)) (by norm_num)
    _ = (1/2)*S^(-w) := by
      rw [show -(Real.log 4 + w*Real.log S) = -(w*Real.log S) + -(Real.log 4) by ring,
        Real.exp_add,Real.exp_neg (Real.log 4),Real.exp_log (by norm_num : (0:ℝ)<4),
        Real.rpow_def_of_pos hSpos]
      rw [show -(w*Real.log S) = Real.log S * (-w) by ring]
      ring
  have hLhalf : L ≤ 1/2 := hL.trans (by
    have hpow := Real.rpow_le_rpow_of_exponent_le hS (show -w ≤ 0 by linarith)
    rw [Real.rpow_zero] at hpow
    linarith only [hpow])
  have hLS : L*S ≤ (1/2)*S^(1-w) := calc
    _ ≤ ((1/2)*S^(-w))*S := mul_le_mul_of_nonneg_right hL hSpos.le
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add hSpos,Real.rpow_one]; ring
  have hprod := mul_le_mul_of_nonneg_right hLhalf
    (mul_nonneg (by linarith only [hC] : 0 ≤ 2*C+1) (Real.rpow_nonneg hSpos.le (1-w)))
  apply le_of_mul_le_mul_left (a := 1-L) _ (by linarith only [hLhalf])
  change (1-L)*mollifiedSecondMoment σ y ε l S (2*S) ≤ S+C*S^(1-w) at hb
  nlinarith only [hb,hLS,hprod]

/-- Positive, displacement-adapted padding, in units of the Gaussian width. -/
def strikePadding (θ σ S : ℝ) : ℝ :=
  Real.sqrt (Real.log 4 + 2*θ*(σ-1/2)*Real.log S)

/-- One center average on the short padded window suffices at each retained strike. -/
def TransitionShortPaddedCore (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, 2*H ≤ T → ∀ σ ∈ Icc (1/2 : ℝ) 1,
    A < (σ-1/2)*Real.log T →
    (4/3-2*θ)*((σ-1/2)*Real.log T) < 2*Real.log (Real.log T) →
    ∃ Δ : ℝ, 0 < Δ ∧
      shortPaddedGaussianCore σ ((T/2)^θ) ε σ Δ (T/2) (strikePadding θ σ (T/2)) ≤
        T/2 + C*(T/2)^(1-2*θ*(σ-1/2))

theorem transitionDyadicMollifiedMoment_iff_shortPadded {θ ε A : ℝ} (hθ : 0 ≤ θ) :
    TransitionDyadicMollifiedMoment θ ε A ↔ TransitionShortPaddedCore θ ε A := by
  constructor
  · rintro ⟨C,H,hC,hH,hm⟩
    refine ⟨C,H,hC,hH,?_⟩
    intro T hT σ hσ hlow hhigh
    have hS : 1 ≤ T/2 := by linarith only [hH,hT]
    have hb := (shortPaddedGaussianCore_bounds σ ((T/2)^θ) ε σ
      (show (0:ℝ)<1 by norm_num) (zero_lt_one.trans_le hS)
      (Real.sqrt_nonneg (Real.log 4 + 2*θ*(σ-1/2)*Real.log (T/2)))).2
    rw [show 2*(T/2)=T by ring] at hb
    exact ⟨1,zero_lt_one,hb.trans (hm T hT σ hσ hlow hhigh)⟩
  · rintro ⟨C,H,hC,hH,hm⟩
    refine ⟨2*C+1,H,by positivity,hH,?_⟩
    intro T hT σ hσ hlow hhigh
    have hS : 1 ≤ T/2 := by linarith only [hT,hH]
    have hw : 0 ≤ 2*θ*(σ-1/2) := mul_nonneg (by positivity) (sub_nonneg.mpr hσ.1)
    obtain ⟨Δ,hΔ,hg⟩ := hm T hT σ hσ hlow hhigh
    have hp : 0 ≤ Real.log 4 + 2*θ*(σ-1/2)*Real.log (T/2) :=
      add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hw (Real.log_nonneg hS))
    have hsharp := mollifiedSecondMoment_le_of_shortPaddedGaussianCore σ ((T/2)^θ) ε σ
      hΔ hS (Real.sqrt_nonneg _) hw hC (Real.sq_sqrt hp).ge hg
    simpa only [show 2*(T/2)=T by ring] using hsharp

/-- Throughout the transition strip, the maximal padding grows only like
the square root of the iterated logarithm. At θ=4/7 its coefficient is 12. -/
theorem strikePadding_le_transition_scale {θ σ S T : ℝ}
    (hθ : 0 ≤ θ) (hθhi : θ < 2 / 3) (hσ : 1/2 ≤ σ) (hS : 0 < S) (hST : S ≤ T)
    (hstrip : (4/3-2*θ)*((σ-1/2)*Real.log T) ≤ 2*Real.log (Real.log T)) :
    strikePadding θ σ S ≤ Real.sqrt (Real.log 4 + (4*θ/(4/3-2*θ))*Real.log (Real.log T)) := by
  have hgap : 0 < 4/3-2*θ := by linarith only [hθhi]
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hS hST)
    (mul_nonneg (by positivity : 0 ≤ 2*θ) (sub_nonneg.mpr hσ))
  have hv := mul_le_mul_of_nonneg_left hstrip (by positivity : 0 ≤ 2*θ)
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply hu.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hgap).2
  linarith only [hv]

/-- Actual full-strip density from the shorter center average. -/
theorem uniformSelbergDensity_of_shortPaddedCore {θ ε A : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2 / 3) (hε : 0 ≤ ε) (hc : TransitionShortPaddedCore θ ε A) :
    UniformSelbergDensity (2*θ) :=
  uniformSelbergDensity_of_transitionDyadicMollifiedMoment hθ hθhi hε
    ((transitionDyadicMollifiedMoment_iff_shortPadded hθ.le).2 hc)

#print axioms Real.one_sub_gaussianWindow_le_shifted
#print axioms shortPaddedGaussianCore_bounds
#print axioms shortPaddedGaussianCore_eq_primitiveTwists
#print axioms strikePadding_le_transition_scale

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_shortPaddedCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_shortPaddedCore

end RiemannResearch.Analysis.ConreyBaluyot
