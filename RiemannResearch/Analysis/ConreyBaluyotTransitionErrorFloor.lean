import RiemannResearch.Analysis.ConreyBaluyotTransitionTwists
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Additive error floors in the Z1 transition-window criterion

Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), §3.6, (3.6.2),
separates a diagonal scale from two normalized off-diagonal errors.
https://hdl.handle.net/1802/32855

The statements below are transfers, not an evaluation of the off-diagonal
sum. On the shrinking Ingham window the diagonal scale has a logarithmic
floor, so an additive error can be compared with that floor. Its exponent
is sharp for comparing the two numerical scales uniformly on this window.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- The exponent of the logarithmic floor at the top of the Ingham
transition window for density slope `a`. -/
def transitionLogExponent (a : ℝ) : ℝ := 2 * a / (4 / 3 - a)

/-- Exact absorption threshold, even with an arbitrary fixed multiplicative
constant, arbitrarily large initial cutoff, and strict window boundaries.
Here `v = log log T` and `u = (σ-1/2) log T`. -/
theorem transitionLogExponent_iff_open_window {a p A : ℝ}
    (ha : 0 < a) (ha' : a < 4 / 3) :
    transitionLogExponent a ≤ p ↔
      ∃ C V : ℝ, 0 < C ∧ ∀ v : ℝ, V ≤ v → ∀ u : ℝ,
        A < u → (4 / 3 - a) * u < 2 * v →
          Real.exp (-p * v) ≤ C * Real.exp (-a * u) := by
  let g : ℝ := 4 / 3 - a
  have hg : 0 < g := sub_pos.mpr ha'
  constructor
  · intro hp
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro v hv u _ hu
    rw [one_mul, Real.exp_le_exp]
    have hwindow : g * u ≤ 2 * v := hu.le
    have hu' : u ≤ 2 * v / g := (le_div_iff₀ hg).2 (by simpa [mul_comm] using hwindow)
    have hex : a * (2 * v / g) = transitionLogExponent a * v := by
      dsimp [transitionLogExponent, g]; ring
    linarith only [mul_le_mul_of_nonneg_left hu' ha.le, hex, mul_le_mul_of_nonneg_right hp hv]
  · rintro ⟨C, V, hC, h⟩
    by_contra! hp
    let e := transitionLogExponent a - p
    have he : 0 < e := sub_pos.mpr hp
    let v := max V (max ((A + 1) * g) ((Real.log C + a) / e)) + 1
    have hV : V ≤ v := by dsimp [v]; linarith only [le_max_left V (max ((A + 1)*g) ((Real.log C + a)/e))]
    have hleft : (A + 1) * g < v := by
      have hx := (le_max_left ((A+1)*g) ((Real.log C+a)/e)).trans
        (le_max_right V (max ((A+1)*g) ((Real.log C+a)/e)))
      dsimp only [v]; linarith only [hx]
    have hlarge : (Real.log C + a) / e < v := by
      have hx := (le_max_right ((A+1)*g) ((Real.log C+a)/e)).trans
        (le_max_right V (max ((A+1)*g) ((Real.log C+a)/e)))
      dsimp only [v]; linarith only [hx]
    -- A positive v also guarantees that the upper edge lies beyond A.
    let w := max v 1
    have hvw : v ≤ w := le_max_left _ _
    have hwpos : 0 < w := zero_lt_one.trans_le (le_max_right _ _)
    let u := 2 * w / g - 1
    have hAu : A < u := by
      have h := (lt_div_iff₀ hg).2 (show (A+1)*g < 2*w by linarith only [hleft,hvw,hwpos])
      dsimp only [u]; linarith only [h]
    have hu : g * u = 2*w-g := by dsimp only [u]; field_simp [hg.ne'] <;> ring
    have hex := h w (hV.trans hvw) u hAu (by change g*u < 2*w; linarith only [hu,hg])
    rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp] at hex
    have happ : a * u = transitionLogExponent a * w - a := by
      dsimp [u,transitionLogExponent,g]; ring
    have hboom := (div_lt_iff₀ he).1 (hlarge.trans_le hvw)
    dsimp only [e] at hboom
    linarith only [hex, happ, hboom]

/-- At actual finite height, a negative power of log T is dominated by the
block-height diagonal, including equality in the exponent condition. -/
theorem logFloor_le_transition_diagonal {a p T d : ℝ}
    (ha : 0 < a) (ha' : a < 4 / 3) (hT : 1 ≤ Real.log T)
    (hTpos : 0 < T) (hd : 0 ≤ d)
    (hu : (4 / 3 - a) * (d * Real.log T) ≤ 2 * Real.log (Real.log T))
    (hp : transitionLogExponent a ≤ p) :
    (Real.log T) ^ (-p) ≤ (T/2) ^ (-(a*d)) := by
  have hg := sub_pos.mpr ha'
  have hLpos := zero_lt_one.trans_le hT
  have hLL := Real.log_nonneg hT
  have hS : 0 < T / 2 := by positivity
  have hST := Real.log_le_log hS (show T/2 ≤ T by linarith only [hTpos])
  have hu' : d * Real.log T ≤ 2 * Real.log (Real.log T) / (4 / 3 - a) :=
    (le_div_iff₀ hg).2 (by simpa only [mul_comm (4 / 3 - a)] using hu)
  have hid : a * (2 * Real.log (Real.log T) / (4 / 3 - a)) =
      transitionLogExponent a * Real.log (Real.log T) := by unfold transitionLogExponent; ring
  rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hS, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu' ha.le,
    mul_le_mul_of_nonneg_right hp hLL, hid,
    mul_le_mul_of_nonneg_right hST (mul_nonneg ha.le hd)]

/-- Work only in the open transition strip and allow an arbitrary normalized
error function beside the usual diagonal term. The width is chosen after the
height and abscissa, and the bound is one-sided. -/
def TransitionCoreRemainder (θ ε A : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ B C H : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T →
    ∀ σ ∈ Icc (1 / 2 : ℝ) 1, A < (σ - 1 / 2) * Real.log T →
    (4 / 3 - 2 * θ) * ((σ - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) →
    ∃ Δ : ℝ, 0 < Δ ∧ averagedDyadicGaussianCore σ ((T / 2) ^ θ) ε σ Δ (T / 2) ≤
      T / 2 + B * (T / 2) ^ (1 - 2 * θ * (σ - 1 / 2)) + C * (T / 2) * E T

/-- A logarithmic additive error of the critical order suffices, with arbitrary
constant and even if the error function is signed. -/
theorem transitionAveragedGaussianCore_of_errorFloor {θ ε A p : ℝ} {E : ℝ → ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2 / 3)
    (hp : transitionLogExponent (2*θ) ≤ p)
    (hE : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, E T ≤ K * (Real.log T) ^ (-p))
    (hm : TransitionCoreRemainder θ ε A E) : TransitionAveragedGaussianCore θ ε A := by
  obtain ⟨B,C,H,hB,hC,hH,h⟩ := hm
  obtain ⟨K,hK,hE⟩ := hE
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hE.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨B + C*K, max H U, by positivity, hH.trans_le (le_max_left _ _), ?_⟩
  intro T hT σ hσ hlo hhi
  have hbase : 2*H ≤ T := by linarith only [hT,le_max_left H U]
  have hTU : U ≤ T := by linarith only [hT, le_max_left H U, le_max_right H U, hH]
  have hpos : 0 < T/2 := by linarith only [hbase,hH]
  obtain ⟨hET,hL⟩ := hU T hTU
  obtain ⟨Δ,hΔ,hc⟩ := h T hbase σ hσ hlo hhi
  refine ⟨Δ,hΔ,hc.trans ?_⟩
  let w := 2*θ*(σ-1/2)
  have hfloor : (Real.log T)^(-p) ≤ (T/2)^(-w) :=
    logFloor_le_transition_diagonal (by linarith only [hθ]) (by linarith only [hθhi]) hL
      (by linarith only [hpos]) (sub_nonneg.mpr hσ.1) hhi.le hp
  have hscale : (T/2) ^ (1-w) = (T/2) * (T/2)^(-w) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
  have hbudget := hET.trans (mul_le_mul_of_nonneg_left hfloor hK)
  have hx := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC hpos.le)
  change T/2 + B*(T/2)^(1-w) + C*(T/2)*E T ≤ T/2 + (B+C*K)*(T/2)^(1-w)
  rw [hscale]
  linarith only [hx]

/-- The additive error at or below the critical floor leaves the averaged
criterion equivalent to the original one on exactly the same window. -/
theorem transitionCoreRemainder_iff_of_errorFloor {θ ε A p : ℝ} {E : ℝ → ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hp : transitionLogExponent (2*θ) ≤ p)
    (hE : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, E T ≤ K*(Real.log T)^(-p)) :
    TransitionCoreRemainder θ ε A E ↔ TransitionAveragedGaussianCore θ ε A := by
  constructor
  · exact transitionAveragedGaussianCore_of_errorFloor hθ hθhi hp hE
  · rintro ⟨B,H,hB,hH,hm⟩
    refine ⟨B,0,H,hB,le_rfl,hH,?_⟩
    intro T hT σ hσ hlo hhi
    simpa only [zero_mul,add_zero] using hm T hT σ hσ hlo hhi

/-- Every fixed power saving on the block height is eventually below every
fixed positive logarithmic floor. The comparison has eventual constant one. -/
theorem eventually_blockPower_le_logFloor {e p : ℝ} (he : e < 0) (hp : 0 < p) :
    ∀ᶠ T : ℝ in atTop, (T/2)^e ≤ (Real.log T)^(-p) := by
  let q := -e / (2*p)
  have hq : 0 < q := div_pos (neg_pos.mpr he) (by positivity)
  have hlim : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_lt_const hq, eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hw hT hL
  have hS : 0 < T/2 := by linarith only [hT]
  have hLp : 0 < Real.log T := zero_lt_one.trans_le hL
  have hlog : Real.log T ≤ 2*Real.log (T/2) := calc
    _ = Real.log 2 + Real.log (T/2) := by
      rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hS.ne', show 2*(T/2)=T by ring]
    _ ≤ _ := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ T/2 by linarith only [hT])
      linarith only [h]
  have hratio := (div_le_iff₀ hLp).1 hw.le
  have hscale : p * (q * Real.log T) = -(e/2) * Real.log T := by
    dsimp only [q]; field_simp [hp.ne']
  rw [Real.rpow_def_of_pos hS, Real.rpow_def_of_pos hLp, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hratio hp.le,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ -(e/2) by linarith only [he]), hscale]

/-- On the shrinking transition strip the two powers in Baluyot (3.6.2)
only need to save a positive power of the block height. No additional fixed
width of abscissae or loss for a fixed upper endpoint of that width appears.
The input concerns the actual integrated, corrected Gaussian core. -/
theorem uniformSelbergDensity_of_transitionTwoPowerErrors {θ ε A δ ν : ℝ}
    (hθ : 0 < θ) (hθhi : θ ≤ 4/7) (hε : 0 ≤ ε)
    (hsave : 7*δ/2 + ν < 1/2 - 7*θ/8)
    (hm : TransitionCoreRemainder θ ε A
      (fun T => (T/2)^(-(1/2:ℝ)+7*δ/2+ν+7*θ/8) +
        (T/2)^(-(1:ℝ)+7*δ/2+ν+7*θ/4))) : UniformSelbergDensity (2*θ) := by
  let p := transitionLogExponent (2*θ)
  have hgap : 0 < 4/3 - 2*θ := by linarith only [hθhi]
  have hp : 0 < p := div_pos (by positivity) hgap
  have h1 := eventually_blockPower_le_logFloor (p := p)
    (show -(1/2:ℝ)+7*δ/2+ν+7*θ/8 < 0 by linarith only [hsave]) hp
  have h2 := eventually_blockPower_le_logFloor (p := p)
    (show -(1:ℝ)+7*δ/2+ν+7*θ/4 < 0 by linarith only [hθhi,hsave]) hp
  apply uniformSelbergDensity_of_transitionAveragedTwists hθ (by linarith only [hθhi]) hε
  apply transitionAveragedGaussianCore_of_errorFloor hθ (by linarith only [hθhi]) (le_rfl : p ≤ p) _ hm
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [h1,h2] with T hT₁ hT₂
  linarith only [hT₁,hT₂]

/-- At the clean slope 8/7 endpoint an integrated off-diagonal error
of order S/(log T)^12 on the transition window suffices. No density
estimate at the endpoint is presumed. -/
theorem uniformSelbergDensity_eightSevenths_of_logTwelve {ε A : ℝ}
    (hε : 0 ≤ ε)
    (hm : TransitionCoreRemainder (4/7) ε A (fun T => (Real.log T)^(-12 : ℝ))) :
    UniformSelbergDensity (8/7) := by
  have h := transitionAveragedGaussianCore_of_errorFloor
    (θ := (4/7 : ℝ)) (p := (12 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num [transitionLogExponent]) (E := fun T => (Real.log T)^(-12 : ℝ))
    ⟨1, zero_le_one, Filter.Eventually.of_forall (fun T => by simp)⟩ hm
  convert uniformSelbergDensity_of_transitionAveragedTwists (by norm_num : (0:ℝ)<4/7)
    (by norm_num) hε h using 1 <;> norm_num

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_eightSevenths_of_logTwelve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_eightSevenths_of_logTwelve

end RiemannResearch.Analysis.ConreyBaluyot
