import RiemannResearch.Analysis.ConreyBaluyotVariableMoment
import RiemannResearch.Analysis.ConreyBaluyotAveragedTwists
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A quantitative conditional endpoint criterion for the actual mollifier.
The raw signed moment estimate below is the arithmetic input. No power-loss
constant from a fixed-epsilon asymptotic is assumed to be uniform in epsilon. -/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Scale of the admissible logarithm of the loss. -/
def retuneScale (T : ℝ) : ℝ := Real.log T / Real.log (Real.log T)

/-- Mollifier length on the block (S,2S]. -/
def endpointLength (B S : ℝ) : ℝ :=
  Real.exp ((4/7)*Real.log S - B*retuneScale (2*S))

theorem eventually_endpointLength_bounds {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ S : ℝ in atTop, S ^ (2/7 : ℝ) ≤ endpointLength B S ∧ endpointLength B S ≤ S := by
  have hlim : Tendsto (fun S : ℝ => 2*S) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hlim).eventually
      (eventually_gt_atTop (7*B+1))] with S hS hJ
  change 7*B+1 < Real.log (Real.log (2*S)) at hJ
  have hSp : 0 < S := by linarith
  have hL := Real.log_nonneg (show 1 ≤ S by linarith)
  have hJp : 0 < Real.log (Real.log (2*S)) := by linarith
  have hL2 : Real.log (2*S) ≤ 2*Real.log S := by
    rw [Real.log_mul (by norm_num) hSp.ne']
    linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hS]
  have hU : 0 ≤ retuneScale (2*S) :=
    div_nonneg (Real.log_nonneg (by linarith)) hJp.le
  have hb : B*retuneScale (2*S) ≤ (2/7)*Real.log S := by
    unfold retuneScale
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hJp).2
    nlinarith only [mul_le_mul_of_nonneg_left hL2 hB,
      mul_nonneg hL (show 0 ≤ Real.log (Real.log (2*S))-7*B by linarith)]
  constructor
  · rw [Real.rpow_def_of_pos hSp]
    apply Real.exp_le_exp.mpr
    linarith
  · calc
      endpointLength B S ≤ Real.exp (Real.log S) := Real.exp_le_exp.mpr (by
        linarith only [hL, mul_nonneg hB hU])
      _ = S := Real.exp_log hSp

private theorem eventually_loglog_le_retuneScale {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, 13 * Real.log (Real.log T) ≤ ρ * retuneScale T := by
  have he := (isLittleO_log_rpow_rpow_atTop (s := (1:ℝ)) (2:ℝ)
    (by norm_num)).bound (show 0 < ρ / 13 by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually he,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with T hb hL
  have hJ := Real.log_pos hL
  change ‖Real.log (Real.log T) ^ (2:ℝ)‖ ≤ (ρ/13) * ‖Real.log T ^ (1:ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hJ _),
    Real.rpow_one, abs_of_pos (zero_lt_one.trans hL), Real.rpow_two] at hb
  unfold retuneScale
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hJ).2
  nlinarith only [hb]

/-- The two normalized off-diagonal powers and the relative center-padding loss.
The loss coefficient K is independent of height and displacement. -/
def retunedRawError (K D B d S : ℝ) : ℝ :=
  let U := retuneScale (2*S)
  let L := Real.log S
  let y := Real.log (endpointLength B S)
  Real.exp (-2*d*y) +
    Real.exp (-L/2 + (K+7*D/2)*U + 7*y/8) +
    Real.exp (-L + (K+7*D/2)*U + 7*y/4) + L*Real.exp (-D*U)

theorem eventually_retunedRawError_le {B K D : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hbudget : K + 7*D/2 < 7*B/8) :
    ∀ᶠ S : ℝ in atTop, ∀ d : ℝ, 0 ≤ d →
      d*Real.log (2*S) ≤ (21/2)*Real.log (Real.log (2*S)) →
      retunedRawError K D B d S ≤ (Real.exp (21*B)+3)*S^(-(8/7)*d) := by
  have hlim : Tendsto (fun S : ℝ => 2*S) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    hlim.eventually (eventually_loglog_le_retuneScale (ρ := 7*B/8-(K+7*D/2)) (by linarith)),
    hlim.eventually (eventually_loglog_le_retuneScale hD),
    (Real.tendsto_log_atTop.comp hlim).eventually (eventually_gt_atTop (1:ℝ))]
      with S hS hb hpad hL
  intro d hd hw
  let U := retuneScale (2*S)
  let J := Real.log (Real.log (2*S))
  let L := Real.log S
  change 1 < Real.log (2*S) at hL
  change 13*J ≤ (7*B/8-(K+7*D/2))*U at hb
  change 13*J ≤ D*U at hpad
  have hJ : 0 < J := Real.log_pos hL
  have hU : 0 ≤ U := div_nonneg (by linarith : 0 ≤ Real.log (2*S)) hJ.le
  have hSp : 0 < S := by linarith
  have hLs : L ≤ Real.log (2*S) := Real.log_le_log hSp (by linarith)
  have hdU : d*U ≤ 21/2 := by
    change d*(Real.log (2*S)/J) ≤ 21/2
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hJ).2 hw
  have hdL : (8/7)*d*L ≤ 12*J := by
    linarith only [hw, mul_le_mul_of_nonneg_left hLs hd]
  let Z := Real.exp (-(8/7)*d*L)
  have hdiag : Real.exp (-2*d*((4/7)*L-B*U)) ≤ Real.exp (21*B)*Z := by
    unfold Z
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hdU hB]
  have he₁ : Real.exp (-L/2 + (K+7*D/2)*U+7*((4/7)*L-B*U)/8) ≤ Z := by
    apply Real.exp_le_exp.mpr
    linarith only [hb, hdL, hJ]
  have he₂ : Real.exp (-L + (K+7*D/2)*U+7*((4/7)*L-B*U)/4) ≤ Z := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hb, hdL, hJ, mul_nonneg hB hU]
  have hp : L*Real.exp (-D*U) ≤ Z := calc
    L*Real.exp (-D*U) ≤ Real.exp J*Real.exp (-D*U) :=
      mul_le_mul_of_nonneg_right (by simpa only [J, Real.exp_log (zero_lt_one.trans hL)] using hLs)
        (Real.exp_nonneg _)
    _ = Real.exp (J-D*U) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Z := Real.exp_le_exp.mpr (by linarith only [hpad,hdL])
  unfold retunedRawError
  simp only [endpointLength, Real.log_exp, Real.rpow_def_of_pos hSp]
  change _ ≤ (Real.exp (21*B)+3)*Real.exp (L*(-(8/7)*d))
  rw [show L*(-(8/7)*d) = -(8/7)*d*L by ring]
  change _ ≤ (Real.exp (21*B)+3)*Z
  linarith only [hdiag, he₁, he₂, hp]

/-- A signed averaged error with a loss exp(K log T / log log T) suffices
when measured at this retuned length and width, throughout the endpoint transition. -/
theorem uniformSelbergDensity_eightSevenths_of_retunedGaussian
    {ε A B K D C : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hD : 0 < D) (hC : 0 ≤ C)
    (hbudget : K + 7*D/2 < 7*B/8)
    (hm : ∀ᶠ S : ℝ in atTop, ∀ σ ∈ Icc (1/2 : ℝ) 1,
      A < (σ-1/2)*Real.log (2*S) →
      (σ-1/2)*Real.log (2*S) < (21/2)*Real.log (Real.log (2*S)) →
      averagedDyadicGaussianCore σ (endpointLength B S) ε σ
        (S*Real.exp (-D*retuneScale (2*S))) S ≤ S + C*S*retunedRawError K D B (σ-1/2) S) :
    UniformSelbergDensity (8/7) := by
  apply uniformSelbergDensity_of_variableTransitionMollifiedMoment (A := A) (ε := ε)
    (by norm_num) (by norm_num) hε (by norm_num : (0:ℝ) < 2/7) (eventually_endpointLength_bounds hB)
  let M := C*(Real.exp (21*B)+3)
  have hM : 0 ≤ M := mul_nonneg hC (by positivity)
  obtain ⟨H,htail⟩ := eventually_atTop.1 (hm.and ((eventually_retunedRawError_le hB hD hbudget).and
    ((eventually_ge_atTop (2:ℝ)).and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))))))
  refine ⟨2*(M+2),max 2 H,by positivity,by linarith [le_max_left (2:ℝ) H],?_⟩
  intro T hT σ hσ hl hu
  let S := T/2
  have he : 2*S = T := by dsimp [S]; ring
  obtain ⟨hx,hy,hS,hlog⟩ := htail S (by dsimp [S]; linarith [le_max_right (2:ℝ) H])
  have hSp : 0 < S := by linarith
  have hhigh : (σ-1/2)*Real.log (2*S) < (21/2)*Real.log (Real.log (2*S)) := by
    rw [he]; linarith only [hu]
  have hh := hx σ hσ (by simpa only [he] using hl) hhigh
  have hb := hy (σ-1/2) (sub_nonneg.mpr hσ.1) hhigh.le
  have hr : S* S^(-(8/7)*(σ-1/2)) = S^(1-(8/7)*(σ-1/2)) := by
    rw [show 1-(8/7)*(σ-1/2) = 1+(-(8/7)*(σ-1/2)) by ring, Real.rpow_add hSp, Real.rpow_one]
  have hcore : averagedDyadicGaussianCore σ (endpointLength B S) ε σ
      (S*Real.exp (-D*retuneScale (2*S))) S ≤ S + M*S^(1-(8/7)*(σ-1/2)) := calc
    _ ≤ _ := hh
    _ ≤ S + (C*S)*((Real.exp (21*B)+3)*S^(-(8/7)*(σ-1/2))) := by
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hC hSp.le)]
    _ = _ := by rw [← hr]; dsimp [M]; ring
  have hv := mollifiedSecondMoment_le_of_averagedDyadicGaussianCore σ (endpointLength B S) ε σ
    (by linarith : 1 < S) (mul_pos hSp (Real.exp_pos _)) hM (le_refl (2:ℝ))
    (by linarith only [hσ.2] : (8/7)*(σ-1/2) ≤ 2) (by linarith) hcore
  simpa only [he] using hv

#print axioms eventually_retunedRawError_le
/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_eightSevenths_of_retunedGaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_eightSevenths_of_retunedGaussian

end RiemannResearch.Analysis.ConreyBaluyot
