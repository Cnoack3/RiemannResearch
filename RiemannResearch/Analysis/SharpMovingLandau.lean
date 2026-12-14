import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.ActualLandauLeftLine
import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.Analysis.FMZMovingRightLine
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge
import RiemannResearch.Analysis.MidpointMellinKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-log bound for the actual signed Landau sum

We retain the finite-height top correction, both horizontal integrals,
the left side, and the whole moving right side. The short-interval input
is used exclusively in the last 2 log log T units of the band.
-/
noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ZeroOrdinate ActualZeroOrdinate

/-- For a single T and u, the arithmetic input only becomes active
when the ordinary uniform Landau error would lose a logarithm. -/
def EdgeWindowsAt (C T u : ℝ) : Prop :=
  T < Real.exp (u/2) * Real.log T → ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ,
    (∀ k ∈ s, |u - Real.log k| ≤ r) → ∑ k ∈ s, (Λ k : ℝ) / k ≤ C * r

theorem sharp_moving_right {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T u A B : ℝ, 0 < T → 1 ≤ Real.log T →
      1 ≤ u → u ≤ 2 * Real.log T → |B - A| ≤ 2 * T → EdgeWindowsAt C T u →
      ‖movingRightLine (1+1/u) A B u‖ ≤ K * T * Real.log T := by
  obtain ⟨D,hD,hd⟩ := moving_right_classical_bound
  refine ⟨max (Real.exp 1 * (24*C+20)) (9*D+10),by positivity,?_⟩
  intro T u A B hp hL hu hu' hAB hw
  have hl : 0 < Real.log T := by linarith
  by_cases hh : T < Real.exp (u/2) * Real.log T
  · exact (moving_right_of_log_windows hp hL hu hu' hAB hC (hw hh)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) hl.le)
  let Q := Real.exp (u/2)
  let q := nearestPrimePower u
  let Z := movingRightLine (1+1/u) A B u
  let L := Real.log T
  have hQ : 1 ≤ Q := Real.one_le_exp_iff.mpr (by linarith)
  have hq := nearestPrimePower_pos u
  have hlog := Real.log_le_log hq (nearestPrimePower_le (by linarith : 0 ≤ u))
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hker : ‖classicalKernel q A B u‖ ≤ 10*T*L := by
    have hcoef : (Λ q:ℝ)/(2*Real.pi) ≤ 5*L := by
      apply (div_le_self ArithmeticFunction.vonMangoldt_nonneg
        (by linarith [Real.pi_gt_three])).trans
      change Real.log (q:ℝ) ≤ _ at hlog
      dsimp only [L]
      linarith [ArithmeticFunction.vonMangoldt_le_log (n:=q),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    rw [classicalKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
    exact (mul_le_mul hcoef ((norm_finitePhaseKernel_le_abs_length _ _ _).trans hAB)
      (norm_nonneg _) (by dsimp [L]; positivity)).trans_eq (by ring)
  have hQQ : Real.exp u = Q*Q := by
    dsimp [Q]; rw [← Real.exp_add]; congr 1; ring
  have hqp : 0 < Q := by linarith
  have he : D*Real.exp u*(1+u)^2 ≤ Q*(9*D*T*L) := by
    rw [hQQ]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+u)
      (by dsimp [L]; linarith : 1+u ≤ 3*L) 2
    have ht : Q*L ≤ T := le_of_not_gt hh
    linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ D*(Q*Q)),
      mul_le_mul_of_nonneg_left ht (by dsimp [L]; positivity : 0 ≤ 9*Q*D*L)]
  have hk := hker.trans (le_mul_of_one_le_left (by dsimp [L]; positivity) hQ)
  have hz := norm_sub_le ((Q:ℂ)*Z + classicalKernel q A B u) (classicalKernel q A B u)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqp] at hz
  have hbound : ‖Z‖ ≤ (9*D+10)*T*L := by
    apply le_of_mul_le_mul_left _ hqp
    apply (hz.trans (add_le_add ((hd u A B hu).trans he) hk)).trans_eq
    ring
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le) hl.le)

private theorem exp_half_mul_log {T u : ℝ} (hp : 0 < T) (hu : 1 ≤ u)
    (hu' : u ≤ 2 * Real.log T) :
    Real.exp (u/2) * Real.log T ≤ T * u := by
  have h : Real.log T ≤ (1 + (Real.log T - u/2)) * u := by
    linarith only [hu,mul_le_mul_of_nonneg_right hu
      (by linarith : 0 ≤ Real.log T - u/2)]
  have he := h.trans (mul_le_mul_of_nonneg_right
    (show 1 + (Real.log T - u/2) ≤ Real.exp (Real.log T - u/2) by
      linarith only [Real.add_one_le_exp (Real.log T - u/2)]) (by linarith))
  apply (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc,← Real.exp_add,add_sub_cancel,Real.exp_log hp]

/-- A single coefficient for all 1 ≤ u ≤ 2 log T. The window premise
is vacuous up to 2 log T - 2 log log T. -/
theorem signed_landau_through_two_log {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T u : ℝ, 9 ≤ T → 1 ≤ u → u ≤ 2 * Real.log T →
      EdgeWindowsAt C T u → ‖landauSum T u‖ ≤ K*T*Real.log T := by
  obtain ⟨Cr,hCr,hr⟩ := sharp_moving_right hC
  obtain ⟨Cg,hCg,R,hR⟩ := WeilEF.good_heights_moving_centered_exponential_horizontals
  obtain ⟨D,hD,hs⟩ := exists_landauSum_short_height_bound
  let A := R 1
  let J := 9+2*∑' k, mangoldtSquareCoeff k
  have hJ : 0 ≤ J := by
    have h : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg
    dsimp [J]; positivity
  refine ⟨Cr+(Ncount 0 A:ℝ)+4*J+20*Cg*Real.exp 1+8*D,by positivity,?_⟩
  intro T u hT hu hu' hw
  let j := Nat.floor T - 6
  let B := R j
  let c := 1+1/u
  let L := Real.log (T+3)
  let Q := Real.exp (u/2)
  have hp : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hQ : 0 < Q := Real.exp_pos _
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hL1 : 1 ≤ L := hL.trans (Real.log_le_log hp (by linarith))
  have hL2 : L ≤ 2 * Real.log T := by
    have h := Real.log_le_log (show 0 < T+3 by linarith) (show T+3 ≤ T*T by nlinarith)
    rw [Real.log_mul hp.ne' hp.ne'] at h
    dsimp [L]; linarith
  have hl : 0 < Real.log T := by linarith
  have hQT : Q ≤ T :=
    (Real.exp_le_exp.mpr (show u/2 ≤ Real.log T by linarith)).trans_eq (Real.exp_log hp)
  obtain ⟨_,hjT,hTB,hBT⟩ := Real.goodHeight_floor_choice R
    (fun k => ⟨(hR k).1,(hR k).2.1⟩) hT
  change (j:ℝ) ≤ T at hjT
  change T ≤ B at hTB
  change B ≤ T+2 at hBT
  obtain ⟨hAlo,hAhi,hAgood,hAh⟩ := hR 1
  norm_num at hAlo hAhi
  change 8 ≤ A at hAlo
  change A ≤ 9 at hAhi
  obtain ⟨_,_,hBgood,hBh⟩ := hR j
  have goodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A := fun ρ hρ h =>
    (hAgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  have goodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B := fun ρ hρ h =>
    (hBgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  have hlow : ‖landauSum A u‖ ≤ (Ncount 0 A:ℝ)*T*Real.log T := by
    have h := norm_landauSum_le_count A u
    rw [abs_of_pos hu0] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hQT (Nat.cast_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) hL)
  have hright := hr T u A B hp hL hu hu' (abs_le.mpr ⟨by linarith, by linarith⟩) hw
  have hleft : ‖leftLandauLine A B u‖ ≤ 4*J*T*Real.log T := by
    have h := norm_leftLandauLine_le_log_budget A B u L hAlo (by linarith) hu0 hL1
      (Real.log_le_log (by linarith) (by linarith))
    have hi : 1/u ≤ 1 := (div_le_one hu0).mpr hu
    have h₁ := mul_le_mul_of_nonneg_left (show 1+1/u ≤ 2 by linarith) hJ
    have h₂ := mul_le_mul h₁ hL2 (by linarith : 0 ≤ L) (by positivity)
    apply (h.trans h₂).trans
    linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith)
      (by positivity : 0 ≤ 4*J*Real.log T)]
  have hshort : ‖landauSum B u - landauSum T u‖ ≤ 8*D*T*Real.log T := by
    have ha := hs T B u (by linarith) hTB hBT
    rw [abs_of_pos hu0] at ha
    have hlog := Real.log_add_four_le_two_log_add_three hT
    have hm := hlog.trans (show 2*L ≤ 4*Real.log T by linarith)
    exact (ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*D))
      hQT hQ.le (by positivity))).trans_eq (by ring)
  have hhorizontal : ‖movingHorizontalCorrection c A B u‖ ≤ 20*Cg*Real.exp 1*T*Real.log T := by
    let hor := fun y : ℝ => ∫ σ in (-1:ℝ)..c,
      Complex.exp ((u:ℂ)*((σ:ℂ)+y*I-1/2))*logDeriv riemannZeta ((σ:ℂ)+y*I)
    have hbot := hAh u A hu (Or.inl rfl)
    have htop := hBh u B hu (Or.inl rfl)
    norm_num only [Nat.cast_one,show (1:ℝ)+10=11 by norm_num] at hbot
    have hj := Real.log_nat_add_ten_le_two_log_add_three hT hjT
    have h11 : Real.log 11 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have hj0 := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)+10 by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have h11sq := (sq_le_sq₀ (Real.log_nonneg (by norm_num : (1:ℝ)≤11)) (by linarith)).2 h11
    have hjsq := (sq_le_sq₀ hj0 (by linarith : 0 ≤ 2*L)).2 hj
    have hB₁ : ‖hor A‖ ≤ Cg*L^2*(Real.exp 1*Q/u) := hbot.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11sq hCg.le) (by positivity))
    have hB₂ : ‖hor B‖ ≤ Cg*(2*L)^2*(Real.exp 1*Q/u) := htop.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjsq hCg.le) (by positivity))
    have hh : ‖movingHorizontalCorrection c A B u‖ ≤ ‖hor A‖+‖hor B‖ := by
      unfold movingHorizontalCorrection
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right norm_landau_horizontal_normalizer_le_one
        (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_sub_le _ _)
    apply (hh.trans (add_le_add hB₁ hB₂)).trans
    have hsq := pow_le_pow_left₀ (show 0 ≤ L by linarith) hL2 2
    have ht : Q * Real.log T ≤ T * u := exp_half_mul_log hp hu hu'
    rw [← add_mul, ← mul_div_assoc,div_le_iff₀ hu0]
    linarith only [mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 5*Cg*Real.exp 1*Q),
      mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 20*Cg*Real.exp 1*Real.log T)]
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hu0]
  have hid := landauSum_sub_eq_moving_sides hc A B u (by linarith) (by linarith) goodA goodB
  have hb : landauSum T u = landauSum A u + (movingRightLine c A B u -
      leftLandauLine A B u + movingHorizontalCorrection c A B u) -
      (landauSum B u - landauSum T u) := by rw [← hid]; ring
  have hbr := (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hright hleft)) hhorizontal)
  rw [hb]
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hlow hbr)) hshort)).trans_eq (by ring)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
