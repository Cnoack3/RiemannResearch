import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.MidpointMellinKernel

/-! # The uniform real-base Ford–Meng–Zaharescu Landau formula -/
noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ZeroOrdinate ActualZeroOrdinate

private theorem classicalKernel_add (q : ℕ) (A B C u : ℝ) :
    classicalKernel q A B u + classicalKernel q B C u = classicalKernel q A C u := by
  rw [classicalKernel,classicalKernel,classicalKernel,← mul_add,finitePhaseKernel_add_adjacent]

private theorem kernel_length_bound (A B : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖classicalKernel (nearestPrimePower u) A B u‖ ≤ 4*Real.exp u*|B-A| := by
  let q := nearestPrimePower u
  have hq := nearestPrimePower_pos u
  have hlog := Real.log_le_log hq (nearestPrimePower_le hu.le)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hΛ := ArithmeticFunction.vonMangoldt_le_log (n:=q)
  have hcoef : (Λ q:ℝ)/(2*Real.pi) ≤ 4*Real.exp u := by
    apply (div_le_self ArithmeticFunction.vonMangoldt_nonneg (by linarith [Real.pi_gt_three])).trans
    change Real.log (q:ℝ) ≤ _ at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Real.add_one_le_exp u]
  rw [classicalKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  exact mul_le_mul hcoef (norm_finitePhaseKernel_le_abs_length _ _ _) (norm_nonneg _) (by positivity)

private theorem large_frequency_FMZ :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → 1 ≤ u →
      ‖(Real.exp (u/2):ℂ)*landauSum T u + classicalKernel (nearestPrimePower u) 0 T u‖
      ≤ C*(Real.exp u*(1+u+Real.log (T+3))^2) := by
  obtain ⟨Cr,hCr,hr⟩ := moving_right_classical_bound
  obtain ⟨Cg,hCg,R,hR⟩ := WeilEF.good_heights_moving_centered_exponential_horizontals
  obtain ⟨D,hD,hs⟩ := exists_landauSum_short_height_bound
  let A := R 1
  let J := 9+2*∑' k, mangoldtSquareCoeff k
  have hJ : 0 ≤ J := by have h : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg; dsimp [J]; positivity
  let C := Cr+(Ncount 0 A:ℝ)+44+2*J+5*Cg*Real.exp 1+4*D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T u hT hu
  let X := Real.exp u
  let Q := Real.exp (u/2)
  let c := 1+1/u
  let L := Real.log (T+3)
  let E := X*(1+u+L)^2
  let j := Nat.floor T - 6
  let B := R j
  let q := nearestPrimePower u
  have hu0 : 0 < u := by linarith
  have hX : 0 < X := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hQX : Q ≤ X := Real.exp_le_exp.mpr (by linarith)
  have hQQ : Q*Q = X := by dsimp [Q,X]; rw [← Real.exp_add]; congr 1; ring
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (T+3)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have he1 : X ≤ E := le_mul_of_one_le_right hX.le
    (one_le_pow₀ (by linarith : 1 ≤ 1+u+L))
  have he2 : X*L^2 ≤ E := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ L) (by linarith : L ≤ 1+u+L) 2) hX.le
  have he3 : X*L ≤ E := (mul_le_mul_of_nonneg_left (by nlinarith only [hL] : L ≤ L^2) hX.le).trans he2
  have he4 : X*(1+u)^2 ≤ E := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1+u) (by linarith : 1+u ≤ 1+u+L) 2) hX.le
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
  have normQ (z : ℂ) : ‖(Q:ℂ)*z‖ = Q*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ]
  have hlow : ‖(Q:ℂ)*landauSum A u‖ ≤ (Ncount 0 A:ℝ)*E := by
    rw [normQ]
    have h := norm_landauSum_le_count A u
    rw [abs_of_pos hu0] at h
    calc
      _ ≤ Q*((Ncount 0 A:ℝ)*Q) := mul_le_mul_of_nonneg_left h hQ.le
      _ = (Ncount 0 A:ℝ)*X := by rw [← hQQ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg _)
  have hkA : ‖classicalKernel q 0 A u‖ ≤ 36*E := by
    have h := kernel_length_bound 0 A hu0
    rw [sub_zero,abs_of_nonneg (by linarith : 0 ≤ A)] at h
    have h' := mul_le_mul_of_nonneg_left hAhi (by positivity : 0 ≤ 4*X)
    linarith only [h,h',he1]
  have hkB : ‖classicalKernel q T B u‖ ≤ 8*E := by
    have h := kernel_length_bound T B hu0
    rw [abs_of_nonneg (sub_nonneg.mpr hTB)] at h
    have h' := mul_le_mul_of_nonneg_left (show B-T ≤ 2 by linarith) (by positivity : 0 ≤ 4*X)
    linarith only [h,h',he1]
  have hright : ‖(Q:ℂ)*movingRightLine c A B u + classicalKernel q A B u‖ ≤ Cr*E := by
    have h := hr u A B hu
    linarith only [h,mul_le_mul_of_nonneg_left he4 hCr.le]
  have hleft : ‖(Q:ℂ)*leftLandauLine A B u‖ ≤ 2*J*E := by
    rw [normQ]
    have h := norm_leftLandauLine_le_log_budget A B u L hAlo (by linarith) hu0 hL
      (Real.log_le_log (by linarith) (by linarith))
    change _ ≤ J*(1+1/u)*L at h
    have hi : 1/u ≤ 1 := (div_le_one hu0).mpr hu
    have h₁ := mul_le_mul_of_nonneg_right (show 1+1/u ≤ 2 by linarith) hJ
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L by linarith)
    have h₃ := mul_le_mul hQX (h.trans (by linarith only [h₂] : J*(1+1/u)*L ≤ 2*J*L))
      (norm_nonneg _) hX.le
    have h₄ := mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 2*J)
    linarith only [h₃,h₄]
  have hshort : ‖(Q:ℂ)*(landauSum B u - landauSum T u)‖ ≤ 4*D*E := by
    rw [normQ]
    have hh := hs T B u (by linarith) hTB hBT
    rw [abs_of_pos hu0] at hh
    have hlog := Real.log_add_four_le_two_log_add_three hT
    change _ ≤ 2*L at hlog
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*D)) hQ.le
    have h₂ := mul_le_mul_of_nonneg_left (hh.trans h₁) hQ.le
    have he : Q*(2*D*(2*L)*Q) = 4*D*(X*L) := by rw [← hQQ]; ring
    exact h₂.trans (he.le.trans (by linarith only [mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 4*D)]))
  have hhorizontal : ‖(Q:ℂ)*movingHorizontalCorrection c A B u‖ ≤ 5*Cg*Real.exp 1*E := by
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
    have hd : Real.exp 1*Q/u ≤ Real.exp 1*Q := div_le_self (by positivity) hu
    have hB₁ : ‖hor A‖ ≤ Cg*L^2*(Real.exp 1*Q) := hbot.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h11sq hCg.le) hd (by positivity) (by positivity))
    have hB₂ : ‖hor B‖ ≤ Cg*(2*L)^2*(Real.exp 1*Q) := htop.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hjsq hCg.le) hd (by positivity) (by positivity))
    have hh : ‖movingHorizontalCorrection c A B u‖ ≤ ‖hor A‖+‖hor B‖ := by
      unfold movingHorizontalCorrection
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right norm_landau_horizontal_normalizer_le_one (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_sub_le _ _)
    rw [normQ]
    have h := mul_le_mul_of_nonneg_left (hh.trans (add_le_add hB₁ hB₂)) hQ.le
    have he : Q*(Cg*L^2*(Real.exp 1*Q)+Cg*(2*L)^2*(Real.exp 1*Q)) =
        5*Cg*Real.exp 1*(X*L^2) := by rw [← hQQ]; ring
    exact h.trans (he.le.trans (mul_le_mul_of_nonneg_left he2 (by positivity)))
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hu0]
  have hid := landauSum_sub_eq_moving_sides hc A B u (by linarith) (by linarith) goodA goodB
  have hk1 := classicalKernel_add q 0 A B u
  have hk2 := classicalKernel_add q 0 T B u
  have hsplit : (Q:ℂ)*landauSum T u + classicalKernel q 0 T u =
      ((Q:ℂ)*landauSum A u + classicalKernel q 0 A u) +
      ((Q:ℂ)*movingRightLine c A B u + classicalKernel q A B u) -
      (Q:ℂ)*leftLandauLine A B u + (Q:ℂ)*movingHorizontalCorrection c A B u -
      (Q:ℂ)*(landauSum B u - landauSum T u) + (-classicalKernel q T B u) := by
    linear_combination (Q:ℂ)*hid + hk2 - hk1
  change ‖(Q:ℂ)*landauSum T u + classicalKernel q 0 T u‖ ≤ C*E
  rw [hsplit]
  apply (Complex.norm_add_sub_add_sub_add_le _ _ _ _ _ _).trans
  rw [norm_neg]
  have hl := (norm_add_le ((Q:ℂ)*landauSum A u) (classicalKernel q 0 A u)).trans (add_le_add hlow hkA)
  dsimp only [C]
  linarith only [hl,hright,hleft,hshort,hhorizontal,hkB]

private theorem small_height_FMZ {T u : ℝ} (hT : 1 < T) (hT9 : T ≤ 9) (hu : 0 < u) :
    ‖(Real.exp (u/2):ℂ)*landauSum T u + classicalKernel (nearestPrimePower u) 0 T u‖ ≤
      ((Ncount 0 9:ℝ)+36)*Real.exp u := by
  have hl := norm_landauSum_le_count T u
  rw [abs_of_pos hu] at hl
  have hn : (Ncount 0 T:ℝ) ≤ (Ncount 0 9:ℝ) := by exact_mod_cast Ncount_mono le_rfl hT9
  have he : Real.exp (u/2)*Real.exp (u/2) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have hh := mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)) (Real.exp_pos (u/2)).le
  have h₁ : ‖(Real.exp (u/2):ℂ)*landauSum T u‖ ≤ (Ncount 0 9:ℝ)*Real.exp u := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← he]
    linarith only [hh]
  have h₂ := kernel_length_bound 0 T hu
  rw [sub_zero,abs_of_pos (by linarith : 0<T)] at h₂
  have hh₂ := mul_le_mul_of_nonneg_left hT9 (by positivity : 0 ≤ 4*Real.exp u)
  apply (norm_add_le _ _).trans
  linarith only [h₁,h₂,hh₂]

/-- The real-base FMZ formula, including every positive frequency and every
height greater than one. The arithmetic selector is the same on all ranges. -/
theorem fmzRealLandauFormula_unconditional : FMZRealLandauFormula := by
  obtain ⟨D,hD,hd⟩ := small_FMZ_landau
  obtain ⟨K,hK,hk⟩ := large_frequency_FMZ
  let J := (Ncount 0 9:ℝ)+36
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let C := 4*J + 4*D + 16*K
  refine ⟨nearestPrimePower,fun u _ => nearestPrimePower_spec u,C,by dsimp [C]; positivity,?_⟩
  intro T hT u hu
  let L := Real.log 2 + Real.log T
  let F := Real.exp u * (L+u)^2 + L/u
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    linarith
  have hL : (1:ℝ)/2 ≤ L := by dsimp [L]; linarith [Real.log_pos hT]
  have hX := Real.one_le_exp_iff.mpr hu.le
  have hLu : 0 ≤ L/u := div_nonneg (by linarith) hu.le
  have hsq : (1:ℝ)/4 ≤ (L+u)^2 := by nlinarith only [hL,hu.le,sq_nonneg (L+u-1/2)]
  have hxF : Real.exp u ≤ 4*F := by
    dsimp [F]
    have h := mul_le_mul_of_nonneg_left hsq (Real.exp_pos u).le
    linarith
  have hF : 0 ≤ F := by dsimp [F]; exact add_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hLu
  have hlog : Real.log (T+3) ≤ 2*L := by
    have h := Real.log_le_log (by linarith : 0<T+3) (by linarith : T+3 ≤ 2*(2*T))
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by linarith)] at h
    dsimp [L]
    linarith [Real.log_pos hT]
  change ‖(Real.exp (u/2):ℂ)*landauSum T u + classicalKernel (nearestPrimePower u) 0 T u‖ ≤
    C*(Real.exp u*(Real.log 2+u+Real.log T)^2 + (Real.log 2+Real.log T)/u)
  rw [show Real.log 2+u+Real.log T = L+u by dsimp [L]; ring]
  change _ ≤ C*F
  by_cases h9 : 9 ≤ T
  · by_cases h1 : 1 ≤ u
    · have harg : 1+u+Real.log (T+3) ≤ 4*(L+u) := by linarith
      have hpos := Real.log_nonneg (by linarith : 1 ≤ T+3)
      have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1+u+Real.log (T+3)) harg 2
      have hbase := mul_le_mul_of_nonneg_left hs (Real.exp_pos u).le
      have hbig : Real.exp u*(1+u+Real.log (T+3))^2 ≤ 16*F := by dsimp [F]; linarith
      have h := (hk T u h9 h1).trans (mul_le_mul_of_nonneg_left hbig hK.le)
      exact h.trans (by dsimp [C]; nlinarith only [mul_nonneg hJ hF,mul_nonneg hD.le hF])
    · have h := hd T u h9 hu (le_of_not_ge h1)
      have hpos := Real.log_nonneg (by linarith : 1 ≤ T+3)
      have hsq' := pow_le_pow_left₀ hpos (show Real.log (T+3) ≤ 2*(L+u) by linarith) 2
      have hdiv := div_le_div_of_nonneg_right hlog hu.le
      have he := mul_le_mul_of_nonneg_right hX (sq_nonneg (L+u))
      have hbase : (Real.log (T+3))^2+Real.log (T+3)/u ≤ 4*F := by
        dsimp only [F]; simp only [div_eq_mul_inv] at hdiv hLu ⊢; linarith
      exact h.trans ((mul_le_mul_of_nonneg_left hbase hD.le).trans (by
        dsimp [C]; nlinarith only [mul_nonneg hJ hF,mul_nonneg hK.le hF]))
  · have h := small_height_FMZ hT (le_of_not_ge h9) hu
    exact h.trans ((mul_le_mul_of_nonneg_left hxF hJ).trans (by
      dsimp [C]; nlinarith only [mul_nonneg hD.le hF,mul_nonneg hK.le hF]))

end RiemannResearch.Analysis.GeneralFrequencyFMZ
