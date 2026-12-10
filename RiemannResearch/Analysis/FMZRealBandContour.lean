import RiemannResearch.Analysis.FMZRealBandRight

/-!
# Unconditional uniform estimates in the real FMZ frequency band

Two neighboring integers can contribute a main term of order T. The fixed
contour, including both horizontal segments and the short terminal window,
bounds every other contribution uniformly in the band.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

/-- The actual centered Landau sum divided by height is uniformly bounded
for exp(-log(T)/4) ≤ u ≤ log(T)/8. -/
theorem realLandauBand_unconditional : RealLandauBand := by
  obtain ⟨Cg, hCg, R, hR⟩ := WeilEF.good_heights_centered_exponential_horizontals
  obtain ⟨D, hD, htransfer⟩ := exists_landauSum_short_height_bound
  let A : ℝ := R 1
  let S : ℝ := ∑' k : ℕ, mangoldtSquareCoeff k
  let Na : ℝ := (Ncount 0 A : ℝ)
  have hS : 0 ≤ S := tsum_nonneg mangoldtSquareCoeff_nonneg
  have hNa : 0 ≤ Na := Nat.cast_nonneg _
  have hnear : 0 ≤ rightNearConstant := by unfold rightNearConstant; positivity
  let C := 64 * Na + (4 * S + 4 * rightNearConstant) + 128 * (9 + 2 * S) + 960 * Cg + 256 * D
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (9 : ℝ)] with T hT
  intro u hlo hhi
  have hT0 : 0 < T := by linarith
  let t := Real.log T
  let L := Real.log (T + 3)
  let Y := Real.exp (t / 2)
  let E := Real.exp (t / 4)
  let e := Real.exp (3 * u / 2)
  let F := 64 * T
  let G := (1 + 1 / u) * L
  change Real.exp (-t / 4) ≤ u at hlo
  change u ≤ t / 8 at hhi
  have hu := (Real.exp_pos _).trans_le hlo
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by
    dsimp only [L]; rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_d9]
  have hL0 := zero_le_one.trans hL
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have hY : 1 ≤ Y := Real.one_le_exp_iff.mpr (by linarith)
  have hY0 := zero_le_one.trans hY
  have hYY : Y ^ 2 = T := by
    dsimp only [Y, t]; rw [pow_two, ← Real.exp_add, show Real.log T / 2 + Real.log T / 2 = Real.log T by ring, Real.exp_log hT0]
  have hYT : Y ≤ T := by rw [← hYY]; nlinarith only [hY]
  have hEE : E ^ 2 = Y := by dsimp only [E, Y]; rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hlogT : L ≤ 2 * t := by
    have hh := Real.log_le_log (show 0 < T + 3 by linarith) (show T + 3 ≤ T * T by nlinarith only [hT])
    simpa only [L, t, Real.log_mul hT0.ne' hT0.ne', two_mul] using hh
  have hEL : 1 + t / 4 ≤ E := by simpa only [add_comm] using Real.add_one_le_exp (t / 4)
  have hLE : L ≤ 8 * E := by linarith only [hlogT, hEL]
  have hLY : L ^ 2 ≤ 64 * Y := by
    calc
      _ ≤ (8 * E) ^ 2 := pow_le_pow_left₀ hL0 hLE 2
      _ = _ := by rw [mul_pow, hEE]; norm_num
  have heY : e ≤ Y := Real.exp_le_exp.mpr (by linarith only [ht, hhi])
  have hlarge : Real.exp (5 * u / 2) ≤ T :=
    (Real.exp_le_exp.mpr (by linarith only [ht, hhi] : 5 * u / 2 ≤ t / 2)).trans hYT
  have heF : e ≤ F := (heY.trans hYT).trans (by dsimp [F]; linarith)
  have heL2F : e * L ^ 2 ≤ F := by
    refine (mul_le_mul heY hLY (sq_nonneg _) hY0).trans_eq ?_
    dsimp only [F]; rw [← hYY]; ring
  have hhalf : Real.exp (|u| / 2) ≤ e := by
    rw [abs_of_pos hu]; exact Real.exp_le_exp.mpr (by linarith)
  have hi : 1 / u ≤ Y := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) hlo
    simp only [one_div, ← Real.exp_neg] at hh
    simpa only [one_div, Y] using hh.trans (Real.exp_le_exp.mpr
      (show -(-t / 4) ≤ t / 2 by linarith only [ht]))
  have hG : G ≤ 128 * T := by
    have hL' : L ≤ 64 * Y := (show L ≤ L ^ 2 by nlinarith only [hL]).trans hLY
    have hI : 1 + 1 / u ≤ 2 * Y := by linarith
    refine (mul_le_mul hI hL' hL0 (by positivity)).trans_eq ?_
    rw [← hYY]; ring
  let j : ℕ := Nat.floor T - 6
  let B : ℝ := R j
  have hRgeom : ∀ k : ℕ, (k : ℝ) + 7 ≤ R k ∧ R k ≤ (k : ℝ) + 8 :=
    fun k => ⟨(hR k).1, (hR k).2.1⟩
  obtain ⟨hj1, hjT, hTB, hBT⟩ := Real.goodHeight_floor_choice R hRgeom hT
  change (j : ℝ) ≤ T at hjT
  change T ≤ B at hTB
  change B ≤ T + 2 at hBT
  obtain ⟨hAlo, hAhi, hAgood, hAh⟩ := hR 1
  norm_num at hAlo hAhi
  change 8 ≤ A at hAlo
  change A ≤ 9 at hAhi
  have hAB : A ≤ B := by linarith
  have hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A := by
    intro ρ hρ him
    exact (hAgood ρ (Or.inl him) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  obtain ⟨_, _, hBgood, hBh⟩ := hR j
  have hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B := by
    intro ρ hρ him
    exact (hBgood ρ (Or.inl him) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  have hlow : ‖landauSum A u‖ ≤ Na * F := by
    calc
      _ ≤ Na * Real.exp (|u| / 2) := norm_landauSum_le_count A u
      _ ≤ Na * e := mul_le_mul_of_nonneg_left hhalf hNa
      _ ≤ _ := mul_le_mul_of_nonneg_left heF hNa
  have hright : ‖rightLandauLine A B u‖ ≤ (4 * S + 4 * rightNearConstant) * T := by
    refine (norm_rightLandauLine_real_band hAB hu.le).trans ?_
    have hlen : B - A ≤ 2 * T := by linarith
    have hz := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ 4 * S)
    have hw := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 2 * rightNearConstant)
    change 4 * Real.exp (5 * u / 2) * S + _ ≤ _
    linarith only [hz, hw]
  have hlogB : Real.log B ≤ L :=
    Real.log_le_log (by linarith : 0 < B) (by linarith)
  have hleft : ‖leftLandauLine A B u‖ ≤ (9 + 2 * S) * G := by
    simpa only [G, mul_assoc] using
      norm_leftLandauLine_le_log_budget A B u L hAlo hAB hu hL hlogB
  have hlog11 : Real.log 11 ≤ L :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog11sq : (Real.log 11) ^ 2 ≤ L ^ 2 := by
    nlinarith only [hlog11, hL0, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]
  have hlogj : Real.log ((j : ℝ) + 10) ≤ 2 * L :=
    Real.log_nat_add_ten_le_two_log_add_three hT hjT
  have hlogjsq : (Real.log ((j : ℝ) + 10)) ^ 2 ≤ 4 * L ^ 2 := by
    nlinarith only [hlogj, hL0, Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ (j : ℝ) + 10)]
  have hbottom := hAh u A (Or.inl rfl)
  have htop := hBh u B (Or.inl rfl)
  rw [abs_of_pos hu] at hbottom htop
  simp only [Nat.cast_one, show (1 : ℝ) + 10 = 11 by norm_num] at hbottom
  change ‖_‖ ≤ 3 * e * Cg * (Real.log 11) ^ 2 at hbottom
  change ‖_‖ ≤ 3 * e * Cg * (Real.log ((j : ℝ) + 10)) ^ 2 at htop
  have hbottom' := hbottom.trans
    (mul_le_mul_of_nonneg_left hlog11sq (by positivity : 0 ≤ 3 * e * Cg))
  have htop' := htop.trans
    (mul_le_mul_of_nonneg_left hlogjsq (by positivity : 0 ≤ 3 * e * Cg))
  have hhorizontal : ‖horizontalLandauCorrection A B u‖ ≤ 15 * Cg * F := by
    calc
      _ ≤ _ := (norm_horizontalLandauCorrection_le A B u).trans (add_le_add hbottom' htop')
      _ = (15 * Cg) * (e * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heL2F (by positivity)
  have hshortlog : Real.log (T + 4) ≤ 2 * L := Real.log_add_four_le_two_log_add_three hT
  have hheight : ‖landauSum B u - landauSum T u‖ ≤ 4 * D * F := by
    calc
      _ ≤ (2 * D * Real.log (T + 4)) * Real.exp (|u| / 2) :=
        htransfer T B u (by linarith) hTB hBT
      _ ≤ (2 * D * (2 * L)) * e := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hshortlog (by positivity)
        · exact hhalf
        · exact (Real.exp_pos _).le
        · positivity
      _ ≤ (4 * D) * (e * L ^ 2) := by
        have hLL : L ≤ L ^ 2 := by nlinarith only [hL]
        calc
          _ = (4 * D * e) * L := by ring
          _ ≤ (4 * D * e) * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by positivity)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heL2F (by positivity)
  have hfour := landauSum_sub_eq_four_sides A B u (by linarith) (by linarith) hgoodA hgoodB
  have heq : landauSum T u = landauSum A u + rightLandauLine A B u -
      leftLandauLine A B u + horizontalLandauCorrection A B u -
      (landauSum B u - landauSum T u) := by linear_combination hfour
  have hnorm : ‖landauSum T u‖ ≤ Na * F + (4 * S + 4 * rightNearConstant) * T +
      (9 + 2 * S) * G + 15 * Cg * F + 4 * D * F := by
    calc
      _ ≤ ‖landauSum A u‖ + ‖rightLandauLine A B u‖ + ‖leftLandauLine A B u‖ +
          ‖horizontalLandauCorrection A B u‖ + ‖landauSum B u - landauSum T u‖ := by
        conv_lhs => rw [heq]
        calc
          _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := by
            have ha := norm_add_le (landauSum A u) (rightLandauLine A B u)
            have hs := norm_sub_le (landauSum A u + rightLandauLine A B u) (leftLandauLine A B u)
            have hh := norm_add_le (landauSum A u + rightLandauLine A B u - leftLandauLine A B u)
              (horizontalLandauCorrection A B u)
            linarith
      _ ≤ _ := by linarith only [hlow, hright, hleft, hhorizontal, hheight]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  apply (div_le_iff₀ hT0).2
  refine hnorm.trans ?_
  have hleft' := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 9 + 2 * S)
  dsimp only [F, C]
  linarith only [hleft']

end RiemannResearch.Analysis.GeneralFrequencyFMZ
