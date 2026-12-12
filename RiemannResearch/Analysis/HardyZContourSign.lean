import RiemannResearch.Analysis.OccupiedWindowJointSigns
import RiemannResearch.Analysis.ComplexIntegralLogLift
import RiemannResearch.Analysis.OccupiedWindowParity
import RiemannResearch.RH.WeilExplicitFormula.RvM.MainTerm
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Hardy.ZFunction

/-!
# Critical prefix signs from Hardy's Z and the completed contour

We use the same half-contour as the folded argument principle. The ratio
of its endpoint values has sign (-1)^N. This avoids choosing phases of
the gamma factor or assuming that critical zeros are simple.
-/

noncomputable section
open Zeta23 Zeta23.RvM Complex Set MeasureTheory
open Zeta23.XiPrime (sline sline_im sline_re Gfun_ne_zero normG_pos hardyZ hardyZ_eq ZC ephase)
namespace RiemannResearch.Analysis.FixedRankContour

private theorem exp_side {a b : ℝ} (hab : a ≤ b) (v c : ℂ)
    (hh : ∀ t ∈ Icc a b, 1 ≤ ((t : ℂ)*v+c).im)
    (hn : ∀ t ∈ Icc a b, completedRiemannZeta ((t : ℂ)*v+c) ≠ 0) :
    Complex.exp ((∫ t in a..b, logDeriv completedRiemannZeta ((t : ℂ)*v+c)) * v) =
      completedRiemannZeta ((b : ℂ)*v+c) / completedRiemannZeta ((a : ℂ)*v+c) := by
  let p := fun t : ℝ => (t : ℂ)*v+c
  have ha (t) (ht : t ∈ Icc a b) : AnalyticAt ℂ completedRiemannZeta (p t) := by
    have h : 1 ≤ (p t).im := hh t ht
    apply RvM.analyticAt_completedRiemannZeta <;> intro e <;> rw [e] at h <;> norm_num at h
  obtain ⟨L,_,_,he,hd⟩ := Complex.exists_affine_logLift hab ha hn
    (Complex.exp_log (hn a (left_mem_Icc.mpr hab)))
  have hc : ContinuousOn (fun t => logDeriv completedRiemannZeta (p t) * v) (Icc a b) := by
    have hp : Continuous p := by unfold p; fun_prop
    intro t ht
    exact (((ha t ht).deriv.continuousAt.div (ha t ht).continuousAt (hn t ht)).comp
      (f := p) hp.continuousAt).mul continuousAt_const |>.continuousWithinAt
  have hL : (∫ t in a..b, logDeriv completedRiemannZeta (p t) * v) = L b - L a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable_of_Icc hab)
    intro t ht
    rw [uIcc_of_le hab] at ht
    apply (hd t ht).congr_deriv
    rw [logDeriv_apply]
    unfold p
    ring
  rw [← intervalIntegral.integral_mul_const, hL, Complex.exp_sub, he b (right_mem_Icc.mpr hab),
    he a (left_mem_Icc.mpr hab)]

private theorem exp_horizontal {t : ℝ} (ht : 1 ≤ t) (hg : GoodHeight t) :
    Complex.exp (∫ x in (1/2:ℝ)..2, logDeriv completedRiemannZeta (x + t*I)) =
      completedRiemannZeta (2 + t*I) / completedRiemannZeta (sline t) := by
  have he := exp_side (show (1:ℝ)/2 ≤ 2 by norm_num) 1 (t*I)
    (fun x _ => by simpa using ht)
    (fun x _ h => hg _ (completedRiemannZeta_eq_zero_iff.mp h) (by simp))
  simpa [sline] using he

theorem exp_completed_halfContour {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) :
    Complex.exp (halfContour (logDeriv completedRiemannZeta) a b) =
      completedRiemannZeta (sline b) / completedRiemannZeta (sline a) := by
  have hr : Complex.exp ((∫ t in a..b, logDeriv completedRiemannZeta (2 + t*I))*I) =
      completedRiemannZeta (2 + b*I) / completedRiemannZeta (2 + a*I) := by
    simpa only [add_comm _ (2 : ℂ)] using
      exp_side hab.le I 2 (fun t ht => by simpa using ha.trans ht.1)
        (fun t _ => completedRiemannZeta_ne_zero_of_one_le_re (by norm_num))
  have ha' : completedRiemannZeta (2 + a*I) ≠ 0 :=
    completedRiemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hb' : completedRiemannZeta (2 + b*I) ≠ 0 :=
    completedRiemannZeta_ne_zero_of_one_le_re (by norm_num)
  rw [halfContour, Complex.exp_sub, Complex.exp_add, exp_horizontal ha hga, hr,
    exp_horizontal (ha.trans hab.le) hgb]
  generalize completedRiemannZeta (2 + a*I) = A at ha' ⊢
  generalize completedRiemannZeta (2 + b*I) = B at hb' ⊢
  rw [div_div_eq_mul_div]
  field_simp

private theorem completed_sline (t : ℝ) :
    completedRiemannZeta (sline t) = (‖XiPrime.Gfun t‖ : ℂ) * (hardyZ t : ℂ) := by
  have h0 : sline t ≠ 0 := by intro e; have h := sline_re t; rw [e] at h; norm_num at h
  rw [completedRiemannZeta_eq_Gammaℝ_mul h0 (Gfun_ne_zero t), hardyZ_eq, ZC, ephase,
    ← mul_assoc, mul_div_cancel₀ _
      (by exact_mod_cast (normG_pos t).ne' : (‖XiPrime.Gfun t‖ : ℂ) ≠ 0)]
  rfl

/-- Ratio of Hardy values with both amplitude factors retained. -/
theorem hardyZ_ratio {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) :
    ‖XiPrime.Gfun b‖ * hardyZ b / (‖XiPrime.Gfun a‖ * hardyZ a) =
      Real.exp (halfContour (logDeriv completedRiemannZeta) a b).re *
        (criticalSign a * criticalSign b) := by
  have hh := exp_completed_halfContour ha hab hga hgb
  rw [completed_sline, completed_sline, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div] at hh
  have he := congrArg Complex.re hh
  rw [Complex.exp_re, Complex.ofReal_re] at he
  have him : (halfContour (logDeriv completedRiemannZeta) a b).im =
      (Ncount a b : ℝ) * Real.pi := by
    rw [N_eq_halfContour_completedZeta ha hab hga hgb]
    field_simp [Real.pi_ne_zero]
  rw [him, Real.cos_nat_mul_pi] at he
  have hsign (u : ℝ) : (-1:ℝ) ^ Ncount 0 u = criticalSign u := by
    rw [prefix_split, pow_add, pow_mul]
    norm_num [criticalSign]
  rw [← he, ← hsign, ← hsign, Ncount_add (by linarith : 0 ≤ a) hab.le, pow_add,
    ← mul_assoc ((-1:ℝ)^Ncount 0 a)]
  have e : (-1:ℝ) ^ Ncount 0 a * (-1:ℝ) ^ Ncount 0 a = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e, one_mul]

/-- Normalized two-point Hardy correlation at nonzero endpoints. -/
theorem hardyZ_joint {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) :
    hardyZ a / |hardyZ a| * (hardyZ b / |hardyZ b|) = criticalSign a * criticalSign b := by
  have hn (x : ℝ) (hx : GoodHeight x) : hardyZ x ≠ 0 := by
    intro h
    apply hx (sline x) _ (sline_im x)
    rw [← completedRiemannZeta_eq_zero_iff, completed_sline, h]
    simp
  have hp := hardyZ_ratio ha hab hga hgb
  have hs (x : ℝ) : |criticalSign x| = 1 := by simp [criticalSign]
  have h := congrArg abs hp
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, hs, hs, one_mul, mul_one,
    abs_of_pos (normG_pos a), abs_of_pos (normG_pos b), abs_of_pos (Real.exp_pos _)] at h
  rw [← h] at hp
  have hd := hn a hga
  have he := hn b hgb
  have hA := normG_pos a
  have hB := normG_pos b
  have haz := abs_pos.mpr hd
  have hbz := abs_pos.mpr he
  have heq : criticalSign a * criticalSign b =
      (‖XiPrime.Gfun b‖ * hardyZ b / (‖XiPrime.Gfun a‖ * hardyZ a)) /
      (‖XiPrime.Gfun b‖ * |hardyZ b| / (‖XiPrime.Gfun a‖ * |hardyZ a|)) :=
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact hp.symm)
  rw [heq]
  field_simp
  ring_nf
  simp [sq_abs]

/-- All selected endpoints must be good and inside the block. The
unconditional clipped identity at exceptional heights uses prefix signs. -/
theorem jointSign_hardyZ {T d t : ℝ} (ht : 1 ≤ T) (hd : 0 < d) (hl : T ≤ t)
    (hg : GoodHeight t) (A : Finset ℕ)
    (he : ∀ j ∈ A, t + (↑(j+1 : ℕ) : ℝ)*d ≤ 2*T ∧
      GoodHeight (t + (↑(j+1 : ℕ) : ℝ)*d)) :
    jointSign T d A t =
      ∏ j ∈ A, (hardyZ t / |hardyZ t|) *
        (hardyZ (t + (↑(j+1 : ℕ) : ℝ)*d) / |hardyZ (t + (↑(j+1 : ℕ) : ℝ)*d)|) := by
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨hu,hg'⟩ := he j hj
  have hlt : t < t + (↑(j+1 : ℕ) : ℝ)*d := lt_add_of_pos_right _ (by positivity)
  rw [hardyZ_joint (ht.trans hl) hlt hg hg']
  simp only [endpointSigns, blockSign, Nat.cast_zero, zero_mul, add_zero,
    min_eq_left (hlt.le.trans hu), min_eq_left hu, max_eq_right hl, max_eq_right (hl.trans hlt.le)]

end RiemannResearch.Analysis.FixedRankContour
