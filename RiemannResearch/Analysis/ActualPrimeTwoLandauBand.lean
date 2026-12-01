import RiemannResearch.Analysis.PrimePowerLandauContour
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The moving prime-two resonance for the actual zeta ordinates

On the compact frequency interval from `log 2 / 2` to `log 2`, keep the
whole prime-two phase kernel. All the other Dirichlet-series frequencies
have a fixed positive gap. For the corresponding analytic strategy see
Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, Lemma 1, https://arxiv.org/abs/math/0405459.
-/

noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem primeTwo_band_gap {u : ℝ} (hlo : Real.log 2 / 2 ≤ u)
    (hhi : u ≤ Real.log 2) {k : ℕ} (hk : k ≠ 2) :
    min (Real.log 2 / 2) (Real.log 3 - Real.log 2) ≤ |u - Real.log (k : ℝ)| := by
  rcases (show k = 0 ∨ k = 1 ∨ 3 ≤ k by omega) with rfl | rfl | hk₃
  · simpa [abs_of_pos (show 0 < u by linarith [log_two_pos])] using
      (min_le_left (Real.log 2 / 2) (Real.log 3 - Real.log 2)).trans hlo
  · simpa [abs_of_pos (show 0 < u by linarith [log_two_pos])] using
      (min_le_left (Real.log 2 / 2) (Real.log 3 - Real.log 2)).trans hlo
  · have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show (3 : ℝ) ≤ k by exact_mod_cast hk₃)
    have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

private def primeTwoGap : ℝ :=
  min (Real.log 2 / 2) (Real.log 3 - Real.log 2)

private theorem primeTwoGap_pos : 0 < primeTwoGap :=
  lt_min (by linarith [log_two_pos])
    (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))

/-- The complete prime-two contribution of the right contour, with its
coefficient taken positive so the contribution enters with a minus sign. -/
def primeTwoLandauKernel (A B u : ℝ) : ℂ :=
  ((Real.exp (3 * u / 2) / (2 * Real.pi) : ℝ) : ℂ) *
    ((mangoldtSquareCoeff 2 : ℂ) * finitePhaseKernel A B (u - Real.log 2))

/-- Isolate only the term at two, retaining every other term with its sign. -/
theorem rightLandauLine_add_primeTwoLandauKernel (A B : ℝ) {u : ℝ}
    (hlo : Real.log 2 / 2 ≤ u) (hhi : u ≤ Real.log 2) :
    rightLandauLine A B u + primeTwoLandauKernel A B u =
      -((Real.exp (3 * u / 2) / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' k : ℕ, if k = 2 then 0 else
          (mangoldtSquareCoeff k : ℂ) * finitePhaseKernel A B (u - Real.log (k : ℝ)) := by
  exact rightLandauLine_add_primePowerLandauKernel 2 A B u primeTwoGap_pos
    (fun k hk _ => primeTwo_band_gap hlo hhi hk)

/-- Exact arbitrary-cutoff identity with the full moving prime-two main term. -/
theorem landauSum_add_primeTwoLandauKernel_eq_complete (T A B u : ℝ)
    (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    landauSum T u + primeTwoLandauKernel 0 T u =
      (landauSum A u + primeTwoLandauKernel 0 A u) +
      (rightLandauLine A B u + primeTwoLandauKernel A B u) -
      leftLandauLine A B u + horizontalLandauCorrection A B u -
      (landauSum B u - landauSum T u) - primeTwoLandauKernel T B u :=
  landauSum_add_primePowerLandauKernel_eq_complete 2 T A B u hA hAB hgoodA hgoodB

/-- An arbitrary actual height has a uniform log-squared error in the whole
prime-two band, even at frequencies approaching the exact resonance. -/
theorem exists_uniform_primeTwo_landau_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → Real.log 2 / 2 ≤ u → u ≤ Real.log 2 →
      ‖landauSum T u + primeTwoLandauKernel 0 T u‖ ≤ C * (Real.log (T + 3)) ^ 2 := by
  exact exists_uniform_primePower_landau_bound 2 (half_pos log_two_pos) primeTwoGap_pos
    (fun _ hu _ hk _ => primeTwo_band_gap hu.1 hu.2 hk)

/-- The same prime normalization as the divisor probe, written using the
real angular frequency directly. -/
def primeTwoOrdinateProbe (T u : ℝ) : ℂ :=
  ((-(2 * Real.pi * Real.exp (u / 2)) / Real.log 2 : ℝ) : ℂ) *
    (ordinateSum T u / (T : ℂ))

/-- The exact moving main term after the prime normalization. -/
def primeTwoOrdinateProfile (T u : ℝ) : ℂ :=
  ((Real.exp (2 * u) / 4 : ℝ) : ℂ) *
    (finitePhaseKernel 0 T (u - Real.log 2) / (T : ℂ))

/-- The signed discrepancy splits into the horizontal transfer and the
complete arbitrary-height contour remainder. -/
theorem primeTwoOrdinateProbe_sub_profile (T u : ℝ) :
    primeTwoOrdinateProbe T u - primeTwoOrdinateProfile T u =
      ((-(2 * Real.pi * Real.exp (u / 2)) / Real.log 2 : ℝ) : ℂ) *
        (((ordinateSum T u - landauSum T u) / (T : ℂ)) +
          ((landauSum T u + primeTwoLandauKernel 0 T u) / (T : ℂ))) := by
  have hM : mangoldtSquareCoeff 2 = Real.log 2 / 4 := by
    rw [mangoldtSquareCoeff, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have he : Real.exp (u / 2) * Real.exp (3 * u / 2) = Real.exp (2*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hα : (-(2 * Real.pi * Real.exp (u / 2)) / Real.log 2) *
      (Real.exp (3*u/2)/(2*Real.pi)) * (Real.log 2 / 4) = -(Real.exp (2*u)/4) := by
    rw [← he]
    field_simp [Real.pi_ne_zero, log_two_pos.ne']
  have hcast := congrArg (fun x : ℝ => (x : ℂ)) hα
  simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hcast
  rw [primeTwoOrdinateProbe, primeTwoOrdinateProfile, primeTwoLandauKernel, hM]
  linear_combination (-finitePhaseKernel 0 T (u - Real.log 2) / (T : ℂ)) * hcast

/-- A uniform quantitative asymptotic for the prime-two ordinate probe,
including frequencies that converge to `log 2` as the height grows. -/
theorem eventually_primeTwoOrdinateProbe_profile_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      Real.log 2 / 2 ≤ u → u ≤ Real.log 2 →
      ‖primeTwoOrdinateProbe T u - primeTwoOrdinateProfile T u‖ ≤
        C * (horizontalLogRate T + (Real.log (T + 3)) ^ 2 / T) := by
  obtain ⟨A, hA, hLandau⟩ := exists_uniform_primeTwo_landau_bound
  obtain ⟨B, hEnergy⟩ := horizontalEnergy_div_height_isBigO_loglog_sq_div_log.bound
  let a := Real.log 2
  let W := 2 * Real.pi * Real.exp (a / 2) / a
  let D := a^2 * Real.exp (a / 2) * (|B| + 1)
  have ha : 0 < a := log_two_pos
  have hW : 0 < W := by dsimp [W]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨W * (D + A), by positivity, ?_⟩
  filter_upwards [hEnergy, eventually_ge_atTop (9 : ℝ)] with T hBnd hT
  intro u hlo hhi
  have hTp : 0 < T := by linarith
  have hU : 0 < u := by linarith
  have hE : 0 ≤ horizontalEnergy T / T := div_nonneg (horizontalEnergy_nonneg T) hTp.le
  have hr : 0 ≤ horizontalLogRate T := by
    unfold horizontalLogRate
    exact div_nonneg (sq_nonneg _) (Real.log_pos (by linarith : 1 < T)).le
  change ‖horizontalEnergy T / T‖ ≤ B * ‖horizontalLogRate T‖ at hBnd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hE, abs_of_nonneg hr] at hBnd
  have hBnd' := hBnd.trans (mul_le_mul_of_nonneg_right
    (show B ≤ |B| + 1 by linarith [le_abs_self B]) hr)
  have h_exp : Real.exp (u / 2) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
  have hScale : ‖((-(2 * Real.pi * Real.exp (u / 2)) / Real.log 2 : ℝ) : ℂ)‖ ≤ W := by
    rw [neg_div, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    dsimp [W]
    gcongr
  have hTrans : ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
      D * horizontalLogRate T := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp]
    calc
      _ ≤ (u^2 * Real.exp (|u| / 2) * horizontalEnergy T) / T :=
        div_le_div_of_nonneg_right (ordinate_landau_error T u) hTp.le
      _ = u^2 * Real.exp (u / 2) * (horizontalEnergy T / T) := by
        rw [abs_of_pos hU]; ring
      _ ≤ a^2 * Real.exp (a / 2) * ((|B| + 1) * horizontalLogRate T) := by
        gcongr
      _ = _ := by dsimp [D]; ring
  have hCont : ‖(landauSum T u + primeTwoLandauKernel 0 T u) / (T : ℂ)‖ ≤
      A * ((Real.log (T + 3)) ^ 2 / T) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hLandau T u hT hlo hhi) hTp.le
  rw [primeTwoOrdinateProbe_sub_profile, norm_mul]
  calc
    _ ≤ W * (D * horizontalLogRate T + A * ((Real.log (T + 3))^2 / T)) := by
      apply mul_le_mul hScale ((norm_add_le _ _).trans (add_le_add hTrans hCont))
        (norm_nonneg _) hW.le
    _ ≤ _ := by
      have hc : 0 ≤ (Real.log (T + 3))^2 / T := by positivity
      have hd := mul_nonneg hD.le hc
      have hb := mul_nonneg hA.le hr
      have hbudget : D * horizontalLogRate T + A * (Real.log (T + 3)^2 / T) ≤
          (D + A) * (horizontalLogRate T + Real.log (T + 3)^2 / T) := by
        nlinarith only [hd, hb]
      calc
        _ ≤ W * ((D + A) * (horizontalLogRate T + Real.log (T + 3)^2 / T)) :=
          mul_le_mul_of_nonneg_left hbudget hW.le
        _ = _ := by ring

/-- For any requested accuracy one height threshold works on the whole band. -/
theorem eventually_primeTwoOrdinateProbe_profile_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.log 2 / 2 ≤ u → u ≤ Real.log 2 →
      ‖primeTwoOrdinateProbe T u - primeTwoOrdinateProfile T u‖ < ε := by
  obtain ⟨C, _, hC⟩ := eventually_primeTwoOrdinateProbe_profile_bound
  have h := (horizontalLogRate_tendsto_zero.add
    (shifted_log_pow_div_self_tendsto_zero 2)).const_mul C
  simp only [add_zero, mul_zero] at h
  filter_upwards [hC, h.eventually_lt_const hε] with T hT hsmall
  exact fun u hlo hhi => (hT u hlo hhi).trans_lt hsmall

theorem primeTwoOrdinateProfile_resonant {T : ℝ} (hT : 0 < T) :
    primeTwoOrdinateProfile T (Real.log 2) = 1 := by
  rw [primeTwoOrdinateProfile, sub_self, finitePhaseKernel_zero, sub_zero,
    show (2:ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hn : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  norm_num [hn]

/-- Separation from the prime frequency bounds the entire moving main term. -/
theorem norm_primeTwoOrdinateProfile_le {T u : ℝ} (hT : 0 < T) (hu : u < Real.log 2) :
    ‖primeTwoOrdinateProfile T u‖ ≤ 2 / ((Real.log 2 - u) * T) := by
  have hcoef : Real.exp (2*u)/4 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), one_mul,
      show (4:ℝ) = Real.exp (2*Real.log 2) by
        rw [show (2:ℝ)*Real.log 2 = Real.log 2 + Real.log 2 by ring,
          Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := norm_finitePhaseKernel_le (sub_ne_zero.mpr hu.ne) 0 T
  rw [abs_of_neg (sub_neg.mpr hu), neg_sub] at h
  rw [primeTwoOrdinateProfile, norm_mul, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (2*u)/4), abs_of_pos hT]
  calc
    _ ≤ 1 * ((2 / (Real.log 2 - u)) / T) :=
      mul_le_mul hcoef (div_le_div_of_nonneg_right h hT.le) (by positivity) (by norm_num)
    _ = _ := by rw [one_mul, div_div]

private theorem finitePhaseKernel_div_height {x T : ℝ} (hT : 0 < T) :
    finitePhaseKernel 0 T (x / T) / (T : ℂ) = finitePhaseKernel 0 1 x := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  by_cases hx : x = 0
  · simp [hx, finitePhaseKernel_zero, hTc]
  · have hphase : (((x / T : ℝ) : ℂ) * Complex.I) * (T : ℂ) = (x : ℂ) * Complex.I := by
      push_cast
      field_simp
    simp only [finitePhaseKernel, if_neg hx, if_neg (div_ne_zero hx hT.ne'), hphase,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, Complex.exp_zero]
    rw [div_div, hphase]

/-- The order-`1/T` transition at the prime-two resonance is the exact
unit-interval oscillatory kernel. -/
theorem tendsto_primeTwoOrdinateProbe_scaled {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun T : ℝ => primeTwoOrdinateProbe T (Real.log 2 - x / T)) atTop
      (𝓝 (finitePhaseKernel 0 1 (-x))) := by
  have hsmall : Tendsto (fun T : ℝ => x / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul x
  have hlim : Tendsto (fun T : ℝ => Real.log 2 - x / T) atTop (𝓝 (Real.log 2)) := by
    simpa only [sub_zero] using hsmall.const_sub (Real.log 2)
  have hlow : Real.log 2 / 2 < Real.log 2 := by linarith [log_two_pos]
  have herror : Tendsto (fun T : ℝ =>
      primeTwoOrdinateProbe T (Real.log 2 - x / T) -
        primeTwoOrdinateProfile T (Real.log 2 - x / T)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [eventually_primeTwoOrdinateProbe_profile_close hε,
      hlim.eventually (Ici_mem_nhds hlow), eventually_gt_atTop (0 : ℝ)] with T hT hlowT hpos
    simpa only [dist_zero_right] using hT _ hlowT
      (sub_le_self _ (div_nonneg hx hpos.le))
  have hcont : Continuous (fun u : ℝ => ((Real.exp (2 * u) / 4 : ℝ) : ℂ)) := by fun_prop
  have hAmp := (hcont.continuousAt.tendsto.comp hlim).mul_const (finitePhaseKernel 0 1 (-x))
  have hE : Real.exp (2 * Real.log 2) / 4 = 1 := by
    rw [show (2:ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  simp only [hE, Complex.ofReal_one, one_mul] at hAmp
  have hprof : Tendsto (fun T : ℝ => primeTwoOrdinateProfile T (Real.log 2 - x / T)) atTop
      (𝓝 (finitePhaseKernel 0 1 (-x))) := by
    apply hAmp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Function.comp_apply, primeTwoOrdinateProfile,
      show Real.log 2 - x / T - Real.log 2 = -x / T by ring, finitePhaseKernel_div_height hT]
  simpa only [zero_add, sub_add_cancel] using herror.add hprof

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_primeTwoOrdinateProbe_profile_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_primeTwoOrdinateProbe_profile_bound

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_primeTwoOrdinateProbe_scaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_primeTwoOrdinateProbe_scaled

end RiemannResearch.Analysis.ActualZeroOrdinate
