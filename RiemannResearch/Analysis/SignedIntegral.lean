import RiemannResearch.Analysis.GammaAverage
import RiemannResearch.Analysis.SignedSharp
import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Real ordinate integrals on the selected stationary scale

This is the signed contour and height-averaging argument for the two
stationary measurements. The unnormalized ordinate sum is integrated
before taking absolute values. RH is used in the transfer from the
centered sum to the ordinate sum.
-/

noncomputable section
open Filter Finset MeasureTheory Zeta23
namespace RiemannResearch.Analysis.SelectedRecovery
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer GrowingStationary SignedSharp

/-- The logarithmic gap controls both the inverse cost and the height condition
in the real gamma integral. -/
private theorem log_gap_cost {n m X U : ℝ}
    (hm : 0 < m) (hd : 1 ≤ n - m) (hn : n ≤ 2 * X)
    (hU : 10 ≤ U) (hlarge : 2 * X * Real.log U ≤ U) :
    Real.log U ≤ U * Real.log (n / m) ∧
      18 * U / Real.log (n / m) ≤ 36 * U * (X / (n - m)) := by
  have hn0 : 0 < n := by linarith
  have hx : 0 < X := by linarith
  have hU0 : 0 < U := by linarith
  have hgap : 0 < n - m := by linarith
  have hlog : (n - m) / n ≤ Real.log (n / m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hn0)
    rw [Real.log_div hm.ne' hn0.ne'] at h
    rw [Real.log_div hn0.ne' hm.ne', sub_div, div_self hn0.ne']
    linarith
  constructor
  · have he : 1 / (2 * X) ≤ (n - m) / n :=
      (one_div_le_one_div_of_le hn0 hn).trans (div_le_div_of_nonneg_right hd hn0.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.trans hlog) hU0.le)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < 2 * X)]
    linarith only [hlarge]
  · calc
      _ ≤ 18 * U / ((n - m) / n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
      _ = (18 * U / (n - m)) * n := by field_simp <;> ring
      _ ≤ (18 * U / (n - m)) * (2 * X) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring

/-- Integrate the residual of the signed formula separately. -/
private theorem real_residual {U u R : ℝ} (hU : 10 ≤ U)
    (hi : IntervalIntegrable (fun T => (ordinateSum T u).re) volume U (2 * U))
    (hu : 0 < u) (huU : Real.log U ≤ U * u)
    (hb : ∀ T ∈ Set.Ioc U (2 * U), ‖ordinateSum T u - gammaTerm T u‖ ≤ R) :
    |∫ T in U..2 * U, (ordinateSum T u).re| ≤ R * U + 18 * U / u := by
  have hg := gamma_interval hU u
  have hle : U ≤ 2 * U := by linarith
  let F := fun T => (ordinateSum T u).re
  let G := fun T => (gammaTerm T u).re
  change IntervalIntegrable F volume U (2 * U) at hi
  change IntervalIntegrable G volume U (2 * U) at hg
  have hres : ‖∫ T in U..2 * U, F T - G T‖ ≤ ∫ _T in U..2 * U, R := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ intervalIntegrable_const
    filter_upwards with T ht
    rw [Real.norm_eq_abs]
    simpa only [F, G, Complex.sub_re] using
      (Complex.abs_re_le_norm _).trans (hb T ht)
  rw [intervalIntegral.integral_sub hi hg, Real.norm_eq_abs,
    intervalIntegral.integral_const, smul_eq_mul, show 2 * U - U = U by ring,
    mul_comm U R] at hres
  have h := abs_add_le ((∫ T in U..2 * U, F T) - (∫ T in U..2 * U, G T))
    (∫ T in U..2 * U, G T)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add hres (gamma_average hU hu huU))

set_option maxHeartbeats 600000 in
-- This comparison simultaneously retains the ordinary logarithmic gap and the corner gap.
private theorem ordered_integral (rh : RiemannHypothesis) {C : ℝ} (hc : 0 < C)
    (hs : ∀ T x : ℝ, 10 ≤ T → 1 < x → x < 2 →
      ‖landauSum T (Real.log x) - gammaTerm T (Real.log x)‖ ≤
        C * (Real.log (T + 3) + 1 / (2 - x)))
    {X n m : ℕ} {U : ℝ} (hU : 10 ≤ U) (hN : 0 < Ncount 0 U)
    (hlarge : 2 * (X : ℝ) * Real.log U ≤ U)
    (hn : n ∈ block X) (hm : m ∈ block X) (hmn : m < n) :
    |∫ T in U..2 * U, (ordinateSum T (Real.log n - Real.log m)).re| ≤
      (2 * C + 36) * U * (Real.log U + X / |(n : ℝ) - m| + X / corner n m) := by
  have hn' := mem_Ioc.mp hn
  have hm' := mem_Ioc.mp hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn'.2
  have hm2 : (m : ℝ) ≤ 2 * X := by exact_mod_cast hm'.2
  have hd1 : 1 ≤ (n : ℝ) - m := by
    have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    linarith
  have hgap : 0 < (n : ℝ) - m := by linarith
  have hnm : (n : ℝ) < 2 * m := by exact_mod_cast (show n < 2 * m by omega)
  have hr : 0 < 2 * (m : ℝ) - n := sub_pos.mpr hnm
  have h1 : (1 : ℝ) < n / (m : ℝ) := (lt_div_iff₀ hm0).mpr (by linarith)
  have h2 : (n : ℝ) / m < 2 := (div_lt_iff₀ hm0).mpr hnm
  have hu := Real.log_pos h1
  have he : Real.log ((n : ℝ) / m) = Real.log n - Real.log m :=
    Real.log_div hn0.ne' hm0.ne'
  obtain ⟨huU, hgamma⟩ := log_gap_cost hm0 hd1 hn2 hU hlarge
  have hU0 : 0 < U := by linarith
  have hi : IntervalIntegrable
      (fun T => (ordinateSum T (Real.log ((n : ℝ) / m))).re) volume U (2 * U) := by
    simpa only [he, off, if_neg hmn.ne'] using off_integrable hU0.le hN n m
  have hcorner : 1 / (2 - (n : ℝ) / m) ≤ 2 * ((X : ℝ) / (2 * (m : ℝ) - n)) := by
    calc
      _ = (m : ℝ) / (2 * (m : ℝ) - n) := by
        rw [show 2 - (n : ℝ) / m = (2 * (m : ℝ) - n) / m by field_simp]
        field_simp
      _ ≤ (2 * (X : ℝ)) / (2 * (m : ℝ) - n) := div_le_div_of_nonneg_right hm2 hr.le
      _ = _ := by ring
  let R := C * (2 * Real.log U + 2 * ((X : ℝ) / (2 * (m : ℝ) - n)))
  have hb (T : ℝ) (ht : T ∈ Set.Ioc U (2 * U)) :
      ‖ordinateSum T (Real.log ((n : ℝ) / m)) - gammaTerm T (Real.log ((n : ℝ) / m))‖ ≤ R := by
    have ht10 : 10 ≤ T := hU.trans ht.1.le
    have hl : Real.log (T + 3) ≤ 2 * Real.log U := by
      rw [two_mul, ← Real.log_mul hU0.ne' hU0.ne']
      exact Real.log_le_log (by linarith) (by nlinarith [ht.2])
    rw [ordinate_eq rh]
    exact (hs T _ ht10 h1 h2).trans
      (mul_le_mul_of_nonneg_left (add_le_add hl hcorner) hc.le)
  rw [← he, abs_of_pos hgap, corner, min_eq_right hmn.le, max_eq_left hmn.le]
  refine (real_residual hU hi hu huU hb).trans ?_
  have hl := Real.log_nonneg (show 1 ≤ U by linarith)
  have hp : 0 ≤ U * ((X : ℝ) / (2 * (m : ℝ) - n)) := by positivity
  have hq : 0 ≤ C * U * ((X : ℝ) / ((n : ℝ) - m)) := by positivity
  unfold R
  linarith only [hgamma, hp, hq, mul_nonneg hU0.le hl]

/-- The same signed integral budget applies to both orderings and all
sufficiently large blocks at every admissible starting height. -/
theorem integral_bound (rh : RiemannHypothesis) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound A X U := by
  obtain ⟨C, hc, hs⟩ := signed_landau
  refine ⟨2 * C + 36, by linarith, ?_⟩
  have hn0 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually eventually_count_pos
  filter_upwards [SharpStationary.big_scale, hn0] with X hX hN
  intro U hU n hn m hm hne
  obtain ⟨h10, hxu, hl⟩ := hX U hU
  have hp : 0 < Ncount 0 U := hN.trans_le (Ncount_mono le_rfl hxu)
  rcases lt_or_gt_of_ne hne with h|h
  · have hf (T : ℝ) : (ordinateSum T (Real.log n - Real.log m)).re =
        (ordinateSum T (Real.log m - Real.log n)).re := by
      rw [← neg_sub (Real.log m) (Real.log n), ordinateSum_neg] <;> rfl
    have hfun : (fun T => (ordinateSum T (Real.log n - Real.log m)).re) =
        (fun T => (ordinateSum T (Real.log m - Real.log n)).re) := funext hf
    rw [hfun, abs_sub_comm (n : ℝ) (m : ℝ),
      show corner n m = corner m n by unfold corner; rw [min_comm n m, max_comm n m]]
    exact ordered_integral rh hc hs h10 hp hl hm hn h
  · exact ordered_integral rh hc hs h10 hp hl hn hm h

/-- info: 'RiemannResearch.Analysis.SelectedRecovery.integral_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_bound

end RiemannResearch.Analysis.SelectedRecovery
