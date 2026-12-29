import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.GramPoissonWindow
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.StirlingVert
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unit vertical shift of a bounded holomorphic height test

This is the rectangular Cauchy-Goursat estimate used for the one-sided
completed zeta reading. Each vertical side costs at most one, independently
of the height and of the number of rational centers.
-/

noncomputable section
open Set Complex
namespace RiemannResearch.Analysis.UnitProbe

theorem shift_bound (T : ℝ) (hT : 0 < T) (F : ℂ → ℂ)
    (hd : ∀ z : ℂ, T ≤ z.re → -1 ≤ z.im → z.im ≤ 0 → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, T ≤ z.re → -1 ≤ z.im → z.im ≤ 0 → ‖F z‖ ≤ 1) :
    ‖(∫ t : ℝ in T..2*T, F t) - (∫ t : ℝ in T..2*T, F ((t : ℂ) - Complex.I))‖ ≤ 2 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    F (T : ℂ) (((2*T : ℝ) : ℂ) - I) (by
      intro z hz
      have hy : z.im ∈ uIcc (T : ℂ).im (((2*T : ℝ) : ℂ) - I).im := hz.2
      simp only [ofReal_im, sub_im, I_im, zero_sub, uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)]
        at hy
      have hx : z.re ∈ uIcc (T : ℂ).re (((2*T : ℝ) : ℂ) - I).re := hz.1
      simp only [ofReal_re,sub_re,I_re,sub_zero,uIcc_of_le (show T ≤ 2*T by linarith)] at hx
      exact (hd z hx.1 hy.1 hy.2).differentiableWithinAt)
  simp only [ofReal_im, ofReal_re, sub_im, sub_re, I_re, I_im, zero_sub, sub_zero,
    ofReal_zero, ofReal_neg, ofReal_one, zero_mul, add_zero, neg_one_mul,
    ← sub_eq_add_neg] at h
  have edge (x : ℝ) (hx : T ≤ x) :
      ‖I • (∫ y : ℝ in (0:ℝ)..-1, F ((x : ℂ) + y * I))‖ ≤ 1 := by
    rw [norm_smul, norm_I, one_mul]
    have hb' : ∀ y ∈ uIoc (0:ℝ) (-1), ‖F ((x : ℂ) + y * I)‖ ≤ 1 := by
      intro y hy
      rw [uIoc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at hy
      apply hb
      · simpa using hx
      · simpa using hy.1.le
      · simpa using hy.2
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb'
  rw [eq_sub_of_add_eq (sub_eq_zero.mp h)]
  exact (norm_sub_le _ _).trans
    ((add_le_add (edge T le_rfl) (edge (2*T) (by linarith))).trans (by norm_num))

end RiemannResearch.Analysis.UnitProbe

/-!
# The right edge of the unit-probe contour

The ordinates range over an entire dyadic interval. On the shifted line the
Euler quotient is bounded absolutely and the archimedean derivative supplies
the logarithmic main term. The estimate uses no zero-distribution hypothesis.
-/

noncomputable section
open Filter Set Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open MontgomeryPositiveGap

private theorem edge_log {T : ℝ} {w : ℂ} (hT : 2 ≤ T)
    (hre : 0 < w.re) (hre' : w.re ≤ 2) (hi : T / 2 ≤ w.im) (hi' : w.im ≤ 2 * T) :
    ‖Complex.log w - (Real.log T : ℂ)‖ ≤ 7 := by
  have ht : 0 < T := by linarith
  have hp : T / 2 ≤ ‖w‖ := hi.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  have hq : ‖w‖ ≤ 3 * T := by
    apply (Complex.norm_le_abs_re_add_abs_im w).trans
    rw [abs_of_pos hre, abs_of_pos (show 0 < w.im by linarith)]
    linarith
  have hw : 0 < ‖w‖ := by linarith
  have hh : |Real.log ‖w‖ - Real.log T| ≤ 3 := by
    rw [abs_le]
    constructor
    · have h := Real.log_le_sub_one_of_pos (div_pos ht hw)
      rw [Real.log_div ht.ne' hw.ne'] at h
      linarith [(div_le_iff₀ hw).mpr (show T ≤ 2 * ‖w‖ by linarith)]
    · rw [← Real.log_div hw.ne' ht.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hw ht), (div_le_iff₀ ht).mpr hq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  linarith [Complex.abs_arg_le_pi w, Real.pi_lt_four]

private theorem edge_digamma {T : ℝ} {w : ℂ} (hT : 2 ≤ T)
    (hre : 0 < w.re) (hre' : w.re ≤ 2) (hi : T / 2 ≤ w.im) (hi' : w.im ≤ 2 * T) :
    ‖Complex.digamma w - (Real.log T : ℂ)‖ ≤ 11 := by
  have him : 1 ≤ w.im := by linarith
  have hw : 1 ≤ ‖w‖ := him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  have hst := StirlingVert.digamma_stirling (w := w) hre
    (show 1 / 2 ≤ |w.im| by linarith [le_abs_self w.im])
  have h₁ : 3 / w.im ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos (show 0 < w.im by linarith))]
    nlinarith
  have h₂ : ‖(1 / 2 : ℂ) / w‖ ≤ 1 := by
    rw [norm_div, norm_div, norm_one, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith
  calc
    _ = ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
        (Complex.log w - (Real.log T : ℂ))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 11 := by linarith [edge_log hT hre hre' hi hi']

private theorem edge_inv {s : ℂ} (hs : 1 ≤ s.im) : ‖1 / s‖ ≤ 1 := by
  have hb : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_im_le_norm s))
  rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
  linarith

private theorem edge_bounded : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ s : ℂ,
    3 / 2 ≤ s.re → s.re ≤ 3 → T ≤ s.im → s.im ≤ 3 * T →
    ‖logDeriv xi s - (Real.log T : ℂ) / 2‖ ≤ C := by
  obtain ⟨M, _, hm⟩ := norm_logDeriv_zeta_le_far
  refine ⟨‖-(Real.log Real.pi : ℂ) / 2‖ + 8 + M, ?_⟩
  intro T hT s h₁ h₂ hi hi'
  have hp : 0 < s.re := by linarith
  have hs : s ≠ 1 := by intro h; rw [h, Complex.one_re] at h₁; norm_num at h₁
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hd : ‖(1 / 2 : ℂ) * (Complex.digamma (s / 2) - (Real.log T : ℂ))‖ ≤ 6 := by
    have hh : ‖Complex.digamma (s / 2) - (Real.log T : ℂ)‖ ≤ 11 := by
      apply edge_digamma hT <;> simp only [Complex.div_ofNat_re, Complex.div_ofNat_im] <;> linarith
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have hu := edge_inv (s := s) (by linarith)
  have hv := edge_inv (s := s - 1) (by rw [Complex.sub_im, Complex.one_im]; linarith)
  rw [logDeriv_xi_eq hp hs hz, Lfn_eq_digamma hp]
  calc
    _ = ‖-(Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * (Complex.digamma (s / 2) - (Real.log T : ℂ)) +
        1 / s + 1 / (s - 1) + logDeriv riemannZeta s‖ := by congr 1; ring
    _ ≤ (‖-(Real.log Real.pi : ℂ) / 2‖ + 6 + 1 + 1 + M) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add le_rfl hd)) hu)) hv)) (hm s h₁))
    _ = _ := by ring

/-- Uniform normalized complex logarithmic derivative on the translated edge. -/
theorem right_edge (q : Center) : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ u ∈ Set.Icc T (2 * T), ‖logDeriv xi (XiOverlap.point (1 / unfoldingScale T + 1)
      (u + loc q / unfoldingScale T)) / (Real.log T : ℂ) - (1 / 2 : ℂ)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := edge_bounded
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 : ℝ), GramPoisson.scale_up.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (C / ε)] with T hT hL hlog
  intro u hu
  have hL' : 0 < unfoldingScale T := by linarith
  have ht := Real.log_pos (show 1 < T by linarith)
  have hq : 0 < loc q := by unfold loc; exact_mod_cast q.property.1
  have hq' : loc q < 1 := by unfold loc; exact_mod_cast q.property.2
  have ha : 1 / unfoldingScale T ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  have hb : loc q / unfoldingScale T ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
  have hc := div_pos hq hL'
  have hd := div_pos one_pos hL'
  let s := XiOverlap.point (1 / unfoldingScale T + 1) (u + loc q / unfoldingScale T)
  have h : ‖logDeriv xi s - (Real.log T : ℂ) / 2‖ ≤ C := by
    apply hC T hT
    all_goals
      simp only [s, XiOverlap.point, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.add_im, Complex.mul_im, mul_zero, sub_zero, mul_one,
        add_zero, zero_add]
      linarith [hu.1, hu.2]
  change ‖logDeriv xi s / (Real.log T : ℂ) - 1 / 2‖ ≤ ε
  have hn : (Real.log T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show logDeriv xi s / (Real.log T : ℂ) - 1 / 2 =
    (logDeriv xi s - (Real.log T : ℂ) / 2) / (Real.log T : ℂ) by field_simp]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
  exact h.trans ((div_le_iff₀ hε).mp hlog |>.trans_eq (mul_comm _ _))

end RiemannResearch.Analysis.UnitProbe
