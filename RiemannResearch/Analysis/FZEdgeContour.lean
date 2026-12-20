import RiemannResearch.Analysis.FZEdgeHeight
import RiemannResearch.Analysis.FZEdgeEuler
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.AveragedLandauTop
import RiemannResearch.Analysis.SmoothHorizontalTransfer
import RiemannResearch.Analysis.AveragedLandauRectangle
import RiemannResearch.Analysis.SmoothEulerTransfer
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic

/-!
# The smoothed power on a band ending at log T plus a constant

The lower average has scale dT and the upper average starts at T.
Use the same additive width dT at both ends. The bottom contour terms
cancel before either average is estimated.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

def trimmedWave (T H u : ℝ) :=
  heightAverage T (slope T H) (fun t => ordinateSum t u) -
  heightAverage H (slope H H) (fun t => ordinateSum t u)

def topMean (X H A u : ℝ) :=
  heightAverage X (slope X H) (fun t => leftLandauLine A t u + centeredTop u t)

theorem trimmedWave_cont (T H : ℝ) (h : 0 < H) (h' : H ≤ T) :
    Continuous (trimmedWave T H) := by
  have hc (X : ℝ) (hx : 0 < X) :
      Continuous (fun u => heightAverage X (slope X H) (fun t => ordinateSum t u)) := by
    unfold ordinateSum
    simp_rw [fun u => (average_cutoff hx (slope_cont X H) (fun ρ => phase u ρ.im)).1]
    unfold sum ZeroOrdinate.phase
    fun_prop
  exact (hc T (h.trans_le h')).sub (hc H h)

private theorem slopeEuler_sub {T H A u : ℝ} (hh : 0 < H) (hh' : H ≤ T)
    (ha : 0 < A) (ha' : A ≤ H) (hu : 0 < u) :
    smoothEulerSide u (edgeKernel T H A) =
      smoothEulerSide u (averagedKernel T A (slope T H)) -
      smoothEulerSide u (averagedKernel H A (slope H H)) := by
  have hs (X : ℝ) (hx : H ≤ X) : Summable (fun n : ℕ =>
      (edgeCoeff (1+1/u) n:ℂ) * averagedKernel X A (slope X H) (u-Real.log n)) := by
    have hc : 1 < 1+1/u := lt_add_of_pos_right _ (by positivity)
    apply ((summable_edgeCoeff hc).mul_right (2*X)).of_norm_bounded
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeCoeff_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (slopeKernel_bound hh hx ha (ha'.trans hx) _)
      (edgeCoeff_nonneg _ _)
  simp only [smoothEulerSide,edgeKernel,mul_sub]
  rw [(hs T hh').tsum_sub (hs H le_rfl),mul_sub]

/-- Exact signed cancellation for the actual unmarked Fourier sum. -/
theorem trimmedWave_contour (hRH : RiemannHypothesis) {T H A u : ℝ}
    (hh : 0 < H) (hh' : H ≤ T) (ha : 0 < A) (ha' : A ≤ H) (hu : 0 < u)
    (hg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A) :
    trimmedWave T H u = smoothEulerSide u (edgeKernel T H A) -
      (topMean T H A u - topMean H H A u) := by
  have he (X : ℝ) (hx : H ≤ X) :
      heightAverage X (slope X H) (fun t => ordinateSum t u) =
      smoothEulerSide u (averagedKernel X A (slope X H)) +
      (landauSum A u + centeredTop u A) - topMean X H A u := by
    have hx' := hh.trans_le hx
    have hb (t : ℝ) (ht : t ∈ Icc X (2*X)) : |slope X H t| ≤ (2*X/H)/X :=
      (slope_bound hh ht.1).trans_eq (by field_simp)
    rw [show (fun t => ordinateSum t u) = (fun t => landauSum t u) by
      funext t; exact (landau_ordinate_RH hRH t u).symm,
      averaged_rectangle_mass hx' ha (ha'.trans hx) hg hu (slope_cont _ _)
        (by positivity : 0 < 2*X/H) hb,slope_mass hh hx,one_mul]
    rfl
  rw [trimmedWave,he _ hh',he _ le_rfl,slopeEuler_sub hh hh' ha ha' hu]
  ring

private theorem square_three (x y z : ℂ) :
    ‖x - (y - z)‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := (norm_sub_le x (y-z)).trans (add_le_add (le_refl _) (norm_sub_le y z))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  linarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

theorem trimmedWave_bound (hRH : RiemannHypothesis) {d K : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ l r u : ℝ, Real.log T / 2 ≤ u →
      Real.exp u ≤ K * T → Real.log T * l + 1 < u → u + 1 ≤ Real.log T * r →
      2 * u * (1 + 2 * u) ≤ T → ‖trimmedWave T (d * T) u‖ ^ 2 ≤
        C * (T ^ 2 * edgeProfile T l r u + T) := by
  obtain ⟨_,_,R,hR⟩ := WeilEF.good_heights_full_landau_strip
  obtain ⟨ha,_,hgood⟩ := hR 1
  norm_num at ha
  have hA : 0 < R 1 := by linarith
  have hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ R 1 := fun ρ hρ h =>
    (hgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])).1 hρ.1
  obtain ⟨B,hB,hb⟩ := averaged_left_top (by positivity : 0 < 2/d) ha three_quarter_linear
  obtain ⟨C,hC,hc⟩ := edgeEuler_bound (by positivity : 0 < 32/d) hk
  have hk' := zero_lt_one.trans_le hk
  refine ⟨3*(C+2*B^2*K),by positivity,?_⟩
  have hdT := tendsto_id.const_mul_atTop hd
  filter_upwards [hb,hdT.eventually hb,hdT.eventually (eventually_ge_atTop (R 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_gt_atTop (1:ℝ)]
    with T ht hdt ha' hL hT
  have hp := zero_lt_one.trans hT
  have hh := mul_pos hd hp
  have hh' := mul_le_of_le_one_left hp.le hd'
  intro l r u hu hK hl hr hm
  have hu' : 1 ≤ u := by linarith
  have he := hc hT hu' hK hl hr hm _ (edgeKernel_bound hd hd' hA ha' hp)
  have htop (X : ℝ) (hx : d*T ≤ X) (hx' : X ≤ T)
      (h : ∀ v : ℝ, Real.log X / 2 ≤ v → ∀ g : ℝ → ℝ,
        (∀ t ∈ Icc X (2*X), |g t| ≤ (2/d)/X) →
        ‖heightAverage X g (fun t => leftLandauLine (R 1) t v + centeredTop v t)‖ ≤
          B * Real.exp (v/2)) :
      ‖topMean X (d*T) (R 1) u‖^2 ≤ B^2*(K*T) := by
    have hx₀ := hh.trans_le hx
    have hv : Real.log X / 2 ≤ u := by linarith [Real.log_le_log hx₀ hx']
    have hs (t : ℝ) (hy : t ∈ Icc X (2*X)) : |slope X (d*T) t| ≤ 2/d/X := by
      refine (slope_bound hh hy.1).trans ?_
      exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
        (mul_pos hd hx₀) (mul_le_mul_of_nonneg_left hx' hd.le)).trans_eq (by ring)
    apply (pow_le_pow_left₀ (norm_nonneg _) (h u hv _ hs) 2).trans
    rw [mul_pow,show Real.exp (u/2)^2 = Real.exp u by rw [sq,← Real.exp_add,add_halves]]
    exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
  rw [trimmedWave_contour hRH hh hh' hA ha' (by linarith) hga]
  apply (square_three _ _ _).trans
  linarith only [he,htop T hh' le_rfl ht,htop (d*T) le_rfl hh' hdt,
    show 0 ≤ B^2*K*T^2*edgeProfile T l r u from
      mul_nonneg (by positivity) (profile_nonneg _ _ _ _)]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trimmedWave_contour' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trimmedWave_contour

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trimmedWave_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trimmedWave_bound

end RiemannResearch.Analysis.AnnularPairs
