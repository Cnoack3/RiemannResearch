import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.FixedAbscissaSelberg
import RiemannResearch.Analysis.MangoldtLogWindows
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.Analysis.AveragedLandauRectangle
import RiemannResearch.Analysis.AveragedLandauTop
import RiemannResearch.Analysis.SmoothHeightKernel
import RiemannResearch.Analysis.SmoothEulerTransfer
import RiemannResearch.Analysis.SharpHorizontalTransfer
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Signed smooth dyadic transfer
Source: user-provided argument, RH/SignedHorizontalTransferSlopeTwo.md (3), (4).
Use the stronger, uncapped smoothEulerSide_bound behind smoothEulerSide_extended_band.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- The high-frequency estimate uses only the fixed-abscissa linear count.
It has no near-line density premise and no upper frequency cutoff. -/
theorem smooth_landau_high {M : ℝ} (hM : 0 < M)
    (hDensity : ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      rightInclusiveCount X (3/4) ≤ B*X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ → ℝ, SmoothHeight T M g →
      ∀ u : ℝ, 2*Real.log T ≤ |u| →
        ‖heightAverage T g (fun t => landauSum t u)‖ ≤ K * Real.exp (|u|/2) := by
  obtain ⟨_,_,R,hR⟩ := WeilEF.good_heights_full_landau_strip
  obtain ⟨ha,_,hgood⟩ := hR 1
  norm_num at ha
  have hA : 0 < R 1 := by linarith
  have hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ R 1 := fun ρ hρ h =>
    (hgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])).1 hρ.1
  obtain ⟨B,hB,hb⟩ := averaged_left_top hM ha hDensity
  obtain ⟨C,hC,hc⟩ := smoothEulerSide_bound (show 0 < 8*M by positivity)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop (R 1),eventually_gt_atTop (1:ℝ)] with T ht he hAT hT
  intro g hg u hu
  have hp := zero_lt_one.trans hT
  have hu0 : 0 < |u| := lt_of_lt_of_le (by have := Real.log_pos hT; positivity) hu
  have hn : ‖heightAverage T g (fun t => landauSum t u)‖ =
      ‖heightAverage T g (fun t => landauSum t |u|)‖ := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    have eq : heightAverage T g (fun t => landauSum t (-u)) =
        star (heightAverage T g (fun t => landauSum t u)) := by
      unfold heightAverage
      rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2*T),
        intervalIntegral.integral_of_le (by linarith : T ≤ 2*T),Complex.star_def,← integral_conj]
      simp only [landauSum_neg, Complex.star_def,map_mul,Complex.conj_ofReal]
    rw [eq,norm_star]
  rw [hn,averaged_rectangle hp hA hAT hga hu0 hg.cont hM hg.size hg.mass,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he _ hu _ (averagedKernel_bound hp hM hA hAT hg))
    (ht _ (by linarith [Real.log_pos hT] : Real.log T / 2 ≤ |u|) g hg.size))

/-- Actual signed ordinate minus centered Landau comparison. Both endpoints,
the zero mode and all analytic copies are included. -/
theorem smooth_signed_transfer {a M : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a)
    (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ → ℝ, SmoothHeight T M g →
      ∀ u : ℝ, |u| ≤ 2*Real.log T + 2*Real.log (Real.log T) →
        ‖heightAverage T g (fun t => ordinateSum t u) -
          heightAverage T g (fun t => landauSum t u)‖ / T ≤ K*u^2/Real.log T := by
  obtain ⟨D,hD',hd⟩ := signed_transfer_two_log ha hD
  obtain ⟨H,hH⟩ := eventually_atTop.1 hd
  obtain ⟨A,hA,hn⟩ := exists_count_le_height_log
  obtain ⟨B,hB,hb⟩ := smooth_landau_high hM
    (hD.fixed_abscissa_linear ha (by norm_num : (1/2:ℝ) < 3/4) (by norm_num))
  let K := 2*M*D + (4*M*A+B)
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (9:ℝ),hb] with T hT ht hz
  intro g hg u hu
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have ht2 : T ≤ 2*T := by linarith
  have hlen : |2*T-T| = T := by rw [abs_of_nonneg (by linarith)];ring
  by_cases h : |u| ≤ 2*Real.log T
  · have ho := (average_cutoff hp hg.cont (fun ρ => phase u ρ.im)).2
    have hj := (average_cutoff hp hg.cont (fun ρ => Complex.exp ((u:ℂ)*(ρ-1/2)))).2
    change IntervalIntegrable (fun t => (g t : ℂ)*ordinateSum t u) volume T (2*T) at ho
    change IntervalIntegrable (fun t => (g t : ℂ)*landauSum t u) volume T (2*T) at hj
    unfold heightAverage
    dsimp only
    rw [← intervalIntegral.integral_sub ho hj]
    apply (div_le_iff₀ hp).mpr
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*u^2/Real.log T) _).trans_eq
    · rw [hlen]
    · intro t ht'
      rw [uIoc_of_le ht2] at ht'
      have htp := hp.trans ht'.1
      have hlog := Real.log_le_log hp ht'.1.le
      have hh := (div_le_iff₀ htp).mp (hH t (hT.trans ht'.1.le) u (by linarith))
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul (hg.size t ⟨ht'.1.le,ht'.2⟩) hh (norm_nonneg _) (by positivity)).trans
      have h' := div_le_div_of_nonneg_left (by positivity : 0 ≤ D*u^2) hl hlog
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul h' ht'.2 htp.le (by positivity)) (by positivity : 0 ≤ M / T)
      refine hm.trans ?_
      calc
        _ = 2*M*D*u^2/Real.log T := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity : 0 ≤ 4*M*A+B)) (sq_nonneg _)) hl.le
  have hlow := le_of_not_ge h
  have ho : ‖heightAverage T g (fun t => ordinateSum t u)‖ ≤ 4*M*A*T*Real.log T := by
    unfold heightAverage
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4*M*A*Real.log T) _).trans_eq
    · rw [hlen]; ring
    · intro t ht'
      rw [uIoc_of_le ht2] at ht'
      have htp := hp.trans ht'.1
      have hlog : Real.log t ≤ 2*Real.log T := by
        rw [two_mul,← Real.log_mul hp.ne' hp.ne']
        exact Real.log_le_log htp (by nlinarith [ht'.2])
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have h₁ := (norm_ordinateSum_le_count t u).trans (hn t (ht.trans ht'.1.le))
      have h₂ := h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht'.2 hA.le) hlog
        (hl.le.trans (Real.log_le_log hp ht'.1.le)) (by positivity))
      exact (mul_le_mul (hg.size t ⟨ht'.1.le,ht'.2⟩) h₂ (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp;ring)
  have he : Real.exp (|u|/2) ≤ T * Real.log T := by
    apply (Real.exp_le_exp.mpr (by linarith : |u|/2 ≤ Real.log T + Real.log (Real.log T))).trans_eq
    rw [Real.exp_add,Real.exp_log hp,Real.exp_log hl]
  have hz' := (hz g hg u hlow).trans (mul_le_mul_of_nonneg_left he hB.le)
  have hw := ((norm_sub_le _ _).trans (add_le_add ho hz'))
  apply (div_le_div_of_nonneg_right hw hp.le).trans
  calc
    _ = (4*M*A+B)*Real.log T := by field_simp
    _ ≤ K*Real.log T := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl.le
    _ ≤ _ := by
      apply (le_div_iff₀ hl).mpr
      rw [mul_assoc,← sq]
      apply mul_le_mul_of_nonneg_left _ hk.le
      simpa only [sq_abs] using pow_le_pow_left₀ hl.le (by linarith : Real.log T ≤ |u|) 2

/-- Endpoint conditions for a fixed real test on [1,2]. Only values at
arguments up to 2 are sampled, and no positivity is required. -/
structure DyadicTest (ψ d e : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt ψ (d x) x
  second : ∀ x, HasDerivAt d (e x) x
  cont : Continuous e
  below : ∀ x, x ≤ 1 → ψ x = 0
  endValue : ψ 2 = 0
  startSlope : d 1 = 0
  endSlope : d 2 = 0

def dyadicDensity (T : ℝ) (d : ℝ → ℝ) (t : ℝ) := -d (t/T) / T

private theorem scaled_FTC {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e)
    {T : ℝ} (hp : 0 < T) (y : ℝ) :
    (∫ t in y..2*T, (dyadicDensity T d t : ℂ)) = (ψ (y/T) : ℂ) := by
  have hc : Continuous d := continuous_iff_continuousAt.2 (fun x => (h.second x).continuousAt)
  have hi : Continuous (dyadicDensity T d) :=
    (hc.comp (continuous_id.div_const T)).neg.div_const T
  have hd (t) : HasDerivAt (fun x : ℝ => -ψ (x/T)) (dyadicDensity T d t) t := by
    have hf := ((h.first (t/T)).comp t ((hasDerivAt_id' t).div_const T)).neg
    convert hf using 1
    <;> first | rfl | (dsimp [dyadicDensity];ring)
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  simp [mul_div_cancel_right₀ _ hp.ne',h.endValue]

theorem dyadicDensity_smooth {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, 0 < T → SmoothHeight T M (dyadicDensity T d) := by
  have hc : Continuous d := continuous_iff_continuousAt.2 (fun x => (h.second x).continuousAt)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2))
    (hc.abs.add h.cont.abs).continuousOn
  let M := |d z| + |e z| + 1
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro T hp
  have hbound (t : ℝ) (ht : t ∈ Icc T (2*T)) : |d (t/T)| ≤ M ∧ |e (t/T)| ≤ M := by
    have hm : |d (t/T)| + |e (t/T)| ≤ |d z| + |e z| :=
      hz (show t/T ∈ Icc (1:ℝ) 2 from
        ⟨(one_le_div hp).mpr ht.1,(div_le_iff₀ hp).mpr ht.2⟩)
    dsimp [M]
    constructor <;> linarith [abs_nonneg (d (t/T)),abs_nonneg (e (t/T))]
  refine ⟨(hc.comp (continuous_id.div_const T)).neg.div_const T,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [dyadicDensity,abs_div,abs_neg,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hbound t ht).1 hp.le
  · rw [scaled_FTC h hp,div_self hp.ne',h.below 1 le_rfl,Complex.ofReal_zero]
  · simp [dyadicDensity,div_self hp.ne',h.startSlope]
  · simp [dyadicDensity,mul_div_cancel_right₀ _ hp.ne',h.endSlope]
  · refine ⟨fun t => -e (t/T) / T^2,
      (h.cont.comp (continuous_id.div_const T)).neg.div_const _,?_,?_⟩
    · intro t
      have hf := ((h.second (t/T)).comp t ((hasDerivAt_id' t).div_const T)).neg.div_const T
      convert hf using 1
      <;> first | rfl | ring
    · intro t ht
      rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < T^2)]
      exact div_le_div_of_nonneg_right (hbound t ht).2 (sq_nonneg _)

theorem dyadic_cutoff_identity {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e)
    {T : ℝ} (hp : 0 < T) (F : ℂ → ℂ) :
    heightAverage T (dyadicDensity T d) (fun t => sum t F) =
      sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*F ρ) := by
  obtain ⟨_,_,hg⟩ := dyadicDensity_smooth h
  rw [(average_cutoff hp (hg T hp).cont F).1]
  unfold sum
  apply Finset.sum_congr rfl
  intro ρ hρ
  dsimp only
  rw [heightWeight_eq hp (mem_cutoff.mp hρ).2.2,scaled_FTC h hp]
  rcases le_total T ρ.im with hy | hy
  · rw [max_eq_right hy]
  · rw [max_eq_left hy,div_self hp.ne',h.below 1 le_rfl,h.below _ ((div_le_one hp).mpr hy)]

/-- Actual weighted residues with the signed right side and the complete
left and top correction. The bottom height is arbitrary subject to the
rectangle conditions. -/
theorem dyadic_rectangle {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e)
    {A T u : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A) (hu : 0 < u) :
    sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*(ρ-1/2))) =
      smoothEulerSide u (averagedKernel T A (dyadicDensity T d)) -
      heightAverage T (dyadicDensity T d) (fun t => leftLandauLine A t u + centeredTop u t) := by
  have hp := hA.trans_le hAT
  obtain ⟨M,hM,hg⟩ := dyadicDensity_smooth h
  have ht := hg T hp
  rw [← dyadic_cutoff_identity h hp (fun ρ => Complex.exp ((u:ℂ)*(ρ-1/2)))]
  exact averaged_rectangle hp hA hAT hgood hu ht.cont hM ht.size ht.mass

/-- Equation (4) in uncentered coordinates, with x = exp u and no upper
cap on u. The finite interval sieve discharges the arithmetic input. -/
theorem smooth_dyadic_uncentered
    {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 2*Real.log T ≤ u →
      ‖sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*ρ))‖ ≤ K * Real.exp u := by
  obtain ⟨M,hM,hg⟩ := dyadicDensity_smooth h
  obtain ⟨K,hK,hb⟩ := smooth_landau_high hM three_quarter_linear
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro u hu
  have hp := zero_lt_one.trans hT
  have hu0 : 0 < u := lt_of_lt_of_le (by have := Real.log_pos hT; positivity) hu
  have hZ := ht _ (hg T hp) u (by rwa [abs_of_pos hu0])
  rw [abs_of_pos hu0] at hZ
  have he (ρ : ℂ) : Complex.exp ((u:ℂ)*ρ) =
      Complex.exp ((u:ℂ)*(ρ-1/2)) * (Real.exp (u/2):ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hf : (fun ρ : ℂ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*ρ)) =
      (fun ρ : ℂ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*(ρ-1/2))*(Real.exp (u/2):ℂ)) := by
    funext ρ
    rw [he ρ, mul_assoc]
  rw [hf,sum_mul_const,← dyadic_cutoff_identity h hp (fun ρ => Complex.exp ((u:ℂ)*(ρ-1/2))),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right hZ (Real.exp_pos _).le).trans_eq (by
    rw [mul_assoc,← Real.exp_add,add_halves])

#print axioms dyadic_rectangle
#print axioms smooth_dyadic_uncentered

/-- The smooth dyadic transfer for actual sums, with one constant for both
signs and every real frequency in the inclusive band. -/
theorem smooth_dyadic_transfer {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a)
    {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      |u| ≤ 2*Real.log T + 2*Real.log (Real.log T) →
      ‖sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*phase u ρ.im) -
       sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*(ρ-1/2)))‖ / T ≤
        K*u^2/Real.log T := by
  obtain ⟨M,hM,hg⟩ := dyadicDensity_smooth h
  obtain ⟨K,hK,hb⟩ := smooth_signed_transfer ha hD hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with T ht hp
  intro u hu
  rw [← dyadic_cutoff_identity h hp (fun ρ => phase u ρ.im),
    ← dyadic_cutoff_identity h hp (fun ρ => Complex.exp ((u:ℂ)*(ρ-1/2)))]
  exact ht _ (hg T hp) u hu

#print axioms smooth_dyadic_transfer
#print axioms smooth_landau_high
#print axioms averaged_left_top
#print axioms averaged_rectangle

/-- Compact Orbit application. Frequencies may be characters or pair
differences. Coefficients may depend on T and on the translate. -/
theorem smooth_orbit_transfer {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a)
    {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e)
    {ι : Type*} :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (S : Finset ι) (b : ι → ℂ) (u : ι → ℝ),
      (∀ i ∈ S, |u i| ≤ 2*Real.log T + 2*Real.log (Real.log T)) →
      ‖∑ i ∈ S, b i * (sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*phase (u i) ρ.im) -
        sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u i:ℂ)*(ρ-1/2))))‖ / T ≤
      K / Real.log T * ∑ i ∈ S, ‖b i‖ * (u i)^2 := by
  obtain ⟨K,hK,hb⟩ := smooth_dyadic_transfer ha hD h
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with T ht hp
  intro S b u hu
  apply (div_le_div_of_nonneg_right (_root_.norm_sum_le _ _) hp.le).trans
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (ht (u i) (hu i hi)) (norm_nonneg _)).trans_eq (by ring)

#print axioms smooth_orbit_transfer

end RiemannResearch.Analysis.ActualZeroOrdinate
