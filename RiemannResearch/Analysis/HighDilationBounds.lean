import RiemannResearch.Analysis.HighDilationFiniteRanks
import RiemannResearch.Analysis.MicroscopicMomentConsequences
import Mathlib.Tactic

/-! # Unconditional upper and lower bounds for the signed trace

The upper bound at one width comes from the proved microscopic moment.
The scaling is linear below one spacing and quadratic above one spacing.
The lower bound keeps the full diagonal and uses the sine model at zero.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap
open MicroscopicRankCover VerticalDisk DyadicGapVarianceDuality
open MicroscopicCountTail ZeroDPPCorrelation OrdinateWindowVariance

private theorem model (r : ℝ) : sineWindowEnergy r = r + sineTriangle r := by
  rw [sineWindowEnergy,sineTriangle,intervalIntegral.integral_const_mul]

theorem model_bounds {r : ℝ} (hr : 0 ≤ r) :
    r^2 ≤ sineWindowEnergy r ∧ sineWindowEnergy r ≤ r+r^2 := by
  constructor
  · rw [model]
    linarith [(sineTriangle_bounds hr).2]
  · have h : 0 ≤ ∫ u in (0:ℝ)..r, (r-u)*Real.sinc (Real.pi*u)^2 :=
      intervalIntegral.integral_nonneg hr fun u hu => mul_nonneg
        (sub_nonneg.mpr hu.2) (sq_nonneg _)
    rw [sineWindowEnergy_eq]
    linarith

/-- A region of the exact fixed-rank criterion that requires no comparison
of short gaps with the sine process. -/
theorem fixedRankUpper_wide {r : ℝ} (hr : 0 < r) (J : ℕ)
    (hw : 4*(J:ℝ)+5 ≤ 5*r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε := by
  have hu : (2*(J:ℝ)+1)*r ≤ sineDilation r := by
    unfold sineDilation
    linarith only [mul_le_mul_of_nonneg_right hw hr.le,
      (model_bounds (by positivity : 0 ≤ 2*r)).1,(model_bounds hr.le).2]
  have h := ((unfoldedWindowMean_tendsto r).const_mul (2*(J:ℝ)+1)).sub_const (sineDilation r)
  filter_upwards [h.eventually_le_const (show (2*(J:ℝ)+1)*r - sineDilation r < ε by linarith),
    eventually_gt_atTop (1:ℝ)] with T h ht
  exact (rankDilation_le ht hr.le J).trans h

/-- The unresolved part of the inequality. Small index cutoffs have
already been discharged when the tested width is large enough. -/
def InteriorRankUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ J : ℕ, 0 < J → 5*(r:ℝ) < 4*(J:ℝ)+5 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε

theorem dyadicGUE2_iff_interiorRankUpper :
    DyadicAnchoredSinePairs.DyadicGUE2 ↔ InteriorRankUpper := by
  rw [dyadicGUE2_iff_fixedRankUpper]
  constructor
  · exact fun h r hr J hj _ => h r hr J hj
  · intro h r hr J hj ε he
    rcases lt_or_ge (5*(r:ℝ)) (4*(J:ℝ)+5) with hlt | hge
    · exact h r hr J hj hlt ε he
    · exact fixedRankUpper_wide (by exact_mod_cast hr) J hge he

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.dyadicGUE2_iff_interiorRankUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_interiorRankUpper

private theorem energy_unit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 1 ≤ C := by
  obtain ⟨C,hC,h⟩ := rank_window_moments (r:=1) zero_le_one 0
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_supported_width 1] with T h hs
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  rw [← integral_actualWindowCount_sq _ _ (hs 1 zero_le_one le_rfl).2]
  exact h

private theorem energy_double {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T (2*q) ≤ 4*unfoldedWindowEnergy T q := by
  filter_upwards [eventually_supported_width (2*q),eventually_gt_atTop (1:ℝ)] with T hs ht
  let h := q/(Real.log T/(2*Real.pi))
  have hh : 0 ≤ h := div_nonneg hq (div_nonneg (Real.log_pos ht).le (by positivity))
  have he : 2*q/(Real.log T/(2*Real.pi)) = h+h := by unfold h; ring
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  rw [← integral_actualWindowCount_sq _ _ (hs _ (by positivity) le_rfl).2,
    ← integral_actualWindowCount_sq _ _ (hs q hq (by linarith)).2, he, ← mul_div_assoc (4:ℝ) _ T]
  apply div_le_div_of_nonneg_right _ (by linarith)
  let f := fun t => actualWindowCount T h t ^ 2
  have hi : Integrable f := actual_window_pow_add_two_integrable T h 0
  have hj : Integrable (fun t => f (t+h)) := hi.comp_add_right h
  have hk : Integrable (fun t => actualWindowCount T (h+h) t ^ 2) :=
    actual_window_pow_add_two_integrable T (h+h) 0
  refine (integral_mono hk ((hi.const_mul 2).add (hj.const_mul 2)) ?_).trans ?_
  · intro t
    have hle := pow_le_pow_left₀ (actual_window_nonneg T (h+h) t)
      (actualWindowCount_double_le T t hh) 2
    change _ ≤ 2*f t+2*f (t+h)
    unfold f
    linarith only [hle,sq_nonneg (actualWindowCount T h t - actualWindowCount T h (t+h))]
  · change (∫ t : ℝ, 2*f t + 2*f (t+h)) ≤ 4 * ∫ t : ℝ, f t
    rw [integral_add (hi.const_mul _) (hj.const_mul _),
      integral_const_mul,integral_const_mul,integral_add_right_eq_self f h]
    linarith

private theorem energy_small {T q : ℝ} (ht : 0 < T) (hq : 0 ≤ q) (hu : q ≤ 1) :
    unfoldedWindowEnergy T q ≤ q * unfoldedWindowEnergy T 1 := by
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ ht.le
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let d := |i.1.1.im - j.1.1.im|
  have hd : 0 ≤ d := abs_nonneg _
  refine max_le ?_ (mul_nonneg hq (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  rw [mul_sub, ← mul_div_assoc, mul_one]
  have hw := mul_le_mul_of_nonneg_right hu hd
  unfold d at hw
  linarith only [hw]

private theorem energy_large {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 1 ≤ C) (n : ℕ) :
    ∀ q : ℝ, 1 ≤ q → q ≤ (2:ℝ)^n → ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T q ≤ 4*C*q^2 := by
  induction n with
  | zero =>
    intro q hq hb
    rw [pow_zero] at hb
    rw [le_antisymm hb hq]
    filter_upwards [hu] with T h
    linarith
  | succ n ih =>
    intro q hq hb
    by_cases h2 : q ≤ 2
    · filter_upwards [hu,energy_double zero_le_one,eventually_gt_atTop (1:ℝ)] with T h hd ht
      rw [mul_one] at hd
      apply ((unfoldedWindowEnergy_mono T ht) h2).trans
      linarith only [h,hd,mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ q^2) hc]
    · rw [pow_succ] at hb
      filter_upwards [ih (q/2) (by linarith) (by linarith),
        energy_double (by linarith : 0 ≤ q/2)] with T h hd
      rw [show 2*(q/2)=q by ring] at hd
      linarith only [hd,h]

/-- Uniform coefficient at every fixed unfolded scale. -/
theorem energy_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ᶠ T : ℝ in atTop,
      unfoldedWindowEnergy T r ≤ C*(r+r^2) := by
  obtain ⟨C,hC,hu⟩ := energy_unit
  refine ⟨4*C, by positivity, ?_⟩
  intro r hr
  by_cases h : r ≤ 1
  · filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with T he ht
    apply (energy_small ht hr h).trans
    linarith only [mul_le_mul_of_nonneg_left he hr,mul_nonneg hr hC,mul_nonneg hC (sq_nonneg r)]
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hpow (m : ℕ) : (m : ℝ)+1 ≤ (2 : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) m]
  filter_upwards [energy_large hC hu n r (by linarith) (by linarith [hpow n])] with T ht
  linarith only [ht,mul_nonneg hC hr]

private theorem positive_diagonal {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    unfoldedWindowMean T r ≤ unfoldedWindowEnergy T r := by
  let h := r/(Real.log T/(2*Real.pi))
  have hh : 0 ≤ h := div_nonneg hr (div_nonneg (Real.log_pos ht).le (by positivity))
  have hdiag : (∑ _i : Copies T, h) = (Ncount 0 T : ℝ)*h := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_copies]
  unfold unfoldedWindowMean unfoldedWindowEnergy actualPhysicalTriangleEnergy
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [← hdiag]
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : h = max (h - |i.1.1.im-i.1.1.im|) 0 := by simp [max_eq_left hh]
  exact hd.le.trans (Finset.single_le_sum (f := fun j : Copies T =>
    max (h - |i.1.1.im-j.1.1.im|) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i))

theorem highDilation_lower {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, -(Real.pi^2*(2*r)^4/18) - ε ≤ highDilation T r := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (unfoldedWindowMean_tendsto r).eventually (Ioi_mem_nhds (by linarith : r-ε < r)),
    (dilation_transfer hr).eventually_le_const (half_pos he)] with T ht hm hd
  change r-ε < unfoldedWindowMean T r at hm
  have h2 : 2*unfoldedWindowEnergy T r ≤ unfoldedWindowEnergy T (2*r) := by
    unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
    rw [← mul_div_assoc]
    simp only [Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by linarith)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_div_assoc 2 r]
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      linarith only [abs_nonneg (i.1.1.im-j.1.1.im)]
    · simp
  unfold observedDilation sineDilation at hd
  rw [model,model] at hd
  linarith only [hm,hd,positive_diagonal ht hr.le,h2,(sineTriangle_bounds hr.le).1,
    sineTriangle_le_quartic (by positivity : 0 ≤ 2*r)]

theorem highDilation_envelope :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop,
      |highDilation T r| ≤ K*(r+r^2) := by
  obtain ⟨C,hC,h⟩ := energy_envelope
  refine ⟨4*C+5,by positivity,?_⟩
  intro r hr
  filter_upwards [h r hr.le,h (2*r) (by positivity),eventually_gt_atTop (1:ℝ),
    (Metric.tendsto_nhds.mp (dilation_transfer hr)) r hr] with T h1 h2 ht hd
  have h0 (q : ℝ) : 0 ≤ unfoldedWindowEnergy T q :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _)
      (by linarith : 0 ≤ T)
  rw [Real.dist_eq,sub_zero,abs_lt] at hd
  unfold observedDilation sineDilation at hd
  obtain ⟨hl,hu⟩ := model_bounds hr.le
  obtain ⟨hl',hu'⟩ := model_bounds (show 0 ≤ 2*r by positivity)
  rw [abs_le]
  constructor <;> linarith only [hd.1,hd.2,h1,h2,h0 r,h0 (2*r),hl,hu,hl',hu',
    mul_nonneg hC hr.le,mul_nonneg hC (sq_nonneg r),hr,sq_nonneg r]

theorem highDilation_small {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ᶠ T : ℝ in atTop, |highDilation T r| ≤ ε := by
  obtain ⟨K,hK,h⟩ := highDilation_envelope
  refine ⟨min 1 (ε/(2*K)),by positivity,?_⟩
  intro r hr hu
  obtain ⟨h1,h2⟩ := le_min_iff.mp hu
  filter_upwards [h r hr] with T ht
  apply ht.trans
  have hl := (le_div_iff₀ (by positivity : 0 < 2*K)).mp h2
  linarith only [hl,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hr.le) hK.le]

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.highDilation_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms highDilation_envelope

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.highDilation_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms highDilation_lower

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.highDilation_rank_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms highDilation_rank_approximation

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.dyadicGUE2_iff_fixedRankUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_fixedRankUpper

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
