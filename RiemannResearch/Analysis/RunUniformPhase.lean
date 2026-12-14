import RiemannResearch.Analysis.RunSignIntegral
import RiemannResearch.Analysis.RunWindowLower
import RiemannResearch.Analysis.RunSmallValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Sign bias after repeated independent uniform shifts

Source: user-provided argument, Prime Windows and Fixed Zeros, §5.
We integrate successively against the unit uniform law. Antiperiodicity
gives contraction by the half-period, without taking a limit on a torus.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns

/-- Expected value at x plus the sum of k independent U[0,1] variables. -/
def uniformMean (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun x => ∫ t in x..x+1, uniformMean f k t

theorem uniformMean_step (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    uniformMean f (k+1) x = ∫ t in Ioc (0:ℝ) 1, uniformMean f k (t+x) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_add_right,
    zero_add,add_comm (1:ℝ),uniformMean]

theorem uniformMean_bound {f : ℝ → ℝ} (h : ∀ t, |f t| ≤ 1) (k : ℕ) (x : ℝ) :
    |uniformMean f k x| ≤ 1 := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [uniformMean]
    simpa using integral_unit ih x (x+1)

theorem uniformMean_measurable {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ t, |f t| ≤ 1) (k : ℕ) : Measurable (uniformMean f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hi := interval_of_unit ih (uniformMean_bound hu k)
    have hc := intervalIntegral.continuous_primitive hi 0
    have he : uniformMean f (k+1) = fun t =>
        (∫ s in (0:ℝ)..t+1, uniformMean f k s) - ∫ s in (0:ℝ)..t, uniformMean f k s := by
      funext t
      rw [uniformMean,← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 t) (hi t (t+1)),add_sub_cancel_left]
    rw [he]
    exact ((hc.comp (continuous_id.add continuous_const)).sub hc).measurable

theorem uniformMean_flip {f : ℝ → ℝ} {p : ℝ} (h : ∀ x, f (x+p) = -f x)
    (k : ℕ) (x : ℝ) : uniformMean f k (x+p) = -uniformMean f k x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    simp only [uniformMean]
    rw [show x+p+1 = x+1+p by ring,
      ← intervalIntegral.integral_comp_add_right]
    simp_rw [ih,intervalIntegral.integral_neg]

private theorem short_integral {f : ℝ → ℝ} {p B : ℝ} (hp : 0 ≤ p)
    (hf : ∀ t, |f t| ≤ B) (x : ℝ) : |∫ t in x..x+p, f t| ≤ B*p := by
  simpa only [Real.norm_eq_abs, add_sub_cancel_left,abs_of_nonneg hp] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=x) (b:=x+p)
      (C:=B) (fun t _ => by simpa using hf t)

theorem phase_contraction {w : ℝ} (hw : 0 < w) (k : ℕ) (x : ℝ) :
    |uniformMean (phaseSign w) k x| ≤ (Real.pi/w)^k := by
  let p := Real.pi/w
  have hpos : 0 < p := div_pos Real.pi_pos hw
  induction k generalizing x with
  | zero => simpa only [uniformMean,pow_zero] using phaseSign_abs w x
  | succ k ih =>
    let f := uniformMean (phaseSign w) k
    have hi := interval_of_unit
      (uniformMean_measurable (phaseSign_measurable w) (phaseSign_abs w) k)
      (uniformMean_bound (phaseSign_abs w) k)
    have he : (∫ t in x+p..x+1+p, f t) = -(∫ t in x..x+1, f t) := by
      rw [← intervalIntegral.integral_comp_add_right]
      simp_rw [show ∀ t, f (t+p) = -f t from uniformMean_flip (phaseSign_flip hw) k,
        intervalIntegral.integral_neg]
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi x (x+p)) (hi (x+p) (x+1+p))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi x (x+1)) (hi (x+1) (x+1+p))
    have h₃ := abs_le.mp (short_integral hpos.le ih x)
    have h₄ := abs_le.mp (short_integral hpos.le ih (x+1))
    unfold f at he
    rw [he] at h₁
    rw [uniformMean,pow_succ,abs_le]
    change _ ≤ _ ∧ _ ≤ _ * p
    constructor <;> linarith

theorem uniformMean_tail_error {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ t, |f t| ≤ 1) (h₂ : ∀ t, |g t| ≤ 1)
    {x E : ℝ} (h : ∀ t ≥ x, |uniformMean f 1 t - uniformMean g 1 t| ≤ E)
    {k : ℕ} (hk : 0 < k) : |uniformMean f k x - uniformMean g k x| ≤ E := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst k
      exact h x le_rfl
    have hi := interval_of_unit (uniformMean_measurable hf h₁ k) (uniformMean_bound h₁ k)
    have hj := interval_of_unit (uniformMean_measurable hg h₂ k) (uniformMean_bound h₂ k)
    rw [uniformMean,uniformMean,← intervalIntegral.integral_sub (hi _ _) (hj _ _)]
    have hh : ∀ t ∈ uIoc x (x+1), ‖uniformMean f k t - uniformMean g k t‖ ≤ E := by
      rw [uIoc_of_le (by linarith : x ≤ x+1)]
      intro t ht
      rw [Real.norm_eq_abs]
      apply ih (x:=t) <;> first | omega | exact fun y hy => h y (ht.1.le.trans hy)
    simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem uniformSign_error {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ w a C : ℝ, 20 < w ∧ 0 < a ∧ 0 < C ∧
      ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0 < k →
        |uniformMean (observedSign j) k x - uniformMean (phaseSign w) k x| ≤
          C * Real.exp (-(x*a)) := by
  obtain ⟨z,hz,hz',c,hc,hc',he⟩ := sign_mismatch hj hp
  obtain ⟨C,hC,hdec⟩ := prime_smallSet_decay hj hc.le hc'
  let a := (slopeRate j-c)/(jetOrder j:ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hc') (Nat.cast_pos.mpr
    (jetOrder_pos (hc.trans hc')))
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨U,hU⟩ := eventually_atTop.mp hdec
  refine ⟨freq j z,a,2*C,?_,ha,by positivity,?_⟩
  · exact peak_frequency hj hz hz'
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U] with x hx hx'
  intro k hk
  have hf := observedSign_measurable j
  have hg := phaseSign_measurable (freq j z)
  have h₁ := fun t => (observedSign_abs j t).le
  have h₂ := phaseSign_abs (freq j z)
  apply uniformMean_tail_error hf hg h₁ h₂ _ hk
  intro y hy
  let S := smallSet j c y
  let I := Ioc y (y+1)
  have hi : IntegrableOn (fun _ => (2:ℝ)) I := integrableOn_const
    (by unfold I; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hfi : IntegrableOn (observedSign j) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : y ≤ y+1)).mp
      (interval_of_unit hf h₁ y (y+1))
  have hgi : IntegrableOn (phaseSign (freq j z)) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : y ≤ y+1)).mp
      (interval_of_unit hg h₂ y (y+1))
  have hs := measurableSet_smallSet j c y
  rw [uniformMean,uniformMean,uniformMean,uniformMean,
    ← intervalIntegral.integral_sub (interval_of_unit hf h₁ _ _) (interval_of_unit hg h₂ _ _),
    intervalIntegral.integral_of_le (by linarith : y ≤ y+1),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t in I, S.indicator (fun _ => (2:ℝ)) t := by
      apply setIntegral_mono_on (hfi.sub hgi).norm (hi.indicator hs) measurableSet_Ioc
      intro t ht
      rw [Real.norm_eq_abs,Pi.sub_apply]
      by_cases h : t ∈ S
      · rw [Set.indicator_of_mem h]
        linarith [abs_sub (observedSign j t) (phaseSign (freq j z) t),h₁ t,h₂ t]
      have h' : Real.exp (t*c) < |runReading j t| := lt_of_not_ge fun he' =>
        h ⟨⟨ht.1.le,ht.2.trans (by linarith)⟩,he'⟩
      rw [Set.indicator_of_notMem h,hT t ((hx.trans hy).trans ht.1.le) h',sub_self,abs_zero]
    _ ≤ _ := by
      rw [setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm]
      have hv := hU y (hx'.trans hy)
      have hv' : volume.real (I ∩ S) ≤ C * Real.exp (-(y*a)) := by
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((measure_mono (show I ∩ S ⊆ smallSet j c y from inter_subset_right)).trans hv)
        rwa [ENNReal.toReal_ofReal (by positivity)] at hle
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy ha.le))) hC.le))
        (by norm_num)

theorem stationary_sign_decay {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |uniformMean (observedSign j) (2*n) n| ≤ (1/25:ℝ)^n + C * Real.exp (-(n*a)) := by
  obtain ⟨w,a,C,hw,ha,hC,he⟩ := uniformSign_error hj hp
  have hw' : 0 < w := by linarith
  have hle : Real.pi/w ≤ 1/5 := (div_le_iff₀ hw').mpr (by linarith [Real.pi_lt_four])
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,eventually_gt_atTop 0] with n hn hn'
  have h := (phase_contraction hw' (2*n) n).trans
    (pow_le_pow_left₀ (by positivity) hle (2*n))
  rw [pow_mul,show ((1:ℝ)/5)^2 = 1/25 by norm_num] at h
  linarith [hn (2*n) (by omega),abs_sub_abs_le_abs_sub
    (uniformMean (observedSign j) (2*n) n) (uniformMean (phaseSign w) (2*n) n)]

end RiemannResearch.Analysis.PrimeRuns
