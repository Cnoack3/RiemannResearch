import RiemannResearch.Analysis.PairedHardySigns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-interval sign estimates and the Euler product majorant

The external pair-correlation input is Theorem 2.4 of Lagarias and Rodgers,
https://arxiv.org/abs/1905.12123. The Fourier argument applying that
theorem is in THEOREM_CATALOG_PAIRED_HARDY_20261226.md. Here we prove
the separate parity and expectation inequalities, and certify the
pointwise majorant and its rational cost comparison. The moment estimates
used for the joint lower bound remain explicit inputs.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy

open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap

/-- Probability charge of one sign change, evaluated away from zero endpoints. -/
def charge (n : ℕ) : ℝ := (1 - (-1 : ℝ) ^ n) / 2

theorem charge_cases (n : ℕ) : charge n = 0 ∨ charge n = 1 := by
  have h : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have he := sq_eq_one_iff.mp h
  rcases he with he | he <;> norm_num [charge,he]

theorem charge_bounds (n : ℕ) :
    0 ≤ charge n ∧ charge n ≤ n ∧ (n : ℝ) - charge n ≤ (n : ℝ) * (n - 1) := by
  match n with
  | 0 => norm_num [charge]
  | 1 => norm_num [charge]
  | n + 2 =>
    have h : (2 : ℝ) ≤ (↑(n + 2 : ℕ) : ℝ) := by simp
    rcases charge_cases (n + 2) with he|he <;> rw [he] <;>
      exact ⟨by norm_num,by linarith,by nlinarith⟩

def penalty (n : ℕ) : ℝ := (n : ℝ) * (n - 1)

theorem pair_pointwise (n m : ℕ) :
    (n : ℝ) - penalty n + ((m : ℝ) - penalty m) - 1 ≤ charge n * charge m := by
  have hb : charge n + charge m - 1 ≤ charge n * charge m := by
    rcases charge_cases n with hn|hn <;> rcases charge_cases m with hm|hm <;>
      norm_num [hn,hm]
  unfold penalty
  linarith [(charge_bounds n).2.2,(charge_bounds m).2.2]

theorem paired_sign {a b c d : ℝ} (ha : 1 ≤ a) (hab : a < b) (hc : 1 ≤ c) (hcd : c < d)
    (hga : RvM.GoodHeight a) (hgb : RvM.GoodHeight b)
    (hgc : RvM.GoodHeight c) (hgd : RvM.GoodHeight d) :
    (Ncount a b : ℝ) - penalty (Ncount a b) + ((Ncount c d : ℝ) - penalty (Ncount c d)) - 1 ≤
      ((1 - signs a b) / 2) * ((1 - signs c d) / 2) := by
  rw [signs_eq ha hab hga hgb,signs_eq hc hcd hgc hgd]
  exact pair_pointwise _ _

theorem paired_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {n m : ℝ → ℕ}
    (hn : Integrable (fun t => (n t : ℝ)) μ) (hm : Integrable (fun t => (m t : ℝ)) μ)
    (hn' : Integrable (fun t => penalty (n t)) μ) (hm' : Integrable (fun t => penalty (m t)) μ)
    (hj : Integrable (fun t => charge (n t) * charge (m t)) μ) :
    (∫ t, (n t : ℝ) ∂μ) - (∫ t, penalty (n t) ∂μ) +
      ((∫ t, (m t : ℝ) ∂μ) - (∫ t, penalty (m t) ∂μ)) - 1 ≤
      ∫ t, charge (n t) * charge (m t) ∂μ := by
  have h1 : Integrable (fun t => (n t : ℝ) - penalty (n t)) μ := hn.sub hn'
  have h2 : Integrable (fun t => (m t : ℝ) - penalty (m t)) μ := hm.sub hm'
  have h3 : Integrable (fun t => (n t : ℝ) - penalty (n t) +
      ((m t : ℝ) - penalty (m t))) μ := h1.add h2
  have h4 : Integrable (fun t => (n t : ℝ) - penalty (n t) +
      ((m t : ℝ) - penalty (m t)) - 1) μ := h3.sub (integrable_const _)
  have he := integral_mono h4 hj (fun t => pair_pointwise (n t) (m t))
  rw [integral_sub h3 (integrable_const (1 : ℝ)),
    integral_add h1 h2,integral_sub hn hn',integral_sub hm hm',
    integral_const,probReal_univ,one_smul] at he
  exact he

theorem paired_budget {n m e f p ε : ℝ}
    (hn : 7 / 8 - ε ≤ n) (hm : 7 / 8 - ε ≤ m)
    (he : e ≤ 7 / 8 * (127 / 360) + ε) (hf : f ≤ 7 / 8 * (127 / 360) + ε)
    (hp : n - e + (m - f) - 1 ≤ p) : 191 / 1440 - 4 * ε ≤ p := by
  linarith

/-- The moment inputs here are the two separate interval estimates in the
note. No joint distribution or asymptotic independence is assumed. -/
theorem simultaneous_of_moments {n m : ℝ → ℝ → ℕ}
    (hint : ∀ᶠ T : ℝ in atTop,
      Integrable (fun t => (n T t : ℝ)) (heightMeasure T) ∧
      Integrable (fun t => (m T t : ℝ)) (heightMeasure T) ∧
      Integrable (fun t => penalty (n T t)) (heightMeasure T) ∧
      Integrable (fun t => penalty (m T t)) (heightMeasure T) ∧
      Integrable (fun t => charge (n T t) * charge (m T t)) (heightMeasure T))
    (hn : Tendsto (fun T => ∫ t, (n T t : ℝ) ∂heightMeasure T) atTop (𝓝 (7 / 8)))
    (hm : Tendsto (fun T => ∫ t, (m T t : ℝ) ∂heightMeasure T) atTop (𝓝 (7 / 8)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (∫ t, penalty (n T t) ∂heightMeasure T) ≤ 7 / 8 * (127 / 360) + ε)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (∫ t, penalty (m T t) ∂heightMeasure T) ≤ 7 / 8 * (127 / 360) + ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, 191 / 1440 - η ≤
      ∫ t, charge (n T t) * charge (m T t) ∂heightMeasure T := by
  intro η hη
  have hε : 0 < η / 4 := by positivity
  have hlt : (7: ℝ) / 8 - η / 4 < 7 / 8 := sub_lt_self _ hε
  filter_upwards [eventually_gt_atTop (0: ℝ), hint, hn.eventually_const_lt hlt,
    hm.eventually_const_lt hlt, he _ hε, hf _ hε] with T hT hi h1 h2 h3 h4
  let _ := heightMeasure_probability hT
  obtain ⟨i1,i2,i3,i4,i5⟩ := hi
  have hp := paired_mean (n := n T) (m := m T) i1 i2 i3 i4 i5
  have hb := paired_budget h1.le h2.le h3 h4 hp
  rwa [show 4 * (η / 4) = η by ring] at hb

def countAt (a T t : ℝ) : ℕ :=
  Ncount (t + a / unfoldingScale T) (t + (a + 7 / 8) / unfoldingScale T)

def flipAt (a T t : ℝ) : ℝ :=
  (1 - signs (t + a / unfoldingScale T) (t + (a + 7 / 8) / unfoldingScale T)) / 2

theorem flipAt_eq (a : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ t ∂heightMeasure T, flipAt a T t = charge (countAt a T t) := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have ha := (tendsto_const_nhds (x := a)).div_atTop hL
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually (eventually_gt_atTop 0),
    ha.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with T hT hp hl
  rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [← ae_iff]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ActualZeroDiscrepancy.ae_goodHeight_shift (a / unfoldingScale T),
    ActualZeroDiscrepancy.ae_goodHeight_shift ((a + 7 / 8) / unfoldingScale T)]
    with t hg hg' ht
  have hb : t + a / unfoldingScale T < t + (a + 7 / 8) / unfoldingScale T :=
    add_lt_add_right (div_lt_div_of_pos_right (by linarith) hp) _
  rw [flipAt, signs_eq (by linarith [ht.1]) hb hg hg']
  rfl

theorem countAt_mean (a : ℝ) :
    Tendsto (fun T => ∫ t, (countAt a T t : ℝ) ∂heightMeasure T) atTop (𝓝 (7 / 8)) := by
  have hv : volume.real (Ioc a (a + 7 / 8)) = 7 / 8 := by
    rw [measureReal_def, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal (by norm_num)]
  rw [← hv] -- change the limiting value only
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have ha := (tendsto_const_nhds (x := a)).div_atTop hL
  apply (first_factorial_borel (Ioc a (a + 7 / 8)) (Icc a (a + 7 / 8))
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually (eventually_gt_atTop 0),
    ha.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with T hT hp hl
  apply integral_congr_ae
  have hwin : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) := by
    rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hwin] with t ht
  have he := unfoldedConfiguration_Ioc (t := t) (a := a) (b := a + 7 / 8)
    hp (by linarith [ht.1]) (by linarith)
  refine (first_factorial_window (Ioc a (a + 7 / 8)) measurableSet_Ioc T t).trans ?_
  simp only [measureReal_def, he, ENNReal.toReal_natCast, countAt]

theorem countAt_control (a : ℝ) :
    ∀ᶠ T : ℝ in atTop, AEMeasurable (countAt a T) (heightMeasure T) ∧
      ∃ K : ℕ, ∀ᵐ t ∂heightMeasure T, countAt a T t ≤ K := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have ha := (tendsto_const_nhds (x := a)).div_atTop hL
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually (eventually_gt_atTop 0),
    ha.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with T hT hp hl
  have ht : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) := by
    rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    exact ae_restrict_mem measurableSet_Ioo
  have hm : Monotone (Ncount 0) := fun _ _ h => Ncount_mono le_rfl h
  let u := a / unfoldingScale T
  let v := (a + 7 / 8) / unfoldingScale T
  constructor
  · have hmeas (c : ℝ) : Measurable (fun t : ℝ => Ncount 0 (t + c)) :=
      hm.measurable.comp (measurable_id.add_const c)
    have hsub := (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((hmeas v).prodMk (hmeas u))
    apply hsub.aemeasurable.congr
    filter_upwards [ht] with t h
    change Ncount 0 (t + v) - Ncount 0 (t + u) = Ncount (t + u) (t + v)
    have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hp.le
    have hu : 0 ≤ t + u := by dsimp [u]; linarith [h.1]
    rw [Ncount_add hu (add_le_add_right huv _)]
    omega
  · refine ⟨Ncount (T + u) (2 * T + v),?_⟩
    filter_upwards [ht] with t h
    exact Ncount_mono (add_le_add_left h.1.le _) (add_le_add_left h.2.le _)

theorem countAt_integrable (a b : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ f : ℕ × ℕ → ℝ,
      Integrable (fun t => f (countAt a T t,countAt b T t)) (heightMeasure T) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),countAt_control a,countAt_control b]
    with T hT ha hb
  let _ := heightMeasure_probability hT
  obtain ⟨hna,N,hn⟩ := ha
  obtain ⟨hmb,M,hm⟩ := hb
  intro f
  let s := (Finset.range (N + 1)) ×ˢ (Finset.range (M + 1))
  have hf := (measurable_of_countable f).comp_aemeasurable (hna.prodMk hmb)
  refine (integrable_const (μ := heightMeasure T) (∑ p ∈ s, ‖f p‖)).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [hn, hm] with t h1 h2
  apply Finset.single_le_sum (f := fun p => ‖f p‖) (fun _ _ => norm_nonneg _)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
    Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩

/-- Only the upper bound on each single-window factorial moment is an
analytic input. The first moments are obtained from zeta first intensity. -/
def SecondMoment (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
    (∫ t, penalty (countAt a T t) ∂heightMeasure T) ≤ 7 / 8 * (127 / 360) + ε

theorem hardy_pair_lower (a b : ℝ) (ha : SecondMoment a) (hb : SecondMoment b) :
    ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, 191 / 1440 - η ≤
      ∫ t, flipAt a T t * flipAt b T t ∂heightMeasure T := by
  intro η hη
  have h := simultaneous_of_moments (n := countAt a) (m := countAt b) (by
    filter_upwards [countAt_integrable a b] with T hi
    exact ⟨hi (fun p => p.1), hi (fun p => p.2),
      hi (fun p => penalty p.1), hi (fun p => penalty p.2),
      hi (fun p => charge p.1 * charge p.2)⟩)
    (countAt_mean a) (countAt_mean b) ha hb η hη
  filter_upwards [h, flipAt_eq a, flipAt_eq b] with T h0 h1 h2
  refine h0.trans_eq (integral_congr_ae ?_)
  filter_upwards [h1,h2] with t ht ht'
  exact congrArg₂ (· * ·) ht.symm ht'.symm

theorem charge_add (n m : ℕ) :
    charge (n + m) = charge n + charge m - 2 * charge n * charge m := by
  unfold charge
  rw [pow_add]
  ring

theorem charge_subdivision (a : ℕ → ℝ) (ha : Monotone a) (r : ℕ) :
    charge (Ncount (a 0) (a r)) ≤
      ∑ i ∈ Finset.range r, charge (Ncount (a i) (a (i + 1))) := by
  induction r with
  | zero =>
    have he : Ncount (a 0) (a 0) = 0 := by
      have hh := Ncount_add (le_refl (a 0)) (le_refl (a 0))
      omega
    simp [he,charge]
  | succ r ih =>
    rw [Finset.sum_range_succ, Ncount_add (ha (Nat.zero_le r)) (ha (Nat.le_succ r)), charge_add]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (charge_bounds _).1)
      (charge_bounds _).1)).trans (add_le_add_left ih _)

theorem paired_subdivision (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b) (r s : ℕ) :
    charge (Ncount (a 0) (a r)) * charge (Ncount (b 0) (b s)) ≤
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
        charge (Ncount (a i) (a (i + 1))) * charge (Ncount (b j) (b (j + 1))) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (charge_subdivision a ha r) (charge_subdivision b hb s)
    (charge_bounds _).1 (Finset.sum_nonneg fun _ _ => (charge_bounds _).1)

/-- Factorial mass potentially missed by joint sign detection.
Every term of the upper bound has just one repeated cell. -/
theorem detection_loss {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ι → ℕ) :
    0 ≤ (∏ i ∈ s, (n i : ℝ)) - ∏ i ∈ s, charge (n i) ∧
    (∏ i ∈ s, (n i : ℝ)) - (∏ i ∈ s, charge (n i)) ≤
      ∑ i ∈ s, penalty (n i) * ∏ j ∈ s.erase i, (n j : ℝ) := by
  have hle (u : Finset ι) : (∏ i ∈ u, charge (n i)) ≤ ∏ i ∈ u, (n i : ℝ) :=
    Finset.prod_le_prod (fun i _ => (charge_bounds (n i)).1)
      (fun i _ => (charge_bounds (n i)).2.1)
  refine ⟨sub_nonneg.mpr (hle s),?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hid : (∑ i ∈ s, penalty (n i) * ∏ j ∈ (insert a s).erase i, (n j : ℝ)) =
        (n a : ℝ) * ∑ i ∈ s, penalty (n i) * ∏ j ∈ s.erase i, (n j : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hne : a ≠ i := by rintro rfl; exact ha hi
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hid]
    have h1 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (n a))
    have h2 := mul_le_mul_of_nonneg_right (charge_bounds (n a)).2.2
      (show 0 ≤ ∏ i ∈ s, (n i : ℝ) from Finset.prod_nonneg fun _ _ => by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hle s) (sub_nonneg.mpr (charge_bounds (n a)).2.1)
    unfold penalty at *
    linarith

theorem triangle_certificate {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    1 - 8 * s / 7 ≤ (1 - 2 * s ^ 2 / 3) ^ 4 := by
  let Q := 583821 + 294025 * s - 351400 * s ^ 2 - 226500 * s ^ 3 + 70000 * s ^ 4 + 50000 * s ^ 5
  have hq : 0 ≤ Q := by
    have h2 : s ^ 2 ≤ 1 := by nlinarith
    have h3 : s ^ 3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h2 hs]
    dsimp only [Q]
    linarith [show 0 ≤ s ^ 4 by positivity,show 0 ≤ s ^ 5 by positivity]
  have he : (1 - 2 * s ^ 2 / 3) ^ 4 - (1 - 8 * s / 7) =
      s * (8 / 7 - 1059527 / 937500 - 34457 * s / 5062500 + (s - 7 / 10) ^ 2 * Q / 253125) := by
    dsimp only [Q]
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg hs (add_nonneg (by linarith) (by positivity))

theorem fourier_budget :
    7 / 18 - 13 / (36 * Real.pi ^ 2) < (127: ℝ) / 360 := by
  have hpi := Real.pi_lt_d2
  have hp := Real.pi_pos
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  nlinarith

theorem pair_energy {a b c d : ℝ}
    (h0 : a = 19 / 18) (h1 : b = 1 / 3) (h2 : c = -1 / (3 * Real.pi ^ 2))
    (h3 : d = -1 / (36 * Real.pi ^ 2)) :
    a - 1 + (b + c + d) = 7 / 18 - 13 / (36 * Real.pi ^ 2) := by
  rw [h0,h1,h2,h3]
  ring

theorem tail_product {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    1 - s ^ 2 * (2 / 3 - 2 / (2 * (n : ℝ) + 3)) ≤
      ∏ j ∈ Finset.range n, (1 - s ^ 2 / ((j : ℝ) + 2) ^ 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    have h : 0 ≤ (n : ℝ) := by positivity
    have h1 : 0 ≤ 1 - s ^ 2 / ((n : ℝ) + 2) ^ 2 := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ 2 / 3 - 2 / (2 * (n : ℝ) + 3) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have h3 : 1 / ((n : ℝ) + 2) ^ 2 ≤ 2 / (2 * (n : ℝ) + 3) - 2 / (2 * ((n : ℝ) + 1) + 3) := by
      field_simp
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h1)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
    have h5 := mul_nonneg (mul_nonneg (sq_nonneg s) h2)
      (show 0 ≤ s ^ 2 / ((n : ℝ) + 2) ^ 2 by positivity)
    simp only [div_eq_mul_inv] at h4 h5 ⊢
    linarith

theorem sin_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Real.pi * s * ((1 - s ^ 2) * (1 - 2 * s ^ 2 / 3)) ≤ Real.sin (Real.pi * s) := by
  have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith
  apply ge_of_tendsto (Real.tendsto_euler_sin_prod s)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_succ, add_assoc,
    show (1: ℝ) + 1=2 by norm_num]
  rw [mul_comm (∏ j ∈ Finset.range r, (1 - s ^ 2 / ((j : ℝ) + 2) ^ 2))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h0) (by positivity)
  refine le_trans ?_ (tail_product hs hs' r)
  have : 0 ≤ s ^ 2 * (2 / (2 * (r: ℝ) + 3)) := by positivity
  linarith

/-- Inverse Fourier transform of the window in the accompanying note,
on [0,7/8]. Only the formula on this interval is used. -/
def majorantRoot (s : ℝ) : ℝ :=
  Real.sinc (Real.pi * s) * (1 - 2 * s ^ 2 / 3) / (1 - s ^ 2)

theorem root_lower {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    (1 - 2 * s ^ 2 / 3) ^ 2 ≤ majorantRoot s := by
  rcases hs.eq_or_lt with h|h
  · subst s
    norm_num [majorantRoot]
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  have he : (1 - s ^ 2) * (1 - 2 * s ^ 2 / 3) ≤ Real.sinc (Real.pi * s) := by
    rw [Real.sinc_of_ne_zero (by positivity), le_div_iff₀ (by positivity), mul_comm]
    exact sin_bound hs hs'.le
  unfold majorantRoot
  rw [le_div_iff₀ hs2]
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 1 - 2 * s ^ 2 / 3 by nlinarith)]

theorem majorizes_overlap {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 7 / 8) :
    1 - 8 * s / 7 ≤ majorantRoot s ^ 2 := by
  have h := root_lower hs (by linarith)
  refine (triangle_certificate hs (by linarith)).trans ?_
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h _


end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
