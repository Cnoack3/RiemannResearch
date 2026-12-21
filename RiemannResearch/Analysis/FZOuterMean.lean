import RiemannResearch.Analysis.FZMetricHeights
import RiemannResearch.Analysis.FZGrowingBand

/-! # Outer Fourier estimates for actual zeta ordinates
Ford–Soundararajan–Zaharescu, arXiv:0805.2745, Conjecture 1 and (1.6).
The endpoint loss depends on the normalization of the required estimate. -/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval.GrowingBand

theorem scaled (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| = a * ((j : ℝ) + 1))
    (N : ℝ → ℕ) (w R : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hr : Tendsto R atTop atTop)
    (hN : ∀ᶠ T in atTop, a * (N T : ℝ) ≤ 2 * Real.log T ∧
      a*(N T:ℝ) ≤ 2*Real.log T - 4*Real.log (Real.log T) + 2*Real.log (R T) - w T) :
    Tendsto (fun T => (∑ j ∈ Finset.range (N T), err T (u j)) / R T) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := envelope rh ha
  let q := Real.exp (-a/4)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hq.le hq'
  let K := ∑' j : ℕ, q^j
  have he : Tendsto (fun T => Real.exp (-(w T / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.atTop_div_const (by norm_num : (0 : ℝ)<2)))
  have ht' := (tendsto_const_nhds (x:=C * K) |>.div_atTop hr).add
    ((he.const_mul C).mul_const K)
  rw [mul_zero,zero_mul,add_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with T ht
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ht.le
  filter_upwards [hN,hr.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hn hrt ht0 hl
  have hlog : 0 < Real.log T := by linarith
  let D := C * Real.exp (-(w T / 2)) * R T
  have hD : 0 ≤ D := by unfold D; positivity
  rw [div_le_iff₀ hrt,add_mul,div_mul_cancel₀ _ hrt.ne',mul_right_comm _ K (R T)]
  have hp := hs.sum_le_tsum (Finset.range (N T)) (fun j _ => pow_nonneg hq.le j)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hp hC.le)
    (mul_le_mul_of_nonneg_left hp hD))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_range_reflect (fun j => D * q^j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hjr : (j : ℝ) + 1 ≤ (N T : ℝ) := by exact_mod_cast hj'
  have hv := mul_le_mul_of_nonneg_left hjr ha.le
  let v := a * ((j : ℝ) + 1)
  have h := H T v (u j) hl ht0 (by unfold v; nlinarith) (hu j) (by unfold v; exact hv.trans hn.1)
  have h1 : C * Real.exp (-v/4) ≤ C * q^j := by
    unfold q v
    rw [← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    linarith
  have h2 : C * (Real.log T)^2 * Real.exp (v/2) / T ≤ D * q^(N T - 1 - j) := by
    unfold D q
    rw [← Real.exp_nat_mul,div_le_iff₀ ht0]
    have hk : ((N T - 1 - j : ℕ) : ℝ) = (N T : ℝ)-1-j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),Nat.cast_one]
    have hpow : (Real.log T)^2 = Real.exp (2 * Real.log (Real.log T)) := by
      rw [two_mul,Real.exp_add, Real.exp_log hlog,pow_two]
    rw [hk,hpow]
    conv_rhs => lhs; lhs; rhs; rw [← Real.exp_log hrt]
    conv_rhs => rhs; rw [← Real.exp_log ht0]
    simp only [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    unfold v
    linarith [hn.2]
  exact h.trans (add_le_add h1 h2)


theorem extended_square (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| = a * ((j : ℝ) + 1))
    (N : ℝ → ℕ) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hN : ∀ᶠ T in atTop, a * (N T : ℝ) ≤
      2 * Real.log T - 3 * Real.log (Real.log T) - w T)
    (s : ℝ → Finset ℕ) (hs : ∀ᶠ T in atTop, s T ⊆ Finset.range (N T)) :
    Tendsto (fun T => (∑ j ∈ s T, err T (u j)^2) / Real.log T) atTop (𝓝 0) := by
  have h := scaled rh ha u hu N w (fun T => Real.sqrt (Real.log T)) hw
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop) (by
      filter_upwards [hN,hw.eventually (eventually_ge_atTop 0),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hn ht hl
      rw [Real.log_sqrt (by linarith : 0 ≤ Real.log T)]
      constructor <;> linarith [Real.log_nonneg hl])
  have h' := h.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.log_pos ht).le
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ)] with T hsub ht
  rw [div_pow,Real.sq_sqrt (Real.log_pos ht).le]
  apply div_le_div_of_nonneg_right _ (Real.log_pos ht).le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

theorem extended_weights (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| = a * ((j : ℝ) + 1))
    (N : ℝ → ℕ) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hN : ∀ᶠ T in atTop, a * (N T : ℝ) ≤
      2 * Real.log T - 2 * Real.log (Real.log T) - w T)
    {K ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ c : ℕ → ℂ, (∀ j < N T, ‖c j‖ ≤ K / Real.log T) →
      ‖∑ j ∈ Finset.range (N T), c j * gap T (u j)‖ < ε := by
  have h := scaled rh ha u hu N w Real.log hw Real.tendsto_log_atTop (by
    filter_upwards [hN,hw.eventually (eventually_ge_atTop 0),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hn ht hl
    constructor <;> linarith [Real.log_nonneg hl])
  have h' := h.const_mul K
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_lt_const he] with T ht
  intro c hc
  rw [← mul_div_assoc, mul_comm K, mul_div_assoc, Finset.sum_mul] at ht
  refine lt_of_le_of_lt ((_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) ht
  intro j hj
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hc j (Finset.mem_range.mp hj)) (norm_nonneg _)

#print axioms extended_square
#print axioms extended_weights

open MeasureTheory
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem mode_from_star {α : ℝ} (ha : 0 < α) (T : ℝ) {b : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |M α T x| ≤ b) (j : ℕ) :
    ‖GeneralFrequencyFMZ.ordinateMode T (omega α j)‖ ≤ 2 * Real.pi * j * b := by
  rw [← reading_wave ha]
  have he := congrArg norm (primitive_wave α T j)
  rw [norm_mul,norm_neg] at he
  rw [← he]
  have hr : ‖rate (j:ℤ)‖ = 2 * Real.pi * j := by
    simp [rate,Real.norm_of_nonneg Real.pi_pos.le]
  rw [hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pair
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := int_pair (meas_M α T) hb (on_unit (wave_cont j))
  refine (integral_mono_ae hi.norm (integrable_const (μ:=unitMeasure) b) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
      with x hx
    have hw : ‖wave j x‖ = 1 := by
      rw [wave,fourier_coe_apply,Complex.norm_exp]
      simp
    rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hb x (Ioc_subset_Icc_self hx)
  · simp [unitMeasure,Real.volume_real_Ioc]

/-- A single conull set works for every constant A and all real heights. -/
theorem ae_outer : ∀ᵐ α : ℝ, 0 < α → ∀ A : ℝ, 0 < A →
    ∀ N : ℝ → ℕ, (∀ᶠ T in atTop, (N T : ℝ) ≤ A * Real.log T) →
    Tendsto (fun T => (∑ j ∈ Finset.range (N T),
      err T (omega α (↑(j + 1 : ℕ)))^2) / Real.log T) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := ae_sharp_power
  filter_upwards [h] with α hx
  intro ha A hA N hn
  let b := fun T => C * Real.log T / rootHeight T
  have hstar : ∀ᶠ T in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |M α T x| ≤ b T := by
    filter_upwards [hx] with T ht
    intro x hxx
    simpa only [sharp,(M_ends α T).1,sub_zero] using
      (ht 0 (left_mem_Icc.mpr zero_le_one) x hxx).1
  have hl (k : ℕ) :
      Tendsto (fun T : ℝ => Real.log T ^ k / rootHeight T) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Real.tendsto_log_atTop.comp root_top)).const_mul ((32 : ℝ)^k)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    have hp : 0 < rootHeight T := by unfold rootHeight; positivity
    have eq := congrArg Real.log (root_identity ht)
    rw [Real.log_pow] at eq
    norm_num at eq
    simp only [Function.comp_def, Real.exp_neg, Real.exp_log hp, div_eq_mul_inv]
    rw [← eq,mul_pow]
    ring
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b,mul_div_assoc] using (hl 1).const_mul C
  have hz (j : ℕ) : GeneralFrequencyFMZ.mainMode (omega α j) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hlim := hb.const_mul (2 * Real.pi * j)
    rw [mul_zero] at hlim
    apply le_of_tendsto_of_tendsto
      (GeneralFrequencyFMZ.ordinateMode_limit (omega α j)).norm hlim
    filter_upwards [hstar] with T ht
    exact mode_from_star ha T ht j
  let g := fun T => (2 * Real.pi * (A * Real.log T)) * b T
  have hg : Tendsto g atTop (𝓝 0) := by
    have he := (hl 2).const_mul (2 * Real.pi * A * C)
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards with T
    unfold g b
    ring
  have hlim := (hg.pow 2).const_mul A
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.log_pos ht).le
  filter_upwards [hn,hstar,eventually_gt_atTop (1 : ℝ)] with T ht hs ht'
  have hb0 : 0 ≤ b T := (abs_nonneg _).trans (hs 0 (left_mem_Icc.mpr zero_le_one))
  rw [div_le_iff₀ (Real.log_pos ht')]
  refine le_trans (b:=∑ _j ∈ Finset.range (N T), g T ^ 2) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => ?_
    unfold err
    rw [hz,sub_zero]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (mode_from_star ha T hs (j + 1)).trans ?_
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ A * Real.log T :=
      le_trans (by exact_mod_cast (Finset.mem_range.mp hj : j < N T)) ht
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj' (by positivity)) hb0
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring)

#print axioms ae_outer

end RiemannResearch.Analysis.FZInterval.GrowingBand
