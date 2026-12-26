import RiemannResearch.Analysis.HardySignPairBudget
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Prescribed dyadic Hardy sign changes from count contrasts

Use the unfolding of Arias de Reyna and Rodgers, Theorem 2(i),
https://arxiv.org/abs/2311.13441. A degree-d lower bound for simultaneous
flips in d cells uses only factorial tests of order d. The two-cell case
uses six single-interval second factorial moments. No independence of the
cells or convergence of their statistics is assumed in the inequalities.
The final implication has explicit arithmetic hypotheses.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap

theorem penalty_nonneg (n : ℕ) : 0 ≤ penalty n := by
  cases n with
  | zero => simp [penalty]
  | succ n => simp only [penalty, Nat.cast_succ, add_sub_cancel_right]; positivity

/-- A repeated count in either of two cells pays for the full cross term. -/
theorem cross_le_penalties (n m : ℕ) (h : 2 ≤ n ∨ 2 ≤ m) :
    (n : ℝ) * m ≤ penalty n + penalty m := by
  have hbig (a b : ℕ) (ha : 2 ≤ a) : (a : ℝ) * b ≤ penalty a + penalty b := by
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    by_cases hb : 2 ≤ b
    · have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      unfold penalty
      nlinarith [sq_nonneg ((a : ℝ) - b)]
    have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast (by omega : b ≤ 1)
    refine le_trans ?_ (le_add_of_nonneg_right (penalty_nonneg b))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rcases h with hn|hm
  · exact hbig n m hn
  · rw [mul_comm, add_comm]
    exact hbig m n hm

theorem prescribed_pair (n m : ℕ) :
    (n : ℝ) * m - penalty n - penalty m ≤ charge n * charge m ∧
    charge n * charge m ≤ (n : ℝ) * m := by
  refine ⟨?_, mul_le_mul (charge_bounds n).2.1 (charge_bounds m).2.1
    (charge_bounds m).1 (by positivity)⟩
  by_cases h : 2 ≤ n ∨ 2 ≤ m
  · exact le_trans (by linarith [cross_le_penalties n m h])
      (mul_nonneg (charge_bounds n).1 (charge_bounds m).1)
  rcases (show n = 0 ∨ n = 1 by omega) with h|h <;>
    rcases (show m = 0 ∨ m = 1 by omega) with hm|hm <;> norm_num [penalty,charge,h,hm]

/-- The mixed endpoint difference cancels the intervening count exactly. -/
theorem bridge_difference (n r m : ℕ) :
    (penalty (n + r + m) - penalty (n + r) - penalty (r + m) + penalty r) / 2 =
      (n : ℝ) * m := by
  simp only [penalty, Nat.cast_add]
  ring

section Star
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def crossCost (n : ι → ℕ) (a i : ι) : ℝ :=
  (penalty (n a) + penalty (n i)) *
    ∏ j ∈ (Finset.univ.erase a).erase i, (n j : ℝ)

def score (n : ι → ℕ) (a : ι) : ℝ :=
  (∏ j, (n j : ℝ)) - ∑ i ∈ Finset.univ.erase a, crossCost n a i

theorem crossCost_nonneg (n : ι → ℕ) (a i : ι) : 0 ≤ crossCost n a i :=
  mul_nonneg (add_nonneg (penalty_nonneg _) (penalty_nonneg _))
    (Finset.prod_nonneg fun _ _ => by positivity)

theorem score_nonpos (n : ι → ℕ) (a i : ι) (hi : i ≠ a)
    (h : 2 ≤ n a ∨ 2 ≤ n i) : score n a ≤ 0 := by
  have him := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  apply sub_nonpos.mpr
  refine le_trans ?_ (Finset.single_le_sum (f := crossCost n a)
    (fun j _ => crossCost_nonneg n a j) him)
  unfold crossCost
  rw [← Finset.mul_prod_erase _ (fun j => (n j : ℝ)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun j => (n j : ℝ)) him, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cross_le_penalties _ _ h)
    (Finset.prod_nonneg fun _ _ => by positivity)

theorem score_positive [Nontrivial ι] (n : ι → ℕ) (a : ι) (hp : 0 < score n a) :
    ∀ i, n i = 1 := by
  intro i
  have hn : n i ≠ 0 := by
    intro h
    have hz : (∏ j, (n j : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
    unfold score at hp
    rw [hz] at hp
    exact (not_lt.mpr (sub_nonpos.mpr
      (Finset.sum_nonneg fun j _ => crossCost_nonneg n a j))) hp
  by_contra he
  have h2 : 2 ≤ n i := by omega
  by_cases hi : i = a
  · obtain ⟨j,hj⟩ := exists_ne a
    exact hp.not_ge (score_nonpos n a j hj (Or.inl (hi ▸ h2)))
  exact hp.not_ge (score_nonpos n a i hi (Or.inr h2))

theorem score_one (n : ι → ℕ) (a : ι) (h : ∀ i, n i = 1) : score n a = 1 := by
  simp [score,crossCost,h,penalty]

end Star

theorem mean_le_event {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ᵐ t ∂μ, 0 < f t → t ∈ A ∧ f t ≤ 1) :
    (∫ t, f t ∂μ) ≤ μ.real A := by
  by_cases hi : Integrable f μ
  · let B := toMeasurable μ A
    have hb : MeasurableSet B := measurableSet_toMeasurable _ _
    have hle : f ≤ᵐ[μ] B.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hf] with t ht
      by_cases hp : 0 < f t
      · rw [indicator_of_mem (show t ∈ B from subset_toMeasurable μ A (ht hp).1)]
        exact (ht hp).2
      exact (not_lt.mp hp).trans (indicator_nonneg (fun _ _ => zero_le_one) _)
    have h := integral_mono_ae hi ((integrable_const (1 : ℝ)).indicator hb) hle
    rw [integral_indicator_const _ hb, smul_eq_mul, mul_one, measureReal_def,
      show μ B = μ A from measure_toMeasurable _] at h
    exact h
  rw [integral_undef hi]
  exact measureReal_nonneg

variable {k : ℕ}
local notation "J" => (Fin (k + 1) → ℤ)

def window (T t a b : ℝ) : ℕ :=
  Ncount (t + a / unfoldingScale T) (t + b / unfoldingScale T)

def counts (m : ℕ) (j : J) (T t : ℝ) (i : Fin (k + 1)) : ℕ :=
  window T t (left m (j i)) (right m (j i))

def expectedScore (m : ℕ) (j : J) (T : ℝ) : ℝ :=
  ∫ t, score (counts m j T t) 0 ∂heightMeasure T

theorem singleton_flips (m : ℕ) (j : J) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ t ∂heightMeasure T,
      (∀ i, counts m j T t i = 1) → t ∈ flips T m j := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have he : ∀ᶠ T : ℝ in atTop, ∀ i, 1 ≤ T + left m (j i) / unfoldingScale T := by
    apply Filter.eventually_all.mpr
    intro i
    have hb := (tendsto_const_nhds (x := left m (j i))).div_atTop hL
    filter_upwards [eventually_ge_atTop (2:ℝ),
      hb.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with T hT h
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),he] with T hT h
  rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [← ae_iff]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr (fun i => ActualZeroDiscrepancy.ae_goodHeight_shift
      (left m (j i) / unfoldingScale T)),
    ae_all_iff.mpr (fun i => ActualZeroDiscrepancy.ae_goodHeight_shift
      (right m (j i) / unfoldingScale T))] with t hg hg' ht hx
  intro i
  have hL' : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hw : left m (j i) < right m (j i) :=
    mul_lt_mul_of_pos_right (by linarith) (width_pos m)
  have hl : 1 ≤ t + left m (j i) / unfoldingScale T :=
    (h i).trans (by linarith [ht.1])
  have hab := add_lt_add_right (div_lt_div_of_pos_right hw hL') t
  have hn := hx i
  unfold counts window at hn
  rw [signs_eq hl hab (hg i) (hg' i), hn, pow_one]

theorem expectedScore_le_flips (hk : 0 < k) (m : ℕ) (j : J) :
    ∀ᶠ T : ℝ in atTop, expectedScore m j T ≤ (heightMeasure T).real (flips T m j) := by
  let _ : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  filter_upwards [eventually_gt_atTop (0 : ℝ),singleton_flips m j] with T hT h
  let _ := heightMeasure_probability hT
  apply mean_le_event
  filter_upwards [h] with t ht hp
  have hn := score_positive (counts m j T t) 0 hp
  exact ⟨ht hn, (score_one _ 0 hn).le⟩

/-- A sign-free hypothesis at the same order as the target determinant. -/
def ScoreLower : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ᵐ x : (Fin (k + 1) → ℝ), Function.Injective x →
    ∀ a : ℝ, 0 < a → a < sineDet x → ∀ᶠ m : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      a * width m ^ (k + 1) ≤ expectedScore m (code m x) T

theorem signs_of_score (h : ScoreLower) : SignLower := by
  intro k hk
  filter_upwards [h k hk] with x hx hi a ha hd
  filter_upwards [hx hi a ha hd] with m hm
  filter_upwards [hm,expectedScore_le_flips hk m (code m x)] with T h1 h2
  have hv := (ENNReal.ofReal_pos.mpr (pow_pos (width_pos m) (k + 1))).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hv) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha.le]
  exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans ENNReal.ofReal_toReal_le

theorem conditionI_of_score (h : ScoreLower) (upper : UpperSineCovers) : ConditionI :=
  conditionI_of_signs (signs_of_score h) upper

theorem sineDet_continuous : Continuous (sineDet (k := k)) := by
  let d := fun x : Fin (k + 1) → ℝ =>
    Matrix.of (fun i j => Real.sinc (Real.pi * (x i - x j)))
  have hd : Continuous d := continuous_pi (fun i => continuous_pi (fun j =>
    Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))))
  exact hd.matrix_det

/-- Fixed prescribed cells. The permitted normalized loss is quadratic
in the mesh for every order. This is a hypothesis on actual zero counts. -/
def FixedScoreTests : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (m : ℕ) (j : Fin (k + 1) → ℤ), Function.Injective j →
    ∀ a : ℝ, 0 < a → (∀ y ∈ box m j, a + 2 * k * width m ^ 2 < sineDet y) →
      ∀ᶠ T : ℝ in atTop, a * width m ^ (k + 1) ≤ expectedScore m j T

theorem score_of_fixed (h : FixedScoreTests) : ScoreLower := by
  intro k hk
  apply ae_of_all
  intro x hx a ha had
  have he : 0 < (sineDet x - a) / 2 := by linarith
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp
    (sineDet_continuous.continuousAt (x := x)) _ he
  have hu : Tendsto (fun m => 2 * (k : ℝ) * width m ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using
      ((tendsto_const_nhds (x := 2 * (k : ℝ))).mul (width_lim.pow 2))
  filter_upwards [separated hx, width_lim.eventually_lt_const hη,
    hu.eventually_lt_const he] with m hm hδ hsmall
  apply h k hk m _ hm a ha
  intro y hy
  have hd := hclose ((same_code_close (mem_box.mp hy)).trans_lt hδ)
  rw [Real.dist_eq, abs_lt] at hd
  linarith [hd.1]

theorem conditionI_of_fixed (h : FixedScoreTests) (upper : UpperSineCovers) : ConditionI :=
  conditionI_of_score (score_of_fixed h) upper

/-- Single-interval second factorial moment, with offsets on the unfolded scale. -/
def moment (T a b : ℝ) : ℝ := ∫ t, penalty (window T t a b) ∂heightMeasure T

def contrast (T a b c d : ℝ) : ℝ :=
  (moment T a d - moment T a c - moment T b d + moment T b c) / 2

theorem window_add {T : ℝ} (hT : 1 < T) (t : ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    window T t a c = window T t a b + window T t b c := by
  have hp : 0 ≤ unfoldingScale T := (div_pos (Real.log_pos hT) (by positivity)).le
  exact Ncount_add (add_le_add_right (div_le_div_of_nonneg_right hab hp) t)
    (add_le_add_right (div_le_div_of_nonneg_right hbc hp) t)

theorem window_integrable (a b : ℝ) (hab : a ≤ b) :
    ∀ᶠ T : ℝ in atTop, Integrable (fun t => penalty (window T t a b)) (heightMeasure T) := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have ha := (tendsto_const_nhds (x := a)).div_atTop hL
  filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually (eventually_gt_atTop 0),
    ha.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with T hT hp hl
  let _ := heightMeasure_probability (show 0 < T by linarith)
  have ht : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) := by
    rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    exact ae_restrict_mem measurableSet_Ioo
  have hm : Monotone (Ncount 0) := fun _ _ h => Ncount_mono le_rfl h
  let u := a / unfoldingScale T
  let v := b / unfoldingScale T
  have hw : AEMeasurable (fun t => window T t a b) (heightMeasure T) := by
    have hmeas (c : ℝ) : Measurable (fun t : ℝ => Ncount 0 (t + c)) :=
      hm.measurable.comp (measurable_id.add_const c)
    have hsub := (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((hmeas v).prodMk (hmeas u))
    apply hsub.aemeasurable.congr
    filter_upwards [ht] with t h
    change Ncount 0 (t + v) - Ncount 0 (t + u) = Ncount (t + u) (t + v)
    have huv : u ≤ v := div_le_div_of_nonneg_right hab hp.le
    have hu : 0 ≤ t + u := by dsimp [u]; linarith [h.1]
    rw [Ncount_add hu (add_le_add_right huv _)]
    omega
  let N := Ncount (T + u) (2 * T + v)
  have hf := (measurable_of_countable penalty).comp_aemeasurable hw
  refine (integrable_const (μ := heightMeasure T)
    (∑ n ∈ Finset.range (N + 1), ‖penalty n‖)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ht] with t h
  have he : window T t a b ≤ N :=
    Ncount_mono (add_le_add_left h.1.le _) (add_le_add_left h.2.le _)
  exact Finset.single_le_sum (f := fun n => ‖penalty n‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le he))

theorem score_pair (n : Fin 2 → ℕ) :
    score n 0 = (n 0 : ℝ) * n 1 - penalty (n 0) - penalty (n 1) := by
  simp [score, crossCost, show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
  ring

/-- An exact formula with no translation errors and no independence assumption. -/
theorem pair_mean (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∀ᶠ T : ℝ in atTop, (∫ t, (window T t a b : ℝ) * window T t c d -
        penalty (window T t a b) - penalty (window T t c d) ∂heightMeasure T) =
      contrast T a b c d - moment T a b - moment T c d := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), window_integrable a d (hab.trans (hbc.trans hcd)),
    window_integrable a c (hab.trans hbc), window_integrable b d (hbc.trans hcd),
    window_integrable b c hbc, window_integrable a b hab, window_integrable c d hcd]
    with T hT h1 h2 h3 h4 h5 h6
  let F := fun x y t => penalty (window T t x y)
  have ha : Integrable (fun t => F a d t - F a c t) (heightMeasure T) := h1.sub h2
  have hb : Integrable (fun t => F a d t - F a c t - F b d t) (heightMeasure T) :=
    ha.sub h3
  have hc : Integrable (fun t => F a d t - F a c t - F b d t + F b c t) (heightMeasure T) :=
    hb.add h4
  have hd : Integrable (fun t => (F a d t - F a c t - F b d t + F b c t) / 2)
      (heightMeasure T) := hc.div_const _
  have he : Integrable (fun t => (F a d t - F a c t - F b d t + F b c t) / 2 - F a b t)
      (heightMeasure T) := hd.sub h5
  unfold contrast moment
  rw [← integral_sub h1 h2, ← integral_sub ha h3, ← integral_add hb h4,
    ← integral_div, ← integral_sub hd h5, ← integral_sub he h6]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [F]
  rw [window_add hT t (hab.trans hbc) hcd, window_add hT t hab hbc,
    window_add hT t hbc hcd, bridge_difference]

theorem six_moment_lower (m : ℕ) (j : Fin 2 → ℤ) (hj : j 0 < j 1) :
    ∀ᶠ T : ℝ in atTop, contrast T (left m (j 0)) (right m (j 0))
        (left m (j 1)) (right m (j 1)) -
      moment T (left m (j 0)) (right m (j 0)) -
      moment T (left m (j 1)) (right m (j 1)) ≤ (heightMeasure T).real (flips T m j) := by
  have hle (i : Fin 2) : left m (j i) ≤ right m (j i) :=
    mul_le_mul_of_nonneg_right (by linarith) (width_pos m).le
  have hmid : right m (j 0) ≤ left m (j 1) := by
    have hi : (j 0 : ℝ) + 1 ≤ j 1 := by exact_mod_cast (show j 0 + 1 ≤ j 1 by omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (width_pos m).le
  filter_upwards [expectedScore_le_flips (k := 1) (by decide) m j,
    pair_mean _ _ _ _ (hle 0) hmid (hle 1)] with T hT he
  rw [← he]
  refine le_trans (le_of_eq ?_) hT
  unfold expectedScore
  apply integral_congr_ae
  filter_upwards with t
  exact (score_pair (counts m j T t)).symm

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
