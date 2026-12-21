import RiemannResearch.NumberTheory.SquarefreeDensity
import RiemannResearch.Analysis.HankelMobiusGrid
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sharp Gaussian diagonal

Source: user-provided argument. Partial summation transfers the natural density
of the squarefree numbers to a moving logarithmic Gaussian.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open RiemannResearch.NumberTheory.SquarefreeDensity

def diagonalConstant := 3 / (2 * Real.pi * Real.sqrt Real.pi)
def SharpDiagonal : Prop := Tendsto (fun k : ℕ => (k : ℝ) * diag k) atTop (𝓝 diagonalConstant)

private theorem abel_error {a b δ ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ ε)
    {f : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hc : ContinuousOn (deriv f) (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x * x ≤ 1 ∧ |deriv f x| * x ≤ 17 * f x)
    (herr : ∀ x ∈ Set.Icc a b, |count x - δ * x| ≤ ε * x) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * indicator n) - δ * ∫ x in a..b, f x| ≤
      ε + ε + (17 * ε) * ∫ x in a..b, f x := by
  have hi : IntegrableOn (deriv f) (Set.Icc a b) volume := hc.integrableOn_Icc
  have hint : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
  have hfi : ContinuousOn f (Set.Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hif : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi.integrableOn_Icc
  have hiq : IntervalIntegrable (fun x => deriv f x * count x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc indicator (m := 0) ha.le hi)
  have hix : IntervalIntegrable (fun x => deriv f x * (δ * x)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hc.mul (by fun_prop : ContinuousOn (fun x => δ * x) (Set.Icc a b))).integrableOn_Icc
  have hbase : δ * (∫ x in a..b, f x) =
      f b * (δ * b) - f a * (δ * a) - ∫ x in a..b, deriv f x * (δ * x) := by
    rw [mul_comm, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (u' := deriv f) (v := fun x => δ * x) (v' := fun _ => δ)
      ?_ ?_ hint intervalIntegrable_const
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (hd x hx).hasDerivAt
    · intro x _
      simpa using (hasDerivAt_id' x).const_mul δ
  let R (x : ℝ) := deriv f x * count x - deriv f x * (δ * x)
  have hir : IntervalIntegrable R volume a b := hiq.sub hix
  have hbound : |∫ x in a..b, R x| ≤ (17 * ε) * ∫ x in a..b, f x := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    refine intervalIntegral.integral_mono_on hab (by simpa only [Real.norm_eq_abs] using hir.norm)
      (hif.const_mul _) ?_
    intro x hx
    dsimp [R]
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ |deriv f x| * (ε * x) := mul_le_mul_of_nonneg_left (herr x hx) (abs_nonneg _)
      _ = ε * (|deriv f x| * x) := by ring
      _ ≤ ε * (17 * f x) := mul_le_mul_of_nonneg_left (hf x hx).2.2 he
      _ = _ := by ring
  have hpt (x : ℝ) (hx : x ∈ Set.Icc a b) : |f x * (count x - δ * x)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg (hf x hx).1]
    refine (mul_le_mul_of_nonneg_left (herr x hx) (hf x hx).1).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right he (hf x hx).2.1
  have hexact : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * indicator n) - δ * (∫ x in a..b, f x) =
      f b * (count b - δ * b) - f a * (count a - δ * a) - ∫ x in a..b, R x := by
    unfold R
    rw [intervalIntegral.integral_sub hiq hix]
    unfold count
    rw [sum_mul_eq_sub_sub_integral_mul indicator ha.le hab hd hi, hbase,
      ← intervalIntegral.integral_of_le hab]
    ring
  rw [hexact]
  apply (abs_sub _ _).trans
  exact add_le_add ((abs_sub _ _).trans (add_le_add (hpt b ⟨hab,le_rfl⟩)
    (hpt a ⟨le_rfl,hab⟩))) hbound

private def lower (k : ℕ) := Real.exp ((k : ℝ)^2 / 2)
private def upper (k : ℕ) := Real.exp (3*(k : ℝ)^2 / 2)
private def window (k : ℕ) (x : ℝ) :=
  Real.exp (-16 * (Real.log x - (k : ℝ)^2)^2 / (k : ℝ)^2) / x
private def massIntegral (k : ℕ) := (∫ x in lower k..upper k, window k x) / k

private theorem bounds (k : ℕ) : 0 < lower k ∧ lower k ≤ upper k := by
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ)])⟩

private theorem window_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (window k) (-(1 + 32 * (Real.log x - (k : ℝ)^2) / (k : ℝ)^2)
      * window k x / x) x := by
  have h := (((((Real.hasDerivAt_log hx.ne').sub_const ((k : ℝ)^2)).pow 2).const_mul
    (-16)).div_const ((k : ℝ)^2)).exp
  refine (h.div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  unfold window
  simp only [Pi.pow_apply]
  by_cases hk : (k : ℝ) = 0
  · simp [hk]
    <;> field_simp
    <;> ring
  · field_simp
    <;> ring

private theorem window_bounds {k : ℕ} (hk : 0 < k) (x : ℝ)
    (hx : x ∈ Set.Icc (lower k) (upper k)) :
    0 ≤ window k x ∧ window k x * x ≤ 1 ∧ |deriv (window k) x| * x ≤ 17 * window k x := by
  have hx0 := (bounds k).1.trans_le hx.1
  have hp : 0 ≤ window k x := by unfold window; positivity
  refine ⟨hp,?_,?_⟩
  · rw [window, div_mul_cancel₀ _ hx0.ne', Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  · have hl := Real.log_le_log (bounds k).1 hx.1
    have hr := Real.log_le_log hx0 hx.2
    rw [lower, Real.log_exp] at hl
    rw [upper, Real.log_exp] at hr
    have hk' : 0 < (k : ℝ)^2 := by positivity
    have hb : |1 + 32 * (Real.log x - (k : ℝ)^2) / (k : ℝ)^2| ≤ 17 := by
      rw [abs_le]
      constructor
      · rw [← sub_le_iff_le_add', le_div_iff₀ hk']
        linarith
      · rw [← le_sub_iff_add_le', div_le_iff₀ hk']
        linarith
    rw [(window_deriv k hx0).deriv, abs_div, abs_mul, abs_neg, abs_of_pos hx0,
      abs_of_nonneg hp, div_mul_cancel₀ _ hx0.ne']
    exact mul_le_mul_of_nonneg_right hb hp

private theorem mass_eq {k : ℕ} (hk : 0 < k) :
    massIntegral k = ∫ y in -(k : ℝ)/2..(k : ℝ)/2, Real.exp (-16 * y^2) := by
  let f (x : ℝ) := (Real.log x - (k : ℝ)^2) / k
  let f' (x : ℝ) := x⁻¹ / k
  let g (y : ℝ) := Real.exp (-16 * y^2)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc (lower k) (upper k)) : 0 < x := by
    rw [Set.uIcc_of_le (bounds k).2] at hx
    exact (bounds k).1.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (lower k) (upper k)) : HasDerivAt f (f' x) x :=
    ((Real.hasDerivAt_log (hpos x hx).ne').sub_const _).div_const _
  have hc : ContinuousOn f' (Set.uIcc (lower k) (upper k)) :=
    (continuousOn_id.inv₀ fun x hx => (hpos x hx).ne').div_const _
  have he := intervalIntegral.integral_comp_mul_deriv hd hc (by unfold g; fun_prop : Continuous g)
  have hl : f (lower k) = -(k : ℝ) / 2 := by
    unfold f
    rw [lower, Real.log_exp]
    field_simp
    ring
  have hu : f (upper k) = (k : ℝ) / 2 := by
    unfold f
    rw [upper, Real.log_exp]
    field_simp
    ring
  rw [hl,hu] at he
  rw [massIntegral, ← intervalIntegral.integral_div, ← he]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, g, f, f', window, div_pow, ← mul_div_assoc]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem mass_limit :
    Tendsto massIntegral atTop (𝓝 (Real.sqrt Real.pi / 4)) := by
  have hi := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 16)
  have hr : Tendsto (fun k : ℕ => (k : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hl : Tendsto (fun k : ℕ => -(k : ℝ) / 2) atTop atBot := by
    simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hr
  have h := intervalIntegral_tendsto_integral hi hl hr
  rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le,
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk using (mass_eq hk).symm)

private theorem sq_weight_sum {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * diag k =
      (∑ n ∈ Finset.Ioc ⌊lower k⌋₊ ⌊upper k⌋₊, window k n * indicator n) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold diag support lower upper
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr
    (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1)
  rw [weight, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn0.le, sq (Real.exp _),
    ← Real.exp_add, window, indicator]
  rw [show -8 * (Real.log (n : ℝ) - (k : ℝ)^2)^2 / (k : ℝ)^2 +
      -8 * (Real.log n - (k : ℝ)^2)^2 / (k : ℝ)^2 =
      -16 * (Real.log n - (k : ℝ)^2)^2 / (k : ℝ)^2 by ring]
  field_simp

private theorem estimate {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 ≤ ε)
    (hq : ∀ x ≥ lower k, |count x / x - 6 / Real.pi ^ 2| < ε) :
    |(k : ℝ) * diag k - 6 / Real.pi ^ 2 * massIntegral k| ≤
      ε * (2 / (k : ℝ) + 17 * massIntegral k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ha,hab⟩ := bounds k
  have hd (x : ℝ) (hx : x ∈ Set.Icc (lower k) (upper k)) :=
    window_deriv k (ha.trans_le hx.1)
  have hc : ContinuousOn (deriv (window k)) (Set.Icc (lower k) (upper k)) := by
    apply ContinuousOn.congr (f := fun x => -(1 + 32 * (Real.log x - (k : ℝ)^2) / (k : ℝ)^2)
      * window k x / x) _ (fun x hx => (hd x hx).deriv)
    have hz : ∀ x ∈ Set.Icc (lower k) (upper k), x ≠ (0 : ℝ) :=
      fun x hx => (ha.trans_le hx.1).ne'
    unfold window
    fun_prop (disch := exact hz)
  have herr (x : ℝ) (hx : x ∈ Set.Icc (lower k) (upper k)) :
      |count x - 6 / Real.pi ^ 2 * x| ≤ ε * x := by
    have hx0 := ha.trans_le hx.1
    have hl := mul_le_mul_of_nonneg_right (hq x hx.1).le hx0.le
    have heq : count x - 6 / Real.pi ^ 2 * x = (count x / x - 6 / Real.pi ^ 2) * x := by
      rw [sub_mul, div_mul_cancel₀ _ hx0.ne']
    rwa [heq, abs_mul, abs_of_pos hx0]
  have h := abel_error ha hab he (fun x hx => (hd x hx).differentiableAt) hc
    (window_bounds hk) herr
  rw [sq_weight_sum hk, massIntegral, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hk']
  exact (div_le_div_of_nonneg_right h hk'.le).trans_eq (by ring)

theorem sharp_diagonal : SharpDiagonal := by
  have hl : Tendsto lower atTop atTop := Real.tendsto_exp_atTop.comp
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hlim : Tendsto (fun k : ℕ => 2 / (k : ℝ) + 17 * massIntegral k) atTop
      (𝓝 (0 + 17 * (Real.sqrt Real.pi / 4))) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (mass_limit.const_mul _)
  let B := 0 + 17 * (Real.sqrt Real.pi / 4) + 1
  have hB : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun k : ℕ => (k : ℝ) * diag k - 6 / Real.pi ^ 2 * massIntegral k)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have he := div_pos hη hB
    obtain ⟨X,hX⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp density_limit _ he)
    filter_upwards [hl.eventually (eventually_ge_atTop X), eventually_gt_atTop (0 : ℕ),
      hlim.eventually (Iio_mem_nhds (show 0 + 17 * (Real.sqrt Real.pi / 4) < B from
        lt_add_one _))] with k hXk hk hb
    rw [Real.dist_eq, sub_zero]
    have hq (x : ℝ) (hx : lower k ≤ x) := hX x (hXk.trans hx)
    refine (estimate hk he.le (fun x hx => by simpa only [Real.dist_eq] using hq x hx)).trans_lt ?_
    exact (mul_lt_mul_of_pos_left hb he).trans_eq (div_mul_cancel₀ _ hB.ne')
  have hc : 6 / Real.pi ^ 2 * (Real.sqrt Real.pi / 4) = diagonalConstant := by
    unfold diagonalConstant
    have hp := Real.pi_pos
    have hs := Real.sqrt_pos.2 hp
    field_simp
    ring_nf
    simp [Real.sq_sqrt hp.le]
  have h := ht.add (mass_limit.const_mul (6 / Real.pi ^ 2))
  unfold SharpDiagonal
  simpa only [sub_add_cancel, zero_add, hc] using h

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.sharp_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_diagonal

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
