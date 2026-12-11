import RiemannResearch.Analysis.LogarithmicFejerKernel
import RiemannResearch.Analysis.LogarithmicFejerAngularArc
import RiemannResearch.Analysis.LogarithmicPrimePairFejer
import RiemannResearch.Analysis.LogarithmicPrimePairCenteredLimit
import RiemannResearch.Analysis.LogarithmicPrimePairIntervalMass
import RiemannResearch.Analysis.LogarithmicPrimePairOddAnnulus
import RiemannResearch.Analysis.QuantitativeLogarithmicPrimePairs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A parity obstruction to uniform spectral interval estimates

Source: the user-provided quantitative logarithmic prime-pair package, equations
(5)–(7), for the normalization and the interval discrepancy question.

The first cosine coefficient of the centered power is the lag-one correlation.
The two sites of a pair of neighbors cannot both be odd. The raw Mangoldt
correlation is negligible, but the centering leaves a main term of size X.
Consequently no choice of linear baseline gives a vanishing uniform error
through half a period. Fixed unfolded radii need a separate argument.
-/

noncomputable section
open Filter MeasureTheory Set AddCircle
open scoped Topology BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.LogarithmicPrimePairs

open FractionalFejer QuantitativeLogarithmicPrimePairs

private theorem fold_symmetric (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    (∫ t in (0 : ℝ)..r, f t + f (-t)) = ∫ t in -r..r, f t := by
  rw [intervalIntegral.integral_add (f := f) (g := fun t => f (-t))
    (hf.intervalIntegrable _ _)
    ((hf.comp continuous_id.neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg f, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

private theorem cosine_power_interval (I : Finset ℕ) (a : ℕ → ℝ) :
    (∫ x in -(1 / 2 : ℝ)..1 / 2,
      Real.cos (2 * Real.pi * x) * ‖polynomial I a (x : Circle₁)‖ ^ 2) =
        correlation I a 1 := by
  have h := integral_cosine_power I a 1
  rw [integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.integral_preimage 1 (-(1 / 2 : ℝ)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at h
  simp_rw [fourier_coe_re] at h
  norm_num at h ⊢
  exact h

/-- A finite bound, uniform in the fitted slope. A full period of the spectrum
determines the actual centered correlation at distance one. -/
theorem abs_centered_one_le_interval_error {A B X m e : ℝ} (hX : 1 < X)
    (hP : ∀ r ∈ Icc (0 : ℝ) (Real.log X / 2),
      |spectralIntervalMass A B X r - m * r| ≤ e) :
    |correlation (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - 1) 1 / X| ≤
      (1 + Real.pi) * e := by
  let S := centeredSpectrum A B X
  let g (x : ℝ) := S x / X - m * Real.log X / 2
  let w (x : ℝ) := Real.cos (2 * Real.pi * x)
  have hL := Real.log_pos hX
  have hS : Continuous S :=
    (((continuous_polynomial _ _).norm.pow 2).comp (by fun_prop))
  have hg : Continuous g := (hS.div_const _).sub continuous_const
  have hw : Continuous w := by unfold w; fun_prop
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
      |∫ y in (0 : ℝ)..t, g y + g (-y)| ≤ e := by
    have h := hP (t * Real.log X) ⟨mul_nonneg ht.1 hL.le,
      by linarith [mul_le_mul_of_nonneg_right ht.2 hL.le]⟩
    rw [spectralIntervalMass, mul_div_cancel_right₀ _ hL.ne'] at h
    rw [fold_symmetric g hg]
    unfold g
    rw [intervalIntegral.integral_sub ((hS.div_const _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [show (t - -t) * (m * Real.log X / 2) = m * (t * Real.log X) by ring]
    exact h
  have hb := abs_cosine_integral_le_uniform_frequency (fun t => g t + g (-t))
    (hg.add (hg.comp continuous_id.neg)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (le_refl |2 * Real.pi|) hp
  have hz : (∫ t in -(1 / 2 : ℝ)..1 / 2, w t) = 0 := by
    simpa [w, polynomial, correlation] using
      cosine_power_interval {0} (fun _ => 1)
  have hfold := fold_symmetric (fun t => w t * g t) (hw.mul hg) (1 / 2)
  have hwn (t : ℝ) : w (-t) = w t := by simp [w]
  simp only [hwn, ← mul_add] at hfold
  change |∫ t in (0 : ℝ)..1 / 2, w t * (g t + g (-t))| ≤ _ at hb
  rw [hfold, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    show 2 * Real.pi * (1 / 2) = Real.pi by ring] at hb
  have he (x : ℝ) : w x * g x = w x * S x / X - w x * (m * Real.log X / 2) := by
    dsimp [g]
    ring
  simp_rw [he] at hb
  rw [intervalIntegral.integral_sub (f := fun t => w t * S t / X)
      (g := fun t => w t * (m * Real.log X / 2))
      (((hw.mul hS).div_const _).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_mul_const, hz, zero_mul, sub_zero] at hb
  have hid : (∫ x in -(1 / 2 : ℝ)..1 / 2, w x * S x) =
      correlation (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - 1) 1 :=
    cosine_power_interval _ _
  rw [hid] at hb
  exact hb

/-- The first odd lag contributes a nonzero centered main term. This uses
the prime number theorem, the odd-shift bound and both translated endpoints. -/
theorem centered_one_limit {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun X : ℝ => correlation (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊)
      (fun n => Λ n - 1) 1 / X) atTop (𝓝 (-(B - A))) := by
  obtain ⟨k, _, _, ho⟩ := oddMass_annular_rate hA hAB (by norm_num : (0 : ℝ) < 1)
  let C := 4 * (k : ℝ) * Real.log 2 * 1
  have hlog : Tendsto (fun X : ℝ => Real.log X ^ 2 / X) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1 : ℝ) 2 (by norm_num)
  have hlim := hlog.const_mul (C + 5)
  rw [mul_zero] at hlim
  have hsmall : Tendsto (fun X : ℝ =>
      (correlation (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n) 1 +
        edgeMean ⌊A * X⌋₊ ⌊B * X⌋₊ 1) / X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [ho, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_window_mangoldt (hA.trans hAB) (by norm_num : (0 : ℝ) < 1)]
      with X hodd hX hL hΛ
    have hx : 0 < X := by linarith
    have hl := Real.log_pos hX
    have hW : 1 ≤ shiftWidth 1 X := Nat.le_floor (by simpa using hL)
    let I := Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊
    have hc : |correlation I (fun n => Λ n) 1| ≤ pairBlock A B X 1 := by
      unfold correlation
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro n _
      have hn : 0 ≤ Λ n * Λ (n + 1) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      split_ifs <;> simp [abs_of_nonneg hn, hn]
    have hp : pairBlock A B X 1 ≤ oddMass A B 1 X := by
      let f (h : ℕ) := if h % 2 = 0 then (0 : ℝ) else pairBlock A B X h
      have hfn (h : ℕ) (_ : h ∈ Finset.Ioc 0 (shiftWidth 1 X)) : 0 ≤ f h := by
        unfold f
        split_ifs
        · exact le_rfl
        · exact pairBlock_nonneg _ _ _ _
      exact Finset.single_le_sum hfn (Finset.mem_Ioc.mpr ⟨show 0 < (1 : ℕ) by decide, hW⟩)
    have hmass : oddMass A B 1 X ≤ C * Real.log X ^ 2 := by
      have hm := (div_le_iff₀ (mul_pos hx hl)).mp (abs_le.mp hodd).2
      refine hm.trans ?_
      dsimp [C]
      apply le_of_eq
      field_simp
    have he := (fejer_endpoint_bounds (a := ⌊A * X⌋₊) (b := ⌊B * X⌋₊) (H := 1)
      (s := 2) (by norm_num) (by positivity : 0 ≤ 2 * Real.log X)
      (fun n hn => hΛ _ (hn.trans (Nat.add_le_add_left hW _)))).2
    have hI : Finset.Ioc 0 1 = ({1} : Finset ℕ) := by decide
    norm_num [meanEndpoint, hI] at he
    have hedge : |edgeMean ⌊A * X⌋₊ ⌊B * X⌋₊ 1| ≤ 5 * Real.log X ^ 2 := by
      nlinarith [sq_nonneg (Real.log X - 1)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    exact (abs_add_le _ _).trans ((add_le_add (hc.trans (hp.trans hmass)) hedge).trans
      (le_of_eq (by ring)))
  have h := hsmall.sub (annular_mean_limit hA hAB)
  rw [zero_sub] at h
  apply h.congr
  intro X
  rw [← sub_div]
  congr 1
  linarith only [centered_lag ⌊A * X⌋₊ ⌊B * X⌋₊ 1]

/-- Every linear reference profile fails by a fixed amount somewhere in the
first half period. The slope may be chosen after observing X. -/
theorem eventually_interval_error_lower {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℝ, ∃ r ∈ Icc (0 : ℝ) (Real.log X / 2),
      (B - A) / (2 * (1 + Real.pi)) < |spectralIntervalMass A B X r - m * r| := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (centered_one_limit hA hAB).eventually (gt_mem_nhds
      (show -(B - A) < -((B - A) / 2) by linarith))] with X hX hc
  intro m
  by_contra! hp
  have he := abs_centered_one_le_interval_error hX hp
  rw [show (1 + Real.pi) * ((B - A) / (2 * (1 + Real.pi))) = (B - A) / 2 by
    have h : 0 < 1 + Real.pi := by positivity
    field_simp] at he
  exact (not_lt_of_ge (abs_le.mp he).1) hc

/-- In particular, the proposed log-squared-radius bound of order
1 / (log X * log log X) fails at every sufficiently large X. -/
theorem eventually_log_sq_interval_counterexample {A B : ℝ}
    (hA : 0 < A) (hAB : A < B) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∃ r ∈ Icc (0 : ℝ) (Real.log X ^ 2),
      C / (Real.log X * Real.log (Real.log X)) <
        |spectralIntervalMass A B X r - 2 * (B - A) * r| := by
  have hc : 0 < (B - A) / (2 * (1 + Real.pi)) :=
    div_pos (sub_pos.mpr hAB) (by positivity)
  have ht : Tendsto (fun X : ℝ => C / (Real.log X * Real.log (Real.log X)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [eventually_interval_error_lower hA hAB,
    ht.eventually (gt_mem_nhds hc), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hx hC hL
  obtain ⟨r, hr, he⟩ := hx (2 * (B - A))
  exact ⟨r, ⟨hr.1, hr.2.trans (by nlinarith)⟩, hC.trans he⟩

end RiemannResearch.Analysis.LogarithmicPrimePairs
