import RiemannResearch.Analysis.SineVoidInterval
import RiemannResearch.Analysis.SineFredholmSmallWidth
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Recovering intensity from single-window avoidance

On the ordered configuration space, the number of occupied mesh cells in
`(0,1]` is eventually the exact count, pointwise. Fatou's lemma and the
reverse pointwise bound identify its expectation without any prior moment
assumption. The sine Fredholm estimate then fixes the normalization.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint
open RiemannResearch.Analysis.PrimeCountingWindow

namespace VoidMesh

private def hit (n : ℕ) (i : ℤ) : Set Config :=
  (void (Ioc (((i : ℝ) - 1) / n) ((i : ℝ) / n)))ᶜ

private theorem measurable_hit (n : ℕ) (i : ℤ) : MeasurableSet (hit n i) :=
  (measurableSet_void measurableSet_Ioc).compl

private def occupied (n : ℕ) (x : Config) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Ioc (0 : ℤ) (n : ℤ), (hit n i).indicator (1 : Config → ℝ≥0∞) x

private theorem measurable_occupied (n : ℕ) : Measurable (occupied n) :=
  Finset.measurable_fun_sum (f := fun i => (hit n i).indicator (1 : Config → ℝ≥0∞))
    _ fun i _ => measurable_one.indicator (measurable_hit n i)

private def tag (n : ℕ) (x : Config) (j : ℕ) : ℤ :=
  ⌈pos x ((j : ℤ) + 1) * (n : ℝ)⌉

private theorem occupied_eq {n : ℕ} (hn : 0 < n) (x : Config) :
    occupied n x = (((Finset.range (count x)).image (tag n x)).card : ℝ≥0∞) := by
  classical
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (Finset.Ioc (0 : ℤ) (n : ℤ)).filter (fun i => x ∈ hit n i) =
      (Finset.range (count x)).image (tag n x) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hi,hi'⟩,hx⟩
      have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
      have h₂ : (i : ℝ) ≤ n := by exact_mod_cast hi'
      obtain ⟨k,hk⟩ := not_forall.mp (show ¬ ∀ k, pos x k ∉
        Ioc (((i : ℝ) - 1) / n) ((i : ℝ) / n) from hx)
      obtain ⟨hl,hu⟩ := not_not.mp hk
      have hw : pos x k ∈ Ioc 0 1 :=
        ⟨lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr h₁) hp.le) hl,
          hu.trans ((div_le_iff₀ hp).mpr (by simpa using h₂))⟩
      have hk' : 0 < k := x.property.1.lt_iff_lt.mp (x.property.2.1.trans_lt hw.1)
      let j := (k-1).toNat
      have hj : (j : ℤ) + 1 = k := by dsimp [j]; omega
      refine ⟨j, Finset.mem_range.mpr ((mem_window_iff x j).mp (hj.symm ▸ hw)), ?_⟩
      rw [tag, hj, Int.ceil_eq_iff]
      exact ⟨(div_lt_iff₀ hp).mp hl, (le_div_iff₀ hp).mp hu⟩
    · rintro ⟨j,hj,rfl⟩
      have hw := (mem_window_iff x j).mpr (Finset.mem_range.mp hj)
      have ht := Int.ceil_eq_iff.mp (show ⌈pos x ((j : ℤ)+1) * (n : ℝ)⌉ = tag n x j from rfl)
      have hl : (0 : ℝ) < tag n x j := (mul_pos hw.1 hp).trans_le ht.2
      have hu : (tag n x j : ℝ) < (n : ℝ) + 1 := by
        linarith [ht.1, mul_le_mul_of_nonneg_right hw.2 hp.le]
      have hu' : tag n x j < (n : ℤ) + 1 := by exact_mod_cast hu
      refine ⟨⟨by exact_mod_cast hl, by omega⟩, ?_⟩
      intro h
      exact h ((j : ℤ)+1) ⟨(div_lt_iff₀ hp).mpr ht.1, (le_div_iff₀ hp).mpr ht.2⟩
  rw [← he]
  simp only [occupied, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

private theorem occupied_le (n : ℕ) (x : Config) : occupied n x ≤ (count x : ℝ≥0∞) := by
  by_cases hn : 0 < n
  · rw [occupied_eq hn]
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_range (count x)).le :
      ((Finset.range (count x)).image (tag n x)).card ≤ count x)
  · have : n = 0 := by omega
    simp [this, occupied]

private theorem occupied_limit (x : Config) :
    Tendsto (fun n => occupied n x) atTop (𝓝 (count x : ℝ≥0∞)) := by
  let t := Finset.range (count x)
  have hi : ∀ᶠ n : ℕ in atTop, ∀ j ∈ t, ∀ k ∈ t, tag n x j = tag n x k → j = k := by
    refine (Finset.eventually_all t).mpr fun j _ => (Finset.eventually_all t).mpr fun k _ => ?_
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    have hd : 0 < dist (pos x ((j : ℤ)+1)) (pos x ((k : ℤ)+1)) :=
      dist_pos.mpr (x.property.1.injective.ne (by omega))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 / dist (pos x ((j : ℤ)+1)) (pos x ((k : ℤ)+1))))] with n hn
    intro h
    have hn' := (div_lt_iff₀ hd).mp hn
    have hj := Int.ceil_eq_iff.mp (show ⌈pos x ((j : ℤ)+1) * (n : ℝ)⌉ = tag n x k from h)
    have hk := Int.ceil_eq_iff.mp (show ⌈pos x ((k : ℤ)+1) * (n : ℝ)⌉ = tag n x k from rfl)
    rw [Real.dist_eq] at hn'
    rcases le_total (pos x ((k : ℤ)+1)) (pos x ((j : ℤ)+1)) with hjk | hjk
    · rw [abs_of_nonneg (sub_nonneg.mpr hjk)] at hn'
      exfalso
      linarith [hj.2,hk.1]
    · rw [abs_of_nonpos (sub_nonpos.mpr hjk)] at hn'
      exfalso
      linarith [hj.1,hk.2]
  apply tendsto_const_nhds.congr'
  filter_upwards [hi, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hin : Set.InjOn (tag n x) ↑t := fun i h₁ j h₂ => hn i h₁ j h₂
  rw [occupied_eq hn', Finset.card_image_of_injOn hin, Finset.card_range]

private theorem expected_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - sineFredholmVoid (n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let C := (Real.pi ^ 2 / 3) * Real.exp (Real.pi ^ 2 / 3)
  have hc := (hi.pow 3).const_mul C
  rw [zero_pow (by decide : 3 ≠ 0), mul_zero] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h₁
  have h := sineFredholmVoid_sub_linear_bound (inv_pos.mpr hp) (inv_le_one_of_one_le₀ h₁)
  rw [Real.norm_eq_abs, show (n : ℝ) * (1 - sineFredholmVoid (n : ℝ)⁻¹) - 1 =
    -((n : ℝ) * (sineFredholmVoid (n : ℝ)⁻¹ - (1 - (n : ℝ)⁻¹))) by field_simp; ring,
    abs_neg, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  change (n : ℝ) * (C * (n : ℝ)⁻¹ ^ 4) = C * (n : ℝ)⁻¹ ^ 3
  field_simp

private theorem expected {P : Measure Config} [IsProbabilityMeasure P]
    (h : ∀ W : Window, P.real (void W.carrier) = windowSeries W.uniform W.length) (n : ℕ) :
    (∫⁻ x, occupied n x ∂P) = ENNReal.ofReal ((n : ℝ) * (1 - sineFredholmVoid (n : ℝ)⁻¹)) := by
  have he (i : ℤ) : (∫⁻ x, (hit n i).indicator (1 : Config → ℝ≥0∞) x ∂P) =
      ENNReal.ofReal (1 - sineFredholmVoid (n : ℝ)⁻¹) := by
    rw [lintegral_indicator_one (measurable_hit n i), ← ofReal_measureReal (measure_ne_top P _),
      hit, measureReal_compl (measurableSet_void measurableSet_Ioc), probReal_univ,
      interval_of_single h, show (i : ℝ) / n - ((i : ℝ) - 1) / n = (n : ℝ)⁻¹ by ring]
  unfold occupied
  rw [lintegral_finsetSum _ (f := fun i => (hit n i).indicator (1 : Config → ℝ≥0∞))
    (fun i _ => measurable_one.indicator (measurable_hit n i))]
  simp only [he, Finset.sum_const, Int.card_Ioc, sub_zero, Int.toNat_natCast,
    nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

end VoidMesh

open VoidMesh in
/-- An ordinary law with the correct single-window gaps has unit intensity.
No pair-window identity or moment assumption is needed. -/
theorem intensity_of_single {P : Measure Config} [IsProbabilityMeasure P]
    (h : ∀ W : Window, P.real (void W.carrier) = windowSeries W.uniform W.length) :
    (∫⁻ x, (count x : ℝ≥0∞) ∂P) = 1 := by
  have hl : Tendsto (fun n => ∫⁻ x, occupied n x ∂P) atTop (𝓝 1) := by
    simpa only [expected h, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal expected_limit
  refine le_antisymm ?_ (le_of_tendsto hl (Eventually.of_forall fun n =>
    lintegral_mono (occupied_le n)))
  calc
    (∫⁻ x, (count x : ℝ≥0∞) ∂P) = ∫⁻ x, liminf (fun n => occupied n x) atTop ∂P :=
      lintegral_congr fun x => (occupied_limit x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, occupied n x ∂P) atTop := lintegral_liminf_le measurable_occupied
    _ = 1 := hl.liminf_eq

end RiemannResearch.Probability.OrderedPalm
