import RiemannResearch.Analysis.PrescribedHardyDescendants
import RiemannResearch.Analysis.HardySignPairBudget
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixing one child of a pair of Hardy sign changes

Starting from the two single-window moment bounds in HardySignPairBudget,
we select the first child exactly, translate the other within a controlled
neighborhood and account for the endpoints of the height interval.
The theorem does not select the central child in the second window.
The external analytic input is described in THEOREM_CATALOG_PAIRED_HARDY_20261226.md.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap

/-- One prescribed child is fixed. The other lies at an integer shift
of magnitude strictly less than the number of children. -/
def nearby (a b δ T : ℝ) (n : ℕ) : Set ℝ :=
  {t | charge (window T t a (a + δ)) = 1 ∧
    ∃ r : ℤ, |r| < (n : ℤ) ∧
      charge (window T t (b + r * δ) (b + r * δ + δ)) = 1}

theorem odd_child {T δ : ℝ} {n : ℕ} (hp : 1 ≤ unfoldingScale T)
    (hd : 0 < δ) (hn : (n : ℝ) * δ = 7 / 8) (a t : ℝ) (h : charge (countAt a T t) = 1) :
    ∃ i < n, charge (window T t (a + i * δ) (a + i * δ + δ)) = 1 := by
  let y (i : ℕ) := t + (a + i * δ) / unfoldingScale T
  have hy : Monotone y := by
    intro i j hij
    have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right hr hd.le) a) (by linarith)) t
  have hb := charge_subdivision y hy n
  have hh : charge (Ncount (y 0) (y n)) = 1 := by simpa [y,hn,countAt] using h
  rw [hh] at hb
  by_contra! hf
  have hz : (∑ i ∈ Finset.range n, charge (Ncount (y i) (y (i + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply (charge_cases _).resolve_right
    have he : y (i + 1) = t + (a + i * δ + δ) / unfoldingScale T := by
      dsimp [y]
      push_cast
      ring
    rw [he]
    exact hf i (Finset.mem_range.mp hi)
  linarith

theorem shift_child (a b δ T t : ℝ) (i j : ℕ) (n : ℕ) (hi : i < n) (hj : j < n)
    (ha : charge (window T t (a + i * δ) (a + i * δ + δ)) = 1)
    (hb : charge (window T t (b + j * δ) (b + j * δ + δ)) = 1) :
    t + i * δ / unfoldingScale T ∈ nearby a b δ T n := by
  have he (c d : ℝ) : window T (t + i * δ / unfoldingScale T) c d =
      window T t (c + i * δ) (d + i * δ) := by
    unfold window
    congr 1 <;> ring
  refine ⟨?_,(j : ℤ) - i,by rw [abs_lt]; omega,?_⟩
  · rw [he,show a + δ + i * δ = a + i * δ + δ by ring]
    exact ha
  · rw [he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      show b + ((j : ℝ) - i) * δ + i * δ = b + j * δ by ring,
      show b + ((j : ℝ) - i) * δ + δ + i * δ = b + j * δ + δ by ring]
    exact hb

theorem translated_mass_le (T c : ℝ) (hT : 0 < T) (A : Set ℝ) :
    (heightMeasure T).real ((fun t => t + c) ⁻¹' (A ∩ Ioo T (2 * T))) ≤
      (heightMeasure T).real A := by
  let _ := heightMeasure_probability hT
  apply ENNReal.toReal_mono (measure_ne_top _ A)
  rw [heightMeasure, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo,
    smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((measure_mono inter_subset_left).trans_eq
    (measure_preimage_add_right volume c (A ∩ Ioo T (2 * T)))) bot_le

theorem end_mass_le {T : ℝ} (hT : 0 < T) :
    (heightMeasure T).real (Icc (2 * T - 1) (2 * T)) ≤ T⁻¹ := by
  let _ := heightMeasure_probability hT
  have he : heightMeasure T (Icc (2 * T - 1) (2 * T)) ≤ ENNReal.ofReal T⁻¹ := by
    rw [heightMeasure, Measure.smul_apply, Measure.restrict_apply' measurableSet_Ioo,
      smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le).trans ?_
    rw [Real.volume_Icc, sub_sub_cancel, ENNReal.ofReal_one, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem parent_le_nearby (a b δ T : ℝ) (n : ℕ) (hT : 0 < T)
    (hp : 1 ≤ unfoldingScale T) (hd : 0 < δ) (hn : (n : ℝ) * δ = 7 / 8) :
    (∫ t, charge (countAt a T t) * charge (countAt b T t) ∂heightMeasure T) ≤
      T⁻¹ + n * (heightMeasure T).real (nearby a b δ T n) := by
  let _ := heightMeasure_probability hT
  let A := nearby a b δ T n
  let B (i : ℕ) := (fun t : ℝ => t + i * δ / unfoldingScale T) ⁻¹' (A ∩ Ioo T (2 * T))
  let D := Icc (2 * T - 1) (2 * T)
  have ht : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) := by
    rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    exact ae_restrict_mem measurableSet_Ioo
  refine le_trans (mean_le_event (A := D ∪ ⋃ i ∈ Finset.range n, B i) ?_) ?_
  · filter_upwards [ht] with t ht' hc
    rcases charge_cases (countAt a T t) with ha|ha
    · rw [ha, zero_mul] at hc
      exact (lt_irrefl _ hc).elim
    rcases charge_cases (countAt b T t) with hb|hb
    · rw [hb, mul_zero] at hc
      exact (lt_irrefl _ hc).elim
    refine ⟨?_,by rw [ha,hb,one_mul]⟩
    by_cases hx : 2 * T - 1 ≤ t
    · exact Or.inl ⟨hx,ht'.2.le⟩
    obtain ⟨i,hi,hi'⟩ := odd_child hp hd hn a t ha
    obtain ⟨j,hj,hj'⟩ := odd_child hp hd hn b t hb
    refine Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,
      shift_child a b δ T t i j n hi hj hi' hj',?_⟩⟩)
    have hp' : 0 < unfoldingScale T := by linarith
    have h1 : 0 ≤ i * δ / unfoldingScale T := by positivity
    have h2 : i * δ / unfoldingScale T < 1 := by
      rw [div_lt_iff₀ hp']
      have hi'' : (i : ℝ) < n := by exact_mod_cast hi
      linarith [mul_lt_mul_of_pos_right hi'' hd]
    exact ⟨by linarith [ht'.1],by linarith⟩
  · refine (measureReal_union_le D _).trans (add_le_add (end_mass_le hT) ?_)
    refine (measureReal_biUnion_finset_le (Finset.range n) B).trans ?_
    have hle : (∑ i ∈ Finset.range n, (heightMeasure T).real (B i)) ≤
        ∑ _i ∈ Finset.range n, (heightMeasure T).real A :=
      Finset.sum_le_sum fun i _ => translated_mass_le T (i * δ / unfoldingScale T) hT A
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hle

/-- Fix the first child exactly and the second up to fewer than n integer
shifts. The analytic hypotheses are two marginal second moments only. -/
theorem nearby_lower (a b δ : ℝ) (n : ℕ)
    (hd : 0 < δ) (hn : (n : ℝ) * δ = 7 / 8) (ha : SecondMoment a) (hb : SecondMoment b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      191 / 1440 - ε ≤ n * (heightMeasure T).real (nearby a b δ T n) := by
  intro ε hε
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually (eventually_ge_atTop 1),
    (show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero
      ).eventually_lt_const (half_pos hε),
    hardy_pair_lower a b ha hb _ (half_pos hε), flipAt_eq a, flipAt_eq b]
    with T hT hp hsmall h h1 h2
  have he : (∫ t, flipAt a T t * flipAt b T t ∂heightMeasure T) =
      ∫ t, charge (countAt a T t) * charge (countAt b T t) ∂heightMeasure T := by
    apply integral_congr_ae
    filter_upwards [h1,h2] with t ht ht'
    exact congrArg₂ (· * ·) ht ht'
  rw [he] at h
  linarith [parent_le_nearby a b δ T n hT hp hd hn]

theorem dyadic_nearby_lower (a b : ℝ) (m : ℕ) (ha : SecondMoment a) (hb : SecondMoment b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (191 / 1260 - ε) * width (m + 3) ≤
        (heightMeasure T).real (nearby a b (width (m + 3)) T (7 * 2 ^ m)) := by
  intro ε hε
  have hn : (↑(7 * 2 ^ m : ℕ) : ℝ) * width (m + 3) = 7 / 8 := by
    unfold width
    push_cast
    rw [pow_add,div_pow,one_pow]
    field_simp
    <;> ring
  filter_upwards [nearby_lower a b _ _ (width_pos _) hn ha hb (7 / 8 * ε)
    (by positivity)] with T ht
  apply le_of_mul_le_mul_left _ (show 0 < (↑(7 * 2 ^ m : ℕ) : ℝ) by positivity)
  rw [mul_left_comm,hn]
  linarith

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
