import RiemannResearch.Analysis.ActualZeroAbelPairing
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing a cutoff for real-part recovery

The input is a bound for a signed height average.  The signal itself can
oscillate.  Additivity of the count controls every change across a short
interval, with all multiplicities retained.
-/
noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.SelectedStationary
open ActualZeroOrdinate

private theorem cutoff_subset {a b : ℝ} (hab : a ≤ b) : cutoff a ⊆ cutoff b := by
  intro z hz
  obtain ⟨hz, hp, ha⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨hz, hp, ha.trans hab⟩

theorem average_bound {f : ℂ → ℂ} {a B : ℝ}
    (ha : 0 < Ncount 0 a) (hf : ∀ z ∈ cutoff a, ‖f z‖ ≤ B) :
    ‖average a f‖ ≤ B := by
  rw [average, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < Ncount 0 a)]
  refine (ActualZeroOrdinate.norm_sum_le a f).trans ?_
  calc
    _ ≤ realSum a (fun _ => 1 * B) :=
      realSum_mono a _ _ fun z hz => by simpa using hf z hz
    _ = _ := by rw [realSum_mul_const a (fun _ => 1), realSum_one, mul_comm]

theorem increment_bound {f : ℂ → ℂ} {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : ∀ z ∈ cutoff b, ‖f z‖ ≤ B) :
    ‖ActualZeroOrdinate.sum b f - ActualZeroOrdinate.sum a f‖ ≤ (Ncount a b : ℝ) * B := by
  classical
  have hs := cutoff_subset hab
  unfold ActualZeroOrdinate.sum
  rw [← Finset.sum_sdiff_eq_sub hs]
  calc
    _ ≤ ∑ z ∈ cutoff b \ cutoff a, (zeroMult z : ℝ) * B := by
      refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hf z (mem_sdiff.mp hz).1) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub hs, ← Nat.cast_sum, ← Nat.cast_sum,
        ← count_eq_sum, ← count_eq_sum, Ncount_add ha hab, Nat.cast_add, add_sub_cancel_left]

theorem jump_identity {f : ℂ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : 0 < Ncount 0 a) :
    (average b f - average a f) * (Ncount 0 b : ℂ) =
      ActualZeroOrdinate.sum b f - ActualZeroOrdinate.sum a f -
        average a f * (Ncount a b : ℂ) := by
  have hb : 0 < Ncount 0 b := hN.trans_le (Ncount_mono le_rfl hab)
  have hc (t : ℝ) (ht : 0 < Ncount 0 t) :
      average t f * (Ncount 0 t : ℂ) = ActualZeroOrdinate.sum t f :=
    div_mul_cancel₀ _ (by exact_mod_cast ht.ne')
  rw [sub_mul, hc b hb, Ncount_add ha hab, Nat.cast_add, mul_add, hc a hN]
  ring

theorem jump_bound {f : ℂ → ℂ} {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : 0 < Ncount 0 a) (hf : ∀ z ∈ cutoff b, ‖f z‖ ≤ B) :
    |(average b f).re - (average a f).re| * (Ncount 0 b : ℝ) ≤
      2 * B * (Ncount a b : ℝ) := by
  calc
    _ ≤ ‖average b f - average a f‖ * (Ncount 0 b : ℝ) :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
    _ = ‖(average b f - average a f) * (Ncount 0 b : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    _ ≤ (Ncount a b : ℝ) * B + B * (Ncount a b : ℝ) := by
      rw [jump_identity ha hab hN]
      refine (norm_sub_le _ _).trans (add_le_add (increment_bound ha hab hf) ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (average_bound hN fun z hz =>
        hf z (cutoff_subset hab hz)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- No interval of length one can skip a complete rounding cell. -/
theorem local_jump {f : ℂ → ℂ} {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hN : 0 < Ncount 0 U) (hf : ∀ z ∈ cutoff (2 * U), ‖f z‖ ≤ B)
    (hc : ∀ t ∈ Set.Icc U (2 * U), 2 * B * (Ncount t (t + 1) : ℝ) < (Ncount 0 U : ℝ))
    {a b : ℝ} (ha : a ∈ Set.Icc U (2 * U)) (hb : b ∈ Set.Icc U (2 * U))
    (hab : a ≤ b) (hd : b ≤ a + 1) : |(average b f).re - (average a f).re| < 1 := by
  have h := jump_bound (hU.trans ha.1) hab (hN.trans_le (Ncount_mono le_rfl ha.1))
    (f := f) (B := B) (fun z hz => hf z (cutoff_subset hb.2 hz))
  have hle : (Ncount a b : ℝ) ≤ Ncount a (a + 1) := by
    exact_mod_cast Ncount_mono (a := a) le_rfl hd
  have hpos : (Ncount 0 U : ℝ) ≤ Ncount 0 b := by
    exact_mod_cast Ncount_mono (a := 0) le_rfl hb.1
  by_contra! hn
  have hl := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) (Ncount 0 b))
  linarith only [h, hl, hpos, hc a ha, mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * B by positivity)]

/-- A signed average can be used despite the lack of continuity. -/
theorem side_of_no_round {M : ℝ → ℝ} {U : ℝ} {d : ℕ}
    (hj : ∀ a ∈ Set.Icc U (2 * U), ∀ b ∈ Set.Icc U (2 * U), a ≤ b → b ≤ a + 1 → |M b - M a| < 1)
    (hmiss : ∀ t ∈ Set.Icc U (2 * U), round (M t) ≠ (d : ℤ)) :
    (∀ t ∈ Set.Icc U (2 * U), M t ≤ (d : ℝ) - 1 / 2) ∨
      (∀ t ∈ Set.Icc U (2 * U), (d : ℝ) + 1 / 2 ≤ M t) := by
  have hout (t : ℝ) (ht : t ∈ Set.Icc U (2 * U)) :
      M t ≤ (d : ℝ) - 1 / 2 ∨ (d : ℝ) + 1 / 2 ≤ M t := by
    by_contra! h
    apply hmiss t ht
    rw [round_eq_iff, Set.mem_Ico]
    push_cast
    constructor <;> linarith [h.1, h.2]
  have prop (n : ℕ) : ∀ t ∈ Set.Icc U (2 * U), t ≤ U + n →
      (M t ≤ (d : ℝ) - 1 / 2 ↔ M U ≤ (d : ℝ) - 1 / 2) := by
    induction n with
    | zero =>
      intro t ht h
      have : t = U := le_antisymm (by simpa using h) ht.1
      rw [this]
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ] at h
      rcases le_total t (U + n) with htn | hnt
      · exact ih t ht htn
      have hu : U + n ∈ Set.Icc U (2 * U) :=
        ⟨le_add_of_nonneg_right (Nat.cast_nonneg n), hnt.trans ht.2⟩
      have hj' := abs_lt.mp (hj _ hu _ ht hnt (by linarith))
      rw [← ih _ hu le_rfl]
      constructor
      · intro hlow
        rcases hout _ hu with h1 | h2
        · exact h1
        · linarith [hj'.1]
      · intro hlow
        rcases hout _ ht with h1 | h2
        · exact h1
        · linarith [hj'.2]
  obtain ⟨n, hn⟩ := exists_nat_gt U
  by_cases hu : M U ≤ (d : ℝ) - 1 / 2
  · exact Or.inl (fun t ht => (prop n t ht (by linarith [ht.2])).mpr hu)
  · exact Or.inr (fun t ht => (hout t ht).resolve_left
      (fun h => hu ((prop n t ht (by linarith [ht.2])).mp h)))

/-- A finite positive weighted sum over cutoffs, with total weight one. -/
theorem select_round {f : ℂ → ℂ} {U B : ℝ} {d : ℕ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hN : 0 < Ncount 0 U) (hf : ∀ z ∈ cutoff (2 * U), ‖f z‖ ≤ B)
    (hc : ∀ t ∈ Set.Icc U (2 * U), 2 * B * (Ncount t (t + 1) : ℝ) < (Ncount 0 U : ℝ))
    (s : Finset ℝ) (w : ℝ → ℝ) (hs : ∀ t ∈ s, t ∈ Set.Icc U (2 * U))
    (hw : ∀ t ∈ s, 0 ≤ w t) (hw1 : ∑ t ∈ s, w t = 1)
    (hmean : |(∑ t ∈ s, w t * (average t f).re) - (d : ℝ)| < 1 / 2) :
    ∃ t ∈ Set.Icc U (2 * U), round (average t f).re = (d : ℤ) := by
  by_contra! hmiss
  rcases side_of_no_round (M := fun t => (average t f).re)
      (fun _ ha _ hb => local_jump hU hB hN hf hc ha hb) hmiss with hl | hr
  · have h : (∑ t ∈ s, w t * (average t f).re) ≤
        ∑ t ∈ s, w t * ((d : ℝ) - 1 / 2) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hl t (hs t ht)) (hw t ht)
    rw [← sum_mul, hw1, one_mul] at h
    linarith [(abs_lt.mp hmean).1]
  · have h : (∑ t ∈ s, w t * ((d : ℝ) + 1 / 2)) ≤
        ∑ t ∈ s, w t * (average t f).re :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hr t (hs t ht)) (hw t ht)
    rw [← sum_mul, hw1, one_mul] at h
    linarith [(abs_lt.mp hmean).2]

open MeasureTheory

/-- Signed integral input, before dividing by the integral of the zero count. -/
theorem select_round_integral {f : ℂ → ℂ} {U B : ℝ} {d : ℕ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hN : 0 < Ncount 0 U) (hf : ∀ z ∈ cutoff (2 * U), ‖f z‖ ≤ B)
    (hc : ∀ t ∈ Set.Icc U (2 * U), 2 * B * (Ncount t (t + 1) : ℝ) < (Ncount 0 U : ℝ))
    (hi : IntervalIntegrable
      (fun t => (Ncount 0 t : ℝ) * ((average t f).re - d)) volume U (2 * U))
    (hmean : |∫ t in U..(2 * U), (Ncount 0 t : ℝ) * ((average t f).re - d)| <
      U * (Ncount 0 U : ℝ) / 2) :
    ∃ t ∈ Set.Icc U (2 * U), round (average t f).re = (d : ℤ) := by
  by_contra! hmiss
  have hu : U ≤ 2 * U := by linarith
  have hle (t : ℝ) (ht : t ∈ Set.Icc U (2 * U)) : (Ncount 0 U : ℝ) ≤ Ncount 0 t := by
    exact_mod_cast Ncount_mono (a := 0) le_rfl ht.1
  rcases side_of_no_round (M := fun t => (average t f).re)
      (fun _ ha _ hb => local_jump hU hB hN hf hc ha hb) hmiss with hl | hr
  · have h : (∫ t in U..(2 * U), (Ncount 0 t : ℝ) * ((average t f).re - d)) ≤
        ∫ _t in U..(2 * U), -(Ncount 0 U : ℝ) / 2 := by
      apply intervalIntegral.integral_mono_on hu hi intervalIntegrable_const
      intro t ht
      have he := mul_le_mul_of_nonneg_left (hl t ht) (Nat.cast_nonneg (α := ℝ) (Ncount 0 t))
      linarith only [he, hle t ht]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, (abs_lt.mp hmean).1]
  · have h : (∫ _t in U..(2 * U), (Ncount 0 U : ℝ) / 2) ≤
        ∫ t in U..(2 * U), (Ncount 0 t : ℝ) * ((average t f).re - d) := by
      apply intervalIntegral.integral_mono_on hu intervalIntegrable_const hi
      intro t ht
      have he := mul_le_mul_of_nonneg_left (hr t ht) (Nat.cast_nonneg (α := ℝ) (Ncount 0 t))
      linarith only [he, hle t ht]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, (abs_lt.mp hmean).2]

open Filter

/-- The unit-interval condition holds uniformly once U dominates B by
a sufficiently large constant.  This part uses only zero counting. -/
theorem eventual_local_condition :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, 0 ≤ U ∧ 0 < Ncount 0 U ∧
      ∀ B : ℝ, 0 ≤ B → C * B < U → ∀ t ∈ Set.Icc U (2 * U),
        2 * B * (Ncount t (t + 1) : ℝ) < (Ncount 0 U : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  obtain ⟨K, hK, hk⟩ := local_zero_count
  have hK0 : 0 < K := by linarith
  refine ⟨4 * K / c, by positivity, ?_⟩
  filter_upwards [hcount, eventually_count_pos, eventually_ge_atTop (3 : ℝ)] with U hu hN hU
  refine ⟨by linarith, hN, ?_⟩
  intro B hB hBU t ht
  have hlog : Real.log (|t| + 3) ≤ 2 * Real.log U := by
    have hp : 0 ≤ t := by linarith [ht.1]
    rw [abs_of_nonneg hp]
    have hs : t + 3 ≤ U^2 := by nlinarith [ht.2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hs
  have hsmall : 4 * K * B < c * U := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hBU
    linarith
  calc
    _ ≤ 2 * B * (K * (2 * Real.log U)) :=
      mul_le_mul_of_nonneg_left ((hk t).trans (mul_le_mul_of_nonneg_left hlog hK0.le))
        (by positivity)
    _ = 4 * K * B * Real.log U := by ring
    _ < c * U * Real.log U := mul_lt_mul_of_pos_right hsmall (Real.log_pos (by linarith))
    _ ≤ _ := hu

/-- Exact unnormalised error, retaining every multiplicity. -/
theorem weighted_error (f : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < Ncount 0 t) :
    (Ncount 0 t : ℝ) * ((average t f).re - d) =
      ∑ z ∈ cutoff t, (zeroMult z : ℝ) * ((f z).re - d) := by
  have hz : (Ncount 0 t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h : (average t f - (d : ℂ)) * (Ncount 0 t : ℂ) =
      ActualZeroOrdinate.sum t (fun z => f z - (1 : ℂ) * d) := by
    rw [ActualZeroOrdinate.sum_sub t f (fun _ => 1 * (d : ℂ)),
      ActualZeroOrdinate.sum_mul_const t (fun _ => 1), ActualZeroOrdinate.sum_one,
      sub_mul, ActualZeroOrdinate.average, div_mul_cancel₀ _ hz, mul_comm (d : ℂ)]
  have he := congrArg Complex.re h
  simp only [ActualZeroOrdinate.sum, Complex.re_sum, Complex.mul_re, Complex.sub_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, one_mul] at he
  rw [mul_comm]
  exact he

/-- Actual height sums are finite step functions, hence integrable on the window. -/
theorem weighted_integrable (f : ℂ → ℂ) (d : ℕ) {U : ℝ}
    (hU : 0 ≤ U) (hN : 0 < Ncount 0 U) :
    IntervalIntegrable (fun t => (Ncount 0 t : ℝ) * ((average t f).re - d)) volume U (2 * U) := by
  classical
  have hu : U ≤ 2 * U := by linarith
  let g (z : ℂ) := (Set.Ici z.im).indicator
    (fun _ : ℝ => (zeroMult z : ℝ) * ((f z).re - d))
  have hi (z : ℂ) : IntervalIntegrable (g z) volume U (2 * U) := by
    have h : IntervalIntegrable (fun _ : ℝ => (zeroMult z : ℝ) * ((f z).re - d)) volume U (2 * U) :=
      intervalIntegrable_const
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp h).indicator measurableSet_Ici)
  have hs : IntervalIntegrable (∑ z ∈ cutoff (2 * U), g z) volume U (2 * U) :=
    IntervalIntegrable.sum _ (fun z _ => hi z)
  apply hs.congr
  intro t ht
  rw [Set.uIoc_of_le hu] at ht
  have hp := hN.trans_le (Ncount_mono (a := 0) le_rfl ht.1.le)
  dsimp only
  rw [Finset.sum_apply, weighted_error f d hp, ActualZeroAbelPairing.cutoff_eq_filter ht.2,
    Finset.sum_filter]
  simp [g, Set.indicator]

/-- If the signal and the signed integral are controlled on a scale S,
one constant works for all S ≥ 1, all signals and all target counts. -/
theorem select_at_scale (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, K ≤ C ∧ ∀ (S U : ℝ), 1 ≤ S → C * S ≤ U →
      ∀ (f : ℂ → ℂ) (d : ℕ), (∀ z ∈ cutoff (2 * U), ‖f z‖ ≤ K * S) →
        |∫ t in U..(2 * U), (Ncount 0 t : ℝ) * ((average t f).re - d)| ≤
          K * S * U * Real.log U →
        ∃ t ∈ Set.Icc U (2 * U), round (average t f).re = (d : ℤ) := by
  obtain ⟨A, hA, hlocal⟩ := eventual_local_condition
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  obtain ⟨U₀, hu₀⟩ := eventually_atTop.mp (hlocal.and hcount)
  let C := max (max (U₀ + 2) 2) (max K (max (A * K + 1) (2 * K / c + 1)))
  have hlo : max (U₀ + 2) 2 ≤ C := le_max_left _ _
  have hhi : max K (max (A * K + 1) (2 * K / c + 1)) ≤ C := le_max_right _ _
  have hC2 : 2 ≤ C := (le_max_right _ _).trans hlo
  have hC0 : U₀ + 2 ≤ C := (le_max_left _ _).trans hlo
  have hC1 : max (A * K + 1) (2 * K / c + 1) ≤ C := (le_max_right _ _).trans hhi
  have hCA : A * K < C := by linarith [(le_max_left _ _).trans hC1]
  have hCc : 2 * K / c < C := by linarith [(le_max_right _ _).trans hC1]
  refine ⟨C, (le_max_left _ _).trans hhi, ?_⟩
  intro S U hS hU f d hf hmean
  have hS0 : 0 < S := by linarith
  have hCU : C ≤ U := (le_mul_of_one_le_right (by linarith : 0 ≤ C) hS).trans hU
  have hU1 : 1 < U := by linarith
  obtain ⟨⟨hu, hN, hj⟩, hn⟩ := hu₀ U (by linarith)
  have hsmall : A * (K * S) < U := by
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hCA hS0).trans_le hU
  refine select_round_integral hu (by positivity : 0 ≤ K * S) hN hf
    (hj (K * S) (by positivity) hsmall) (weighted_integrable f d hu hN) ?_
  have hh := (mul_lt_mul_of_pos_right hCc hS0).trans_le hU
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hh
  have hlog : 0 < Real.log U := Real.log_pos hU1
  have hU0 : 0 < U := by linarith
  refine hmean.trans_lt ?_
  linarith only [mul_lt_mul_of_pos_right hh (show 0 < U * Real.log U by positivity),
    mul_le_mul_of_nonneg_left hn hU0.le]

end RiemannResearch.Analysis.SelectedStationary
