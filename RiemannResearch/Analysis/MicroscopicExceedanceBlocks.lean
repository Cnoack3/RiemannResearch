import RiemannResearch.Analysis.MicroscopicStripCrowding
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy
import Mathlib.Tactic

/-!
# Count exceedances on a dyadic block

The upper cutoff T can cut through the current block. We use the
almost-everywhere count identity only inside its support. Two end
intervals are charged by length. Above the strip range the local
unit count makes the indicator vanish.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.MicroscopicCountTail
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance VerticalDisk

def exceed (T h y : ℝ) := {t : ℝ | y < actualWindowCount T h t}

def hit (T h y : ℝ) := (exceed T h y).indicator (fun _ => (1 : ℝ))

theorem measurable_exceed (T h y : ℝ) : MeasurableSet (exceed T h y) :=
  measurableSet_lt measurable_const (actual_count_measurable T h)

theorem exceed_support (T h : ℝ) {y : ℝ} (hy : 0 ≤ y) : exceed T h y ⊆ Ioc 0 T := by
  intro t ht
  by_contra hnot
  have hs : actualWindowCount T h t * pulse 0 T t = actualWindowCount T h t :=
    windowCount_mul_support _ _ _ _ _
  have hz : actualWindowCount T h t = 0 := by simpa [pulse, hnot] using hs.symm
  exact (not_lt.mpr (hz.le.trans hy)) ht

theorem hit_integrable (T h : ℝ) {y : ℝ} (hy : 0 ≤ y) : Integrable (hit T h y) := by
  apply (integrable_indicator_iff (measurable_exceed T h y)).mpr
  exact integrableOn_const (ne_of_lt ((measure_mono (exceed_support T h hy)).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)))

theorem hit_bounds (T h y t : ℝ) : 0 ≤ hit T h y t ∧ hit T h y t ≤ 1 := by
  unfold hit Set.indicator
  split <;> norm_num

theorem hit_integral (T h : ℝ) {y : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, hit T h y t) = volume.real (exceed T h y) := by
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc,
    hit, Set.indicator_indicator, Set.inter_eq_self_of_subset_right (exceed_support T h hy),
    integral_indicator_const _ (measurable_exceed T h y), smul_eq_mul, mul_one]

theorem ae_hit_count (T h : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ t : ℝ, t ∈ exceed T h y → t ∈ Ioc 0 T ∧ y < (Ncount t (t+h):ℝ) := by
  filter_upwards [ae_actualWindowCount_eq_count_min T h] with t ht
  intro he
  have hm := exceed_support T h hy he
  refine ⟨hm, ?_⟩
  change y < actualWindowCount T h t at he
  rw [ht hm] at he
  exact he.trans_le (Nat.cast_le.mpr (Ncount_mono (a:=t) (c:=t) le_rfl (min_le_right _ _)))

theorem hit_unit (T h a b : ℝ) {y : ℝ} (hy : 0 ≤ y) (hab : b-a = 1) :
    (∫ t in a..b, hit T h y t) ≤ 1 := by
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on (by linarith : a ≤ b)
    (hit_integrable T h hy).intervalIntegrable hi (fun t _ => (hit_bounds T h y t).2)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, hab, one_mul]

theorem hit_empty {T h y a b : ℝ} (hy : 0 ≤ y) (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, t ∈ Ioc 0 T → (Ncount t (t+h):ℝ) ≤ y) :
    (∫ t in a..b, hit T h y t) ≤ 0 := by
  have hi : IntervalIntegrable (fun _ => (0:ℝ)) volume a b := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_ae_restrict hab
    (hit_integrable T h hy).intervalIntegrable hi ?_).trans_eq (by simp)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [ae_hit_count T h hy] with t ht hx'
  have hn : t ∉ exceed T h y := fun he => (not_lt.mpr (hx t hx' (ht he).1)) (ht he).2
  exact le_of_eq (Set.indicator_of_notMem hn _)

theorem hit_block :
    ∃ D P : ℝ, 1 ≤ D ∧ 0 < P ∧ ∀ᶠ S : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → ∀ T h : ℝ, h ≤ 1 → (S/2 ≤ T → h ≤ (k:ℝ)/Real.log S) →
        (∫ t in S/2..S, hit T h (D*k) t) ≤ P*S*Real.exp (-(k:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := local_zero_count
  obtain ⟨B,hB,hb⟩ := strip_crowding
  let D := max 30001 (192*C)
  have hd : 30001 ≤ D := le_max_left _ _
  have hd' : 192*C ≤ D := le_max_right _ _
  have hd0 : 0 < D := by linarith
  refine ⟨D,B+2,by linarith,by positivity,?_⟩
  filter_upwards [hb, eventually_ge_atTop (8:ℝ)] with S hs hS
  intro k hk T h hh hw
  have hl := Real.log_pos (show 1 < S by linarith)
  have hS0 : 0 < S := by linarith
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hy : 0 ≤ D * k := by positivity
  have hz : 0 ≤ (B+2) * S * Real.exp (-(k:ℝ)) := by positivity
  by_cases ht : S/2 ≤ T
  case neg => exact (hit_empty hy (by linarith : S/2 ≤ S) (fun t h₁ h₂ =>
      (ht (h₁.1.trans h₂.2)).elim)).trans hz
  specialize hw ht
  by_cases hcap : (k:ℝ) ≤ Real.log S / 96
  case neg =>
    refine (hit_empty hy (by linarith : S/2 ≤ S) ?_).trans hz
    intro t ht' _
    have ht0 : 0 ≤ t := by linarith [ht'.1]
    have ht1 : (Ncount t (t+h):ℝ) ≤ (Ncount t (t+1):ℝ) :=
      Nat.cast_le.mpr (Ncount_mono (a:=t) (c:=t) le_rfl (by linarith))
    refine (ht1.trans (hc t)).trans ?_
    rw [abs_of_nonneg ht0]
    have hlog := Real.log_le_log (by linarith : 0 < t+3) (show t+3 ≤ S^2 by nlinarith [ht'.2])
    rw [Real.log_pow,Nat.cast_ofNat] at hlog
    have hu : Real.log (t+3) ≤ 192*(k:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ C),
      mul_le_mul_of_nonneg_right hd' hk0.le]
  obtain ⟨hi,hi',hcrowd⟩ := hs k hk hcap
  have hf := hit_integrable T h hy
  have hm : (∫ t in S/2+1..S-1, hit T h (D*k) t) ≤ B*S*Real.exp (-(k:ℝ)) := by
    apply le_trans _ hi'
    apply intervalIntegral.integral_mono_ae_restrict (by linarith) hf.intervalIntegrable hi
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ae_hit_count T h hy] with t ht' hti
    unfold hit
    by_cases hu : t ∈ exceed T h (D*k)
    · rw [Set.indicator_of_mem hu]
      exact hcrowd t hti h hw ((mul_le_mul_of_nonneg_right hd hk0.le).trans_lt (ht' hu).2)
    rw [Set.indicator_of_notMem hu]
    exact stripCost_nonneg _ _ _
  have hleft := hit_unit T h (S/2) (S/2+1) hy (by ring)
  have hright := hit_unit T h (S-1) S hy (by ring)
  have he : 1 ≤ S * Real.exp (-(k:ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (by linarith : (k:ℝ) ≤ Real.log S)).trans_eq (Real.exp_log hS0)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a:=S/2) (b:=S-1)) (hf.intervalIntegrable (a:=S-1) (b:=S)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a:=S/2) (b:=S/2+1)) (hf.intervalIntegrable (a:=S/2+1) (b:=S-1))]
  linarith only [he, hleft, hright, hm]

#print axioms hit_block

end RiemannResearch.Analysis.MicroscopicCountTail
