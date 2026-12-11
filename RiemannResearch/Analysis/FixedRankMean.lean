import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# First moment of the actual fixed-rank spacings

The end strips are kept in the telescoping identity. The unconditional
Riemann–von Mangoldt asymptotic places each fixed boundary rank at its
corresponding endpoint up to o(T). Zero distances remain in the sample.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour

open ThreePrimeFirstGap AriasRodgersHeight MontgomeryPositiveGap ActualZeroOrdinate

private theorem scaled_count {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun U : ℝ => (Ncount 0 (x*U) : ℝ) / (U * Real.log U / (2 * Real.pi)))
      atTop (𝓝 x) := by
  obtain ⟨C, _, hc⟩ := DyadicZeroWasserstein.eventually_uniform_scaled_count_error
  have hl := (tendsto_const_nhds (x := x)).add
    ((tendsto_const_nhds (x := x*(Real.log x - Real.log (2 * Real.pi) - 1))).div_atTop
      Real.tendsto_log_atTop)
  rw [add_zero] at hl
  have herr : Tendsto (fun U : ℝ =>
      (Ncount 0 (x*U) : ℝ) / (U * Real.log U / (2 * Real.pi)) -
      (x + x*(Real.log x - Real.log (2 * Real.pi) - 1)/Real.log U)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun U : ℝ => C/U) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [hc] with U h
    rw [Real.norm_eq_abs]
    exact h x hx
  simpa only [sub_add_cancel, zero_add] using herr.add hl

private theorem many {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 2) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, Ncount 0 (x * T) + k ≤ Ncount 0 (y*T) := by
  have hD : Tendsto (fun U : ℝ => U * Real.log U / (2 * Real.pi)) atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have ha := (scaled_count (x := x/2) ⟨by linarith, by linarith⟩).add
    ((tendsto_const_nhds (x := (k : ℝ))).div_atTop hD)
  have hb := scaled_count (x := y/2) ⟨by linarith, by linarith⟩
  have hm : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  filter_upwards [hm.eventually (ha.eventually_lt_const (show x/2 + 0 < (x+y)/4 by linarith)),
    hm.eventually (hb.eventually_const_lt (show (x+y)/4 < y/2 by linarith)),
    (hD.comp hm).eventually (eventually_gt_atTop (0 : ℝ))] with T h₁ h₂ hpos
  have h := h₁.trans h₂
  dsimp only [Function.comp_apply] at hpos
  rw [show x/2*(2 * T) = x * T by ring, show y/2*(2 * T) = y*T by ring, ← add_div] at h
  have hn := (div_lt_div_iff_of_pos_right hpos).mp h
  exact_mod_cast hn.le

private theorem endpoint {k i : ℕ} (hi : i < k) :
    Tendsto (fun T : ℝ =>
      (ordinate (Ncount 0 T + (Ncount T (2 * T)-k+i)) - ordinate (Ncount 0 T+i)) / T)
      atTop (𝓝 1) := by
  have hn := many (x := 1) (y := 2) (by norm_num) (by norm_num) le_rfl k
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,hδ,hδ'⟩ := exists_between (show (0 : ℝ) < min 1 ((1-a)/2) by
      rw [lt_min_iff]; constructor <;> linarith)
    obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ'
    have hl := many (x := 1) (y := 1+δ) (by norm_num) (by linarith) (by linarith) k
    have hr := many (x := 2-δ) (y := 2) (by linarith) (by linarith) le_rfl k
    filter_upwards [hl, hr, eventually_gt_atTop (0 : ℝ)] with T hL hR ht
    rw [one_mul] at hL
    have he := Ncount_add (a := 0) (b := T) ht.le (show T ≤ 2 * T by linarith)
    have hl' : ordinate (Ncount 0 T+i) ≤ (1+δ)*T := (ordinate_le_iff_count _ _).mpr (by omega)
    have hr' : (2-δ)*T < ordinate (Ncount 0 T+(Ncount T (2 * T)-k+i)) := by
      rw [← not_le, ordinate_le_iff_count]
      omega
    rw [lt_div_iff₀ ht]
    nlinarith [mul_lt_mul_of_pos_right hδ₂ ht]
  · intro b hb
    filter_upwards [hn, eventually_gt_atTop (0 : ℝ)] with T hN ht
    rw [one_mul] at hN
    have he := Ncount_add (a := 0) (b := T) ht.le (show T ≤ 2 * T by linarith)
    have hl' : T < ordinate (Ncount 0 T+i) := by
      rw [← not_le, ordinate_le_iff_count]
      omega
    have hr' : ordinate (Ncount 0 T+(Ncount T (2 * T)-k+i)) ≤ 2 * T :=
      (ordinate_le_iff_count _ _).mpr (by omega)
    rw [div_lt_iff₀ ht]
    nlinarith [mul_lt_mul_of_pos_right hb ht]

/-- The sample uses D denominators throughout, including when D < k. -/
def firstMoment (T : ℝ) (k : ℕ) :=
  (∑ j ∈ roots T k, distance T k j) / (Ncount T (2 * T) : ℝ)

theorem firstMoment_eq {T : ℝ} (ht : 0 ≤ T) (k : ℕ) :
    firstMoment T k = unfoldingScale T *
      (∑ i ∈ Finset.range k, (ordinate (Ncount 0 T + (Ncount T (2 * T)-k+i)) -
        ordinate (Ncount 0 T+i))) / (Ncount T (2 * T) : ℝ) := by
  have he := Ncount_add (a := 0) (b := T) ht (show T ≤ 2 * T by linarith)
  have hI : roots T k = Finset.Ico (Ncount 0 T) (Ncount 0 T + (Ncount T (2 * T)-k)) := by
    ext j
    simp only [roots, Finset.mem_Ico]
    omega
  unfold firstMoment distance
  rw [hI, ← Finset.mul_sum, ← OrdinateLagPhase.lag_gap_sum_identity
    (fun i => ordinate (Ncount 0 T+i)) (Ncount T (2 * T)-k) k]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, Nat.add_assoc]

theorem firstMoment_limit (k : ℕ) :
    Tendsto (fun T => firstMoment T k) atTop (𝓝 (k : ℝ)) := by
  have hs := tendsto_finsetSum (Finset.range k) (fun i hi => endpoint (Finset.mem_range.mp hi))
  have he := hs.div DyadicAnchoredSinePairs.anchor_intensity_one one_ne_zero
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, div_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have ht0 := zero_lt_one.trans ht
  simp only [Pi.div_apply]
  rw [DyadicAnchoredSinePairs.block_mass ht0.le, firstMoment_eq ht0.le, ← Finset.sum_div]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp <;> ring

/-- Excess length above the threshold, averaged over the same internal pairs. -/
def excess (T : ℝ) (k : ℕ) (q : ℝ) :=
  (∑ j ∈ roots T k, max (distance T k j - q) 0) / (Ncount T (2 * T) : ℝ)

theorem put_call {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (ht : 1 < T)
    (k : ℕ) (q : ℝ) :
    potential A T k q - excess T k q =
      ((Ncount T (2 * T) - k : ℕ) : ℝ) / (Ncount T (2 * T) : ℝ) * q - firstMoment T k := by
  have he := Ncount_add (a := 0) (b := T) (zero_lt_one.trans ht).le (show T ≤ 2 * T by linarith)
  have hr : (roots T k).card = Ncount T (2 * T) - k := by
    rw [roots, Nat.card_Ico]
    omega
  rw [potential_eq hA hb ht, excess, firstMoment, ← sub_div, ← Finset.sum_sub_distrib,
    div_mul_eq_mul_div, ← sub_div, ← hr, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_total q (distance T k j) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

theorem put_call_limit {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (k : ℕ) (q : ℝ) :
    Tendsto (fun T => potential A T k q - excess T k q) atTop (𝓝 (q - k)) := by
  have hn : Tendsto (fun T : ℝ => Ncount T (2 * T)) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [many (x := 1) (y := 2) (by norm_num) (by norm_num) le_rfl n,
      eventually_gt_atTop (0 : ℝ)] with T h ht
    rw [one_mul, Ncount_add ht.le (show T ≤ 2 * T by linarith)] at h
    omega
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (k : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn))).mul_const q
  rw [sub_zero, one_mul] at hs
  apply (hs.sub (firstMoment_limit k)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hn.eventually (eventually_ge_atTop k),
    hn.eventually (eventually_gt_atTop 0)] with T ht hk hpos
  have hne : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [put_call hA hb ht, Nat.cast_sub hk, sub_div, div_self hne]
  rfl

/-- Unconditional large-width lower estimate, including tied occurrences. -/
theorem inclusive_eventually_gt (k : ℕ) {q a : ℝ} (hq : 0 < q) (ha : a < 1 - k / q) :
    ∀ᶠ T : ℝ in atTop, a < inclusive T k q := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have hh : a*q < q - k := by
    have hu := mul_lt_mul_of_pos_right ha hq
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne'] at hu
    exact hu
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (put_call_limit zero_lt_one hb k q).eventually_const_lt hh] with T ht h
  have he : 0 ≤ excess T k q :=
    div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)
  have hz : potential 1 T k 0 = 0 := by
    rw [potential_eq zero_lt_one hb ht]
    have hd (j : ℕ) : 0 ≤ distance T k j :=
      mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
        (sub_nonneg.mpr (ord_mono (Nat.le_add_right _ _)))
    have hs : ∀ j, max (0 - distance T k j) 0 = 0 :=
      fun j => max_eq_right (sub_nonpos.mpr (hd j))
    simp only [hs, Finset.sum_const_zero, zero_div]
  have hu := (contour_secant zero_lt_one hb ht k hq).2
  rw [hz, sub_zero, sub_zero] at hu
  exact lt_of_lt_of_le ((lt_div_iff₀ hq).mpr (by linarith)) hu

/-- info: 'RiemannResearch.Analysis.FixedRankContour.firstMoment_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstMoment_limit

/-- info: 'RiemannResearch.Analysis.FixedRankContour.inclusive_eventually_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_eventually_gt

end RiemannResearch.Analysis.FixedRankContour
