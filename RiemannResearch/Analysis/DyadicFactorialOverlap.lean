import RiemannResearch.Analysis.SineContourWindowExclusion
import RiemannResearch.Analysis.SignedPrimeMarkedSlit
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Factorial moments of dyadic translated windows

Each nonempty set of occurrence labels contributes its exact length of allowed
starting heights. A second dyadic block accounts for starts to the left of T
when the comparison window is enlarged. Multiplicities and the open left and
closed right endpoints of the zero-counting interval are retained.

The analytic input is the fixed-width count moment of Fujii, as stated in
Arias de Reyna and Rodgers, §5.3, Corollary 35, https://arxiv.org/abs/2311.13441.
The overlap comparison below follows the argument proposed on 6 December 2026.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate DyadicPrimeGapZeroMode PrimeCountingWindow DyadicGapVarianceDuality

/-- For extrema a and b, this is the length of [b-h,a) inside [u,v). -/
def clippedTupleLength (u v a b h : ℝ) : ℝ := max (min v a - max u (b - h)) 0

private def tupleWeight (u v h : ℝ) (x : ℕ → ℝ) (q : Finset ℕ) : ℝ :=
  if hn : q.Nonempty then clippedTupleLength u v (q.inf' hn x) (q.sup' hn x) h else 0

private def origins (T h : ℝ) (x : ℕ → ℝ) (q : Finset ℕ) : Set ℝ :=
  {v | ∀ i ∈ q, 2 * T - v < x i ∧ x i ≤ 2 * T - v + h}

private theorem origins_eq (T h : ℝ) (x : ℕ → ℝ) {q : Finset ℕ} (hn : q.Nonempty) :
    origins T h x q = Ioc (2 * T - q.inf' hn x) (2 * T + h - q.sup' hn x) := by
  ext v
  change (∀ i ∈ q, 2 * T - v < x i ∧ x i ≤ 2 * T - v + h) ↔ _ < v ∧ v ≤ _
  have h1 : (2 * T - v < q.inf' hn x) ↔ ∀ i ∈ q, 2 * T - v < x i := by simp
  have h2 : (q.sup' hn x ≤ 2 * T - v + h) ↔ ∀ i ∈ q, x i ≤ 2 * T - v + h := by simp
  constructor
  · intro H
    have ha := h1.mpr (fun i hi => (H i hi).1)
    have hb := h2.mpr (fun i hi => (H i hi).2)
    constructor <;> linarith only [ha, hb]
  · rintro ⟨ha, hb⟩ i hi
    exact ⟨h1.mp (by linarith only [ha]) i hi, h2.mp (by linarith only [hb]) i hi⟩

private theorem choices_as_sum {U T h v : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (hU : 2 * T + h ≤ U) (hv : v ∈ Ioc 0 T) (k : ℕ) :
    choices T h k v = ∑ q ∈ (Finset.range (Ncount 0 U)).powersetCard k,
      (origins T h (cutoffOrdinate U) q).indicator (fun _ => (1 : ℝ)) v := by
  classical
  let s := Finset.range (Ncount 0 U)
  let t := 2 * T - v
  let x := cutoffOrdinate U
  let f := s.filter (fun i => t < x i ∧ x i ≤ t + h)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hv.2]
  have htu : t + h ≤ U := by dsimp [t]; linarith [hv.1]
  have hcard : f.card = Ncount t (t + h) := by
    have he := centralSlitCount_eq_card U h t
    change Ncount 0 (min U (t + h)) - Ncount 0 (min U t) = f.card at he
    have hadd := Ncount_add (a := 0) (b := t) (c := t + h) ht0 (by linarith)
    rw [min_eq_right htu, min_eq_right (show t ≤ U by linarith)] at he
    omega
  let S := s.powersetCard k
  have hf : S.filter (fun q => q ⊆ f) = f.powersetCard k := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun H => ⟨H.2, H.1.2⟩, fun H => ⟨⟨H.1.trans (Finset.filter_subset _ _), H.2⟩, H.1⟩⟩
  rw [choices_at_start hv, ← hcard, ← Finset.card_powersetCard, ← hf]
  rw [← Finset.sum_boole (R := ℝ)]
  apply Finset.sum_congr rfl
  intro q hq
  have hs := (Finset.mem_powersetCard.mp hq).1
  have he : q ⊆ f ↔ v ∈ origins T h x q := by
    constructor
    · intro H i hi
      exact (Finset.mem_filter.mp (H hi)).2
    · intro H i hi
      exact Finset.mem_filter.mpr ⟨hs hi, H i hi⟩
  simp only [Set.indicator, he]
  rfl

private theorem integral_origins (T h : ℝ) (x : ℕ → ℝ) {q : Finset ℕ} (hn : q.Nonempty) :
    (∫ v in Ioc 0 T, (origins T h x q).indicator (fun _ => (1 : ℝ)) v) =
      tupleWeight T (2 * T) h x q := by
  rw [origins_eq T h x hn, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one]
  change (volume.restrict (Ioc 0 T) (Ioc _ _)).toReal = _
  rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
  change volume.real (Ioc _ _) = _
  rw [Real.volume_real_Ioc, tupleWeight, dif_pos hn]
  unfold clippedTupleLength
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Exact clipped overlap sum at any common label cutoff through the far endpoint.
The finite sum is over subsets of ranks, even when several ranks share an ordinate. -/
theorem dyadicCoefficient_mul_eq_overlap_sum {U T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h)
    (hU : 2 * T + h ≤ U) {k : ℕ} (hk : 0 < k) :
    dyadicCoefficient T h k * T = ∑ q ∈ (Finset.range (Ncount 0 U)).powersetCard k,
      (if hn : q.Nonempty then clippedTupleLength T (2 * T)
        (q.inf' hn (cutoffOrdinate U)) (q.sup' hn (cutoffOrdinate U)) h else 0) := by
  classical
  let S := (Finset.range (Ncount 0 U)).powersetCard k
  let x := cutoffOrdinate U
  have hn (q : Finset ℕ) (hq : q ∈ S) : q.Nonempty :=
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hq).2]; exact hk)
  let f := fun (q : Finset ℕ) => (origins T h x q).indicator (fun _ => (1 : ℝ))
  have hi (q : Finset ℕ) (hq : q ∈ S) : IntegrableOn (f q) (Ioc 0 T) := by
    apply (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc 0 T) ≠ ⊤)).indicator
    rw [origins_eq T h x (hn q hq)]
    exact measurableSet_Ioc
  rw [dyadicCoefficient, div_mul_cancel₀ _ ht.ne']
  change (∫ v in Ioc 0 T, choices T h k v) = ∑ q ∈ S, tupleWeight T (2 * T) h x q
  calc
    _ = ∫ v in Ioc 0 T, ∑ q ∈ S, f q v :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv => choices_as_sum ht.le hh hU hv k
    _ = ∑ q ∈ S, ∫ v in Ioc 0 T, f q v := integral_finsetSum S hi
    _ = _ := Finset.sum_congr rfl (fun q hq => integral_origins T h x (hn q hq))

private theorem length_split {u v w : ℝ} (hu : u ≤ v) (hw : v ≤ w) (a b h : ℝ) :
    clippedTupleLength u w a b h =
      clippedTupleLength u v a b h + clippedTupleLength v w a b h := by
  unfold clippedTupleLength
  grind

private theorem length_mono (u v a b : ℝ) {h k : ℝ} (hh : h ≤ k) :
    clippedTupleLength u v a b h ≤ clippedTupleLength u v a b k := by
  unfold clippedTupleLength
  exact max_le_max (sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left hh _)) _) le_rfl

/-- The left endpoint strip is covered by the preceding dyadic block.
There is no error term that depends on a minimum gap. -/
theorem clippedTupleLength_le_two_blocks {T H r a b w : ℝ} (hH : 0 < H)
    (hHT : H ≤ T / 2) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hab : a ≤ b) (hw : 2 * H ≤ w) :
    clippedTupleLength T (2 * T) a b (r * H) ≤
      r * (clippedTupleLength T (2 * T) a b (2 * H) + clippedTupleLength (T / 2) T a b w) := by
  let p := min (2 * T) a
  let q := max T (b - r * H)
  have hp : p ≤ b := (min_le_right _ _).trans hab
  have hq : b - r * H ≤ q := le_max_right _ _
  have hqT : T ≤ q := le_max_left _ _
  have hrH : r * H ≤ H := by simpa using mul_le_mul_of_nonneg_right hr1 hH.le
  change max (p - q) 0 ≤ _
  by_cases he : p ≤ q
  · rw [max_eq_right (sub_nonpos.mpr he)]
    exact mul_nonneg hr (add_nonneg (le_max_right _ _) (le_max_right _ _))
  · have hlt := lt_of_not_ge he
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    have hl : max (T / 2) (b - 2 * H) ≤ p - H := max_le (by linarith) (by linarith)
    have hwide : H ≤ clippedTupleLength (T / 2) (2 * T) a b (2 * H) :=
      le_trans (by change H ≤ p - max (T / 2) (b - 2 * H); linarith only [hl]) (le_max_left _ _)
    rw [length_split (v := T) (by linarith) (by linarith)] at hwide
    have hw' := length_mono (T / 2) T a b hw
    have hs : H ≤ clippedTupleLength T (2 * T) a b (2 * H) + clippedTupleLength (T / 2) T a b w :=
      by linarith only [hwide, hw']
    exact (show p - q ≤ r * H by linarith only [hp, hq]).trans (mul_le_mul_of_nonneg_left hs hr)

/-- Finite-height comparison for every positive factorial order. All three
moments see the same labelled configuration, including zeros just above 2T. -/
theorem dyadicCoefficient_le_two_blocks {T H r w : ℝ} (hH : 0 < H) (hHT : H ≤ T / 2)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : 2 * H ≤ w) {k : ℕ} (hk : 0 < k) :
    dyadicCoefficient T (r * H) k ≤ r *
      (dyadicCoefficient T (2 * H) k + dyadicCoefficient (T / 2) w k / 2) := by
  classical
  let U := 2 * T + w
  let S := (Finset.range (Ncount 0 U)).powersetCard k
  let x := cutoffOrdinate U
  have ht : 0 < T := by linarith
  have hrH : r * H ≤ H := by simpa using mul_le_mul_of_nonneg_right hr1 hH.le
  have e₁ := dyadicCoefficient_mul_eq_overlap_sum (U := U) ht (mul_nonneg hr hH.le)
    (by dsimp [U]; linarith : 2 * T + r * H ≤ U) hk
  have e₂ := dyadicCoefficient_mul_eq_overlap_sum (U := U) ht (by linarith : 0 ≤ 2 * H)
    (by dsimp [U]; linarith : 2 * T + 2 * H ≤ U) hk
  have e₃ := dyadicCoefficient_mul_eq_overlap_sum (U := U) (half_pos ht) (by linarith : 0 ≤ w)
    (by dsimp [U]; linarith : 2 * (T / 2) + w ≤ U) hk
  rw [show 2 * (T / 2) = T by ring] at e₃
  change _ = ∑ q ∈ S, tupleWeight T (2 * T) (r * H) x q at e₁
  change _ = ∑ q ∈ S, tupleWeight T (2 * T) (2 * H) x q at e₂
  change _ = ∑ q ∈ S, tupleWeight (T / 2) T w x q at e₃
  have hs := Finset.sum_le_sum (s := S) (f := fun q => tupleWeight T (2 * T) (r * H) x q)
    (g := fun q => r * (tupleWeight T (2 * T) (2 * H) x q + tupleWeight (T / 2) T w x q))
    (fun q hq => by
      obtain ⟨i, hi⟩ : q.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hq).2]; exact hk)
      have hne : q.Nonempty := ⟨i, hi⟩
      simp only [tupleWeight, dif_pos hne]
      exact clippedTupleLength_le_two_blocks hH hHT hr hr1
        ((Finset.inf'_le x hi).trans (Finset.le_sup' x hi)) hw)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← e₁, ← e₂, ← e₃] at hs
  apply (le_of_mul_le_mul_right _ ht)
  convert hs using 1
  ring

/-- The only analytic size input. The ordinary count cube bound of Fujii at
one fixed width implies this factorial version. -/
def FixedWidthThirdUpper : Prop := ∃ B : ℝ, 0 ≤ B ∧
  ∀ᶠ T : ℝ in atTop, dyadicCoefficient T (2 / scale T) 3 ≤ B

/-- Fujii's external count estimate in physical height coordinates. A single
instance of Corollary 35 (order three, A = 8π) suffices. -/
def FujiiDyadicThird : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
  (∫ t in Ioc T (2 * T), (Ncount t (t + 8 * Real.pi / Real.log T) : ℝ)^3) / T ≤ B

private theorem count_cube_integrable {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    IntegrableOn (fun v => (count T h v)^3) (Ioc 0 T) := by
  apply (integrableOn_const (C := (Ncount 0 (2 * T + h) : ℝ)^3)
    (by simp : volume (Ioc 0 T) ≠ ⊤)).mono'
      ((measurable_dyadicCount ht hh).aestronglyMeasurable.pow 3)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with v hv
  change ‖(count T h v)^3‖ ≤ (Ncount 0 (2 * T + h) : ℝ)^3
  rw [count, indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Ncount_mono (by linarith [hv.2]) (by linarith [hv.1]))

private theorem cube_reflection {T : ℝ} (ht : 0 ≤ T) (h : ℝ) :
    (∫ v in Ioc 0 T, (count T h v)^3) =
      ∫ t in Ioc T (2 * T), (Ncount t (t + h) : ℝ)^3 := by
  let f := fun t : ℝ => (Ncount t (t + h) : ℝ)^3
  calc
    _ = ∫ v in Ioc 0 T, f (2 * T - v) := setIntegral_congr_fun measurableSet_Ioc (fun v hv => by
      simp only [count, indicator_of_mem hv, f])
    _ = ∫ v in (0 : ℝ)..T, f (2 * T - v) := (intervalIntegral.integral_of_le ht).symm
    _ = ∫ t in T..(2 * T), f t := by
      simpa only [sub_zero, show 2 * T - T = T by ring] using
        intervalIntegral.integral_comp_sub_left f (2 * T) (a := 0) (b := T)
    _ = _ := intervalIntegral.integral_of_le (by linarith)

private theorem choose_three_le_cube (n : ℕ) : (n.choose 3 : ℝ) ≤ (n : ℝ)^3 := by
  calc
    _ ≤ (n : ℝ)^3 / (Nat.factorial 3 : ℝ) := Nat.choose_le_pow_div 3 n
    _ ≤ _ := div_le_self (pow_nonneg (Nat.cast_nonneg n) 3) (by norm_num [Nat.factorial])

set_option maxHeartbeats 800000 in
-- Elaborating the two interval integrals involves both integer and real count functions.
private theorem third_le_raw_cube {T h w : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (hhw : h ≤ w) :
    dyadicCoefficient T h 3 ≤ (∫ t in Ioc T (2 * T), (Ncount t (t + w) : ℝ)^3) / T := by
  have pt (v : ℝ) (hv : v ∈ Ioc 0 T) : choices T h 3 v ≤ (count T w v)^3 := by
    rw [choices_at_start hv, count, indicator_of_mem hv]
    have hn : Ncount (2 * T - v) (2 * T - v + h) ≤ Ncount (2 * T - v) (2 * T - v + w) :=
      Ncount_mono le_rfl (by linarith only [hhw])
    exact (choose_three_le_cube _).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) 3)
  have hi : (∫ v in Ioc 0 T, choices T h 3 v) ≤ ∫ v in Ioc 0 T, (count T w v)^3 :=
    setIntegral_mono_on (choices_integrable ht.le hh 3) (count_cube_integrable ht.le (hh.trans hhw))
      measurableSet_Ioc pt
  rw [cube_reflection ht.le w] at hi
  exact div_le_div_of_nonneg_right hi ht.le

set_option maxHeartbeats 800000 in
-- The scale comparison crosses two normalizations of the logarithmic unfolding.
private theorem eventually_fujii_width :
    ∀ᶠ T : ℝ in atTop, 2 * Real.pi < T ∧ 2 / scale T ≤ 8 * Real.pi / Real.log T := by
  have hratio := (tendsto_order.mp scale_ratio_one).1 (1 / 2) (by norm_num)
  filter_upwards [hratio, eventually_gt_atTop (2 * Real.pi)] with T hR ht
  refine ⟨ht, ?_⟩
  have hT : 1 < T := by linarith [Real.pi_gt_three]
  have hBaseScale := DyadicAnchoredSinePairs.scale_pos hT
  have hh : (1 / 2) * MontgomeryPositiveGap.unfoldingScale T < scale T :=
    (lt_div_iff₀ hBaseScale).mp hR
  apply (div_le_div_iff₀ (scale_pos ht) (Real.log_pos hT)).2
  calc
    2 * Real.log T = (1 / 2 * MontgomeryPositiveGap.unfoldingScale T) * (8 * Real.pi) := by
      unfold MontgomeryPositiveGap.unfoldingScale
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ 8 * Real.pi * scale T := by
      rw [mul_comm (8 * Real.pi)]
      exact mul_le_mul_of_nonneg_right hh.le (by positivity)

/-- Passage from the published raw cubic to the sole factorial input.
The window is never clipped at 2T on either side of this comparison. -/
theorem fixedWidthThird_of_fujii (F : FujiiDyadicThird) : FixedWidthThirdUpper := by
  obtain ⟨B, hB, he⟩ := F
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, eventually_fujii_width] with T hC hw
  have ht : 0 < T := lt_trans (by positivity : 0 < 2 * Real.pi) hw.1
  exact (third_le_raw_cube ht (div_nonneg (by norm_num) (scale_pos hw.1).le) hw.2).trans hC

/-- One fixed cubic bound gives a common constant for all widths up to one,
with the height threshold also independent of the small width. -/
theorem thirdCoefficient_linear (F : FixedWidthThirdUpper) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      dyadicCoefficient T (r / scale T) 3 ≤ K * r := by
  obtain ⟨B, hB, hmain⟩ := F
  have hhalf := (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).atTop_div_const
    (by norm_num : 0 < (2 : ℝ))
  refine ⟨B + B / 2, by linarith, ?_⟩
  filter_upwards [hmain, hhalf.eventually hmain, eventually_gt_atTop (4 * Real.pi),
    scale_atTop.eventually_ge_atTop 1] with T h₁ h₂ hT hs
  intro r hr hr1
  have ht : 2 * Real.pi < T / 2 := by linarith
  have hL := scale_pos ht
  have hL' : scale (T / 2) ≤ scale T := by
    unfold scale
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (div_pos (by linarith [Real.pi_pos] : 0 < T / 2) (by positivity))
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  have hp : 0 < scale T := hL.trans_le hL'
  have hi : 1 / scale T ≤ T / 2 :=
    (one_div_le_one_div_of_le zero_lt_one hs).trans (by linarith [Real.pi_gt_three])
  have hw : 2 * (1 / scale T) ≤ 2 / scale (T / 2) := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hL hL'
  have hb := dyadicCoefficient_le_two_blocks (one_div_pos.mpr hp) hi hr hr1 hw
    (by decide : 0 < 3)
  simp only [← mul_div_assoc, mul_one] at hb
  change dyadicCoefficient (T / 2) (2 / scale (T / 2)) 3 ≤ B at h₂
  apply hb.trans
  rw [mul_comm (B + B / 2) r]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num))) hr

#print axioms dyadicCoefficient_mul_eq_overlap_sum
#print axioms dyadicCoefficient_le_two_blocks
#print axioms fixedWidthThird_of_fujii
#print axioms thirdCoefficient_linear
end RiemannResearch.Analysis.ContourWindowExclusion
