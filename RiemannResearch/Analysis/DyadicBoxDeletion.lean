import RiemannResearch.Analysis.MicroscopicRankDeletion
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# Closed boxes and the two boundaries of a dyadic block

Source: user-provided separation and rank truncation argument. Subtract
only the label diagonal in each prefix. A dyadic subtraction at common
physical width then retains the exact cross-boundary correction.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate MontgomeryPositiveGap MicroscopicRankDeletion

private theorem full_sorted (T w : ℝ) :
    full T w = ∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
      box w (cutoffOrdinate T j - cutoffOrdinate T i) := by
  calc
    _ = realSum T (fun z => realSum T (fun y => box w (y.im-z.im))) := by
      simp only [full,pairSum,realSum,Finset.mul_sum,mul_assoc]
    _ = ∑ i : Copies T, ∑ j : Copies T, box w (copyOrdinate T j - copyOrdinate T i) := by
      simp only [realSum_eq_copies,copyOrdinate]
    _ = ∑ i ∈ Finset.range (Ncount 0 T), ∑ j : Copies T,
        box w (copyOrdinate T j - cutoffOrdinate T i) :=
      (cutoffOrdinate_sum T (fun x => ∑ j : Copies T, box w (copyOrdinate T j - x))).symm
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (cutoffOrdinate_sum T (fun y => box w (y - cutoffOrdinate T i))).symm

/-- A separated complement makes every short pair of distinct labels
incident to B. Chronological ordering gives one of the two orientations,
even in the presence of tied ordinates. -/
theorem full_eq_diagonal_add_deleted {T w : ℝ} (hw : 0 ≤ w) (B : Finset ℕ)
    (hs : ∀ i j : ℕ, i < Ncount 0 T → j < Ncount 0 T → i ∉ B → j ∉ B → j ≠ i →
      w < |cutoffOrdinate T j - cutoffOrdinate T i|) :
    full T w = (Ncount 0 T : ℝ) +
      2 * deletedPairCount (Ncount 0 T) B (cutoffOrdinate T) w := by
  let x := cutoffOrdinate T
  let S := Finset.range (Ncount 0 T)
  let f (i j : ℕ) := if i < j ∧ x j - x i ≤ w ∧ (i ∈ B ∨ j ∈ B) then (1 : ℝ) else 0
  have step (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
      box w (x j - x i) = f i j := by
    have hd : 0 ≤ x j - x i := sub_nonneg.mpr (cutoffOrdinate_monotone T hij.le)
    rw [box,abs_of_nonneg hd]
    dsimp only [f]
    by_cases h : x j - x i ≤ w
    · have hb : i ∈ B ∨ j ∈ B := by
        by_contra! hn
        have ht := hs i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hn.1 hn.2 hij.ne'
        exact (not_lt_of_ge ((abs_of_nonneg hd).trans_le h)) ht
      rw [if_pos h,if_pos ⟨hij,h,hb⟩]
    · rw [if_neg h,if_neg fun u => h u.2.1]
  have hpair (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      box w (x j - x i) = (if j = i then (1 : ℝ) else 0) + (f i j + f j i) := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [step i j hi hj h,if_neg h.ne',show f j i = 0 from if_neg fun u =>
        (not_lt.mpr h.le) u.1,zero_add,add_zero]
    · simp [box,hw,f]
    · rw [show box w (x j-x i) = box w (x i-x j) by rw [box,box,abs_sub_comm],
        step j i hj hi h,if_neg h.ne,show f i j = 0 from if_neg fun u =>
          (not_lt.mpr h.le) u.1,zero_add,zero_add]
  have hd : (∑ i ∈ S, ∑ j ∈ S, if j = i then (1 : ℝ) else 0) = (Ncount 0 T : ℝ) := by
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp [S]
  rw [full_sorted]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ((if j = i then (1 : ℝ) else 0) + (f i j + f j i)) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i j hi hj
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hd,show (∑ i ∈ S, ∑ j ∈ S, f j i) = (∑ i ∈ S, ∑ j ∈ S, f i j) from Finset.sum_comm,
        two_mul]
      rfl

theorem diagonal_le_full (T : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (Ncount 0 T : ℝ) ≤ full T w := by
  rw [full_eq_diagonal_add_deleted hw (Finset.range (Ncount 0 T))
    (fun _ _ hi _ hn _ _ => (hn (Finset.mem_range.mpr hi)).elim)]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num)

/-- A positive gap supplies two ordered off-diagonal contributions.
Any additional equal-ordinate copies have a nonnegative contribution. -/
theorem twice_positiveGapMass_le_box {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    2 * positiveGapMass T q ≤
      (full T (q / unfoldingScale T) - (Ncount 0 T : ℝ)) / (T * unfoldingScale T) := by
  have hd := diagonal_le_full T (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [full_zero] at hd
  rw [cumulative_box_eq ht hq,le_div_iff₀ (mul_pos (zero_lt_one.trans ht) (scale_pos ht))]
  linarith only [hd]

/-- At common physical width the two prefix diagonals differ by exactly
the dyadic occurrence count. Each crossing pair appears in both directions. -/
theorem dyadic_box_excess_eq {T w : ℝ} (ht : 1 < T) (hw : 0 ≤ w)
    (hm : 0 < mass (block T)) :
    full (2 * T) w - (Ncount 0 (2 * T) : ℝ) =
      (full T w - (Ncount 0 T : ℝ)) +
      (Ncount T (2 * T) : ℝ) * boxMean T (unfoldingScale T * w) + 2 * cross T w := by
  have ht₀ := zero_lt_one.trans ht
  rw [full_double ht hw hm,block_mass ht₀.le,Ncount_add (a:=0) (b:=T) ht₀.le (by linarith),
    Nat.cast_add]
  ring

private theorem cross_nonneg (T w : ℝ) : 0 ≤ cross T w := by
  unfold cross pairSum box
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

private theorem twice_grows : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num)

private theorem double_scale :
    Tendsto (fun T : ℝ => unfoldingScale (2 * T) / unfoldingScale T) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x:=(1 : ℝ))).add (scale_grow.const_div_atTop (unfoldingScale 2))
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have he : unfoldingScale (2 * T) = unfoldingScale T + unfoldingScale 2 := by
    simp only [unfoldingScale,Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans ht).ne']
    ring
  rw [he,add_div,div_self (scale_pos ht).ne']

private theorem double_mainTerm :
    Tendsto (fun T : ℝ => ((2 * T) * unfoldingScale (2 * T)) / mass (block T)) atTop (𝓝 2) := by
  have h := (double_scale.div anchor_intensity_one one_ne_zero).const_mul 2
  rw [div_one,mul_one] at h
  refine h.congr' ?_
  filter_upwards [block_mass_pos,eventually_gt_atTop (1 : ℝ)] with T hm ht
  have hl := scale_pos ht
  have ht₀ := zero_lt_one.trans ht
  simp only [Pi.div_apply]
  field_simp

/-- Domination by the full excess at 2T. The ratio of the two unfolding
scales tends to one, so every strictly smaller fixed width is allowed. -/
theorem boxMean_zero_of_prefix {Q : ℝ}
    (h : Tendsto (fun T : ℝ => (full T (Q / unfoldingScale T) - (Ncount 0 T : ℝ)) /
      (T * unfoldingScale T)) atTop (𝓝 0)) {q : ℝ} (hq : 0 ≤ q) (hu : q < Q) :
    Tendsto (fun T => boxMean T q) atTop (𝓝 0) := by
  have hh := (h.comp twice_grows).mul double_mainTerm
  rw [zero_mul] at hh
  have hw := double_scale.mul_const q
  rw [one_mul] at hw
  apply squeeze_zero' (Eventually.of_forall fun T => (tieMean_nonneg T).trans
    (by simpa only [boxMean_zero] using boxMean_mono T le_rfl hq)) _ hh
  filter_upwards [hw.eventually_lt_const hu,block_mass_pos,eventually_gt_atTop (1 : ℝ)]
    with T hwidth hm ht
  have ht' : 1 < 2 * T := by linarith
  have hl := scale_pos ht
  have hl' := scale_pos ht'
  have ht₀ := zero_lt_one.trans ht
  let w := q / unfoldingScale T
  have hw₀ : 0 ≤ w := div_nonneg hq hl.le
  have hw' : w ≤ Q / unfoldingScale (2 * T) := by
    apply (le_div_iff₀ hl').mpr
    exact le_trans (by dsimp only [w]; exact le_of_eq (by ring)) hwidth.le
  have hmono : full (2 * T) w ≤ full (2 * T) (Q / unfoldingScale (2 * T)) := by
    apply pairSum_mono
    intro d
    unfold box
    split_ifs <;> linarith
  have he := dyadic_box_excess_eq ht hw₀ hm
  rw [show unfoldingScale T * w = q from mul_div_cancel₀ _ hl.ne',← block_mass ht₀.le] at he
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (mul_pos (zero_lt_one.trans ht') hl').ne']
  apply (le_div_iff₀ hm).mpr
  linarith only [he,hmono,diagonal_le_full T hw₀,cross_nonneg T w]

/-- Allow the forward partner to pass 2T. The additional term is exactly
the crossing count at 2T, still divided by the mass of the original block. -/
theorem upper_boundary_tendsto_zero (q : ℝ) :
    Tendsto (fun T => cross (2 * T) (q / unfoldingScale T) / mass (block T)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := eventually_cross_ratio_bound
  have h0 : Tendsto (fun T : ℝ => C*(Real.log (2 * T)/(2 * T))) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp twice_grows).const_mul C
  have hs : Tendsto (fun T => cross (2 * T) (q / unfoldingScale T) / mass (block (2 * T)))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (cross_nonneg _ _)
      (mass_nonneg _)) _ h0
    filter_upwards [twice_grows.eventually hc,scale_grow.eventually_ge_atTop q,
      scale_grow.eventually_gt_atTop 0] with T hu hL hL₀
    exact hu _ ((div_le_one hL₀).mpr hL)
  have hh := (hs.mul (anchor_intensity_one.comp twice_grows)).mul double_mainTerm
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [twice_grows.eventually block_mass_pos,eventually_gt_atTop (1 : ℝ)]
    with T hm ht
  have ht' : 1 < 2 * T := by linarith
  have hl := scale_pos ht'
  have ht₀ := zero_lt_one.trans ht'
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hm.ne',
    div_mul_cancel₀ _ (mul_pos ht₀ hl).ne']

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
