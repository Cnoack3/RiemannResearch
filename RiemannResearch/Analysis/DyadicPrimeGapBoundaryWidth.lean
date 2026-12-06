import RiemannResearch.Analysis.DyadicPrimeGapEdgeDecomposition
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipping a microscopic interval at both dyadic endpoints

The two unit-height endpoint strips have occurrence fraction bounded by a
constant times 1/T. This is an unconditional consequence of the local
zero-count bound and the dyadic count lower bound. It controls the average
physical width lost at either edge, including when the gap interval lies on
just one side of the anchor. -/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate PrimeCountingWindow MontgomeryPrimeTrace

private def atMost (y x : ℝ) : ℝ := if x ≤ y then 1 else 0

private theorem mean_atMost (T y : ℝ) :
    anchorMean T (atMost y) = signedCDF T y / ((signedRanks T).card : ℝ) := by
  rw [anchorMean, signedCDF_eq, signedRanks_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_Ico.mp hi).2
  rw [primeLabelHeight_eq_cutoffOrdinate zero_lt_one bandContour_base hi']
  rfl

private def edgeWeight (T x : ℝ) : ℝ :=
  atMost (T + 1) x + (1 - atMost (2 * T - 1) x)

private theorem edgeMean_eq {T : ℝ} (hT : 2 ≤ T) (hne : (signedRanks T).Nonempty) :
    anchorMean T (edgeWeight T) =
    ((Ncount T (T + 1) : ℝ) + Ncount (2 * T - 1) (2 * T)) / (Ncount T (2 * T) : ℝ) := by
  have hp : 0 ≤ T := by linarith
  have ht : T ≤ 2 * T - 1 := by linarith
  have htl : T ≤ T + 1 := by linarith
  have htr : 2 * T - 1 ≤ 2 * T := by linarith
  have hcl : clip T (T + 1) = T + 1 := by
    simp [clip, min_eq_right (by linarith : T + 1 ≤ 2 * T)]
  have hcr : clip T (2 * T - 1) = 2 * T - 1 := by
    simp [clip, max_eq_right ht]
  have h₁ := Ncount_add (a := 0) hp htl
  have h₂ := Ncount_add (a := 0) hp ht
  have h₃ := Ncount_add ht htr
  have hd : (0 : ℝ) < Ncount T (2 * T) := by
    exact_mod_cast (ranks_card_eq hp ▸ hne.card_pos)
  change anchorMean T (fun x => atMost (T + 1) x + (1 - atMost (2 * T - 1) x)) = _
  rw [anchorMean_add, anchorMean_sub, anchorMean_const hne, mean_atMost, mean_atMost,
    signedCDF_clip, signedCDF_clip, hcl, hcr, ranks_card_eq hp, h₁, h₂, Nat.cast_add, Nat.cast_add]
  have h₃' : (Ncount T (2 * T) : ℝ) =
      (Ncount T (2 * T - 1) : ℝ) + Ncount (2 * T - 1) (2 * T) := by exact_mod_cast h₃
  have alg {d z a b e : ℝ} (h : 0 < d) (hde : d = b + e) :
      (z + a - z) / d + (1 - (z + b - z) / d) = (a + e) / d := by
    field_simp [h.ne']
    linarith only [hde]
  exact alg hd h₃'

/-- The two physical boundary strips cost a vanishing fraction of occurrence anchors. -/
private theorem edgeMean_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      0 ≤ anchorMean T (edgeWeight T) ∧ anchorMean T (edgeWeight T) ≤ C / T := by
  obtain ⟨A, hA, hu⟩ := exists_shortWindow_count_bound
  obtain ⟨c, B, hc, _, hm⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  have hA' : 0 ≤ A := by linarith
  refine ⟨8 * A / c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ), hm, eventually_anchor_nonempty] with T ht hm' hne
  have hp : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hdlo : c * T * Real.log T ≤ (Ncount T (2 * T) : ℝ) := hm'.1
  have hd : 0 < (Ncount T (2 * T) : ℝ) := (mul_pos (mul_pos hc hp) hl).trans_le hdlo
  have logbd {x : ℝ} (hx : 0 < x) (hupp : x ≤ T * T) : Real.log x ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log hx hupp
      _ = _ := by rw [Real.log_mul hp.ne' hp.ne']; ring
  have h1 := hu T (T + 1) hp.le (by linarith) (by linarith)
  have h2 := hu (2 * T - 1) (2 * T) (by linarith) (by linarith) (by linarith)
  have b1 := logbd (x := T + 4) (by linarith) (by nlinarith [sq_nonneg (T - 2)])
  have b2 := logbd (x := 2 * T - 1 + 4) (by linarith) (by nlinarith [sq_nonneg (T - 2)])
  have bu : (Ncount T (T + 1) : ℝ) + Ncount (2 * T - 1) (2 * T) ≤ 8 * A * Real.log T := by
    linarith only [h1.trans (mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 2 * A)),
      h2.trans (mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * A))]
  rw [edgeMean_eq (by linarith) hne]
  refine ⟨by positivity, (div_le_iff₀ hd).mpr (bu.trans ?_)⟩
  calc
    8 * A * Real.log T = (8 * A / c / T) * (c * T * Real.log T) := by
      field_simp [hc.ne', hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hdlo (by positivity)

/-- Scaled length of the physical interval after intersection with the dyadic block. -/
def scaledWidth (T l r x : ℝ) :=
  scale T * (clip T (x + r / scale T) - clip T (x + l / scale T))

theorem clipped_length_bound {T l r : ℝ} (hL : 0 < scale T) (hlr : l ≤ r) (x : ℝ) :
    |clip T (x + r / scale T) - clip T (x + l / scale T)| ≤ (r - l) / scale T := by
  have ho : x + l / scale T ≤ x + r / scale T := by
    linarith [div_le_div_of_nonneg_right hlr hL.le]
  calc
    _ ≤ _ := clip_sub_le T ho
    _ = _ := by ring

private theorem scaledWidth_bounds {T l r : ℝ} (hL : 0 < scale T) (hlr : l ≤ r) (x : ℝ) :
    0 ≤ scaledWidth T l r x ∧ scaledWidth T l r x ≤ r - l := by
  have ho : x + l / scale T ≤ x + r / scale T := by
    linarith [div_le_div_of_nonneg_right hlr hL.le]
  have hm : clip T (x + l / scale T) ≤ clip T (x + r / scale T) :=
    max_le_max_left _ (min_le_min_left _ ho)
  have hu := clipped_length_bound hL hlr x
  rw [abs_of_nonneg (sub_nonneg.mpr hm), le_div_iff₀ hL] at hu
  exact ⟨mul_nonneg hL.le (sub_nonneg.mpr hm), by simpa [scaledWidth, mul_comm] using hu⟩

private theorem lost_width {T l r : ℝ} (hL : 0 < scale T) (hlr : l ≤ r)
    (hl : -1 ≤ l / scale T) (hr : r / scale T ≤ 1) (x : ℝ) :
    (r - l) - scaledWidth T l r x ≤ (r - l) * edgeWeight T x := by
  have hw := scaledWidth_bounds hL hlr x
  have ho := div_le_div_of_nonneg_right hlr hL.le
  by_cases hx : x ≤ T + 1
  · by_cases hy : x ≤ 2 * T - 1 <;> simp [edgeWeight, atMost, hx, hy] <;> linarith
  · by_cases hy : x ≤ 2 * T - 1
    · have inside {v : ℝ} (h₁ : -1 ≤ v) (h₂ : v ≤ 1) : clip T (x + v) = x + v := by
        simp [clip, min_eq_right (by linarith : x + v ≤ 2 * T),
          max_eq_right (by linarith : T ≤ x + v)]
      have hs : scaledWidth T l r x = r - l := by
        rw [scaledWidth, inside (hl.trans ho) hr, inside hl (ho.trans hr)]
        field_simp [hL.ne']
        ring
      simp [hs, edgeWeight, atMost, hx, hy]
    · simp [edgeWeight, atMost, hx, hy]
      linarith

/-- One height threshold works for all windows whose two physical offsets
lie between minus one and one. This order of quantifiers allows integration
over the unfolded width before passing to a limit in height. -/
theorem scaledWidthMean_loss_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ {l r : ℝ}, l ≤ r →
      -1 ≤ l / scale T → r / scale T ≤ 1 →
      0 ≤ (r - l) - anchorMean T (scaledWidth T l r) ∧
      (r - l) - anchorMean T (scaledWidth T l r) ≤ (r - l) * (C / T) := by
  obtain ⟨C, hC, he⟩ := edgeMean_rate
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty, he]
    with T hT hne hstrip
  intro l r hlr h₁ h₂
  have hL := scale_pos hT
  have hu : anchorMean T (scaledWidth T l r) ≤ r - l := by
    rw [← anchorMean_const hne (r - l)]
    exact anchorMean_mono T (fun x => (scaledWidth_bounds hL hlr x).2)
  have hh := anchorMean_mono T (fun x => lost_width hL hlr h₁ h₂ x)
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  calc
    _ ≤ (r - l) * anchorMean T (edgeWeight T) := by
      simpa only [anchorMean_sub, anchorMean_const hne, anchorMean_mul] using hh
    _ ≤ _ := mul_le_mul_of_nonneg_left hstrip.2 (sub_nonneg.mpr hlr)

/-- The mean loss of scaled width is bounded by a constant times the interval
length divided by the dyadic lower height. The constant is independent of the interval. -/
theorem scaledWidthMean_loss_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l r : ℝ}, l ≤ r → ∀ᶠ T : ℝ in atTop,
      0 ≤ (r - l) - anchorMean T (scaledWidth T l r) ∧
      (r - l) - anchorMean T (scaledWidth T l r) ≤ (r - l) * (C / T) := by
  obtain ⟨C, hC, hu⟩ := scaledWidthMean_loss_uniform
  refine ⟨C, hC, ?_⟩
  intro l r hlr
  filter_upwards [hu, eventually_gt_atTop (2 * Real.pi),
    scale_atTop.eventually_ge_atTop (max (-l) r)] with T h hT hb
  have hL := scale_pos hT
  exact h hlr ((le_div_iff₀ hL).mpr (by linarith [le_max_left (-l) r]))
    ((div_le_iff₀ hL).mpr (by linarith [le_max_right (-l) r]))

/-- Every fixed closed interval recovers its full unfolded width after dyadic averaging. -/
theorem scaledWidthMean_tendsto {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => anchorMean T (scaledWidth T l r)) atTop (𝓝 (r - l)) := by
  obtain ⟨C, _, h⟩ := scaledWidthMean_loss_rate
  have he : Tendsto (fun T => (r - l) - anchorMean T (scaledWidth T l r)) atTop (𝓝 0) := by
    apply squeeze_zero' ((h hlr).mono fun _ ht => ht.1) ((h hlr).mono fun _ ht => ht.2)
    have hd : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    simpa using hd.const_mul (r - l)
  simpa only [sub_sub_cancel, sub_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => r - l) atTop (𝓝 (r - l))).sub he)

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
