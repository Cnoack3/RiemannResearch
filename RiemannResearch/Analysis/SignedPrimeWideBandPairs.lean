/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SignedPrimeDistinctHeightPairs
import RiemannResearch.Analysis.InghamMovingBandVoid
import RiemannResearch.Analysis.MontgomeryLocalMass

/-!
# Distinct-height signed prime pairs at the wider Ingham edge

The unconditionally checked unit-scale Cauchy row estimate prices each
exterior occurrence at O(log T) neighbors. At the raw-count edge Ingham
leaves O(T exp(-g)) such occurrences. Their product is negligible compared
with the physical pair normalizer. All statements about the sine law retain
the separate short-window upper estimate and arithmetic comparison.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow
open MontgomeryLocalMass MontgomeryPoisson MicroscopicPositiveGapProjection
open DistinctOrdinatePCC

/-- The moving edge at which the exterior count is o(T). -/
def wideInghamPairBand (T g : ℝ) : Finset (Copies T) :=
  centralStrip T (Real.log T * (inghamVoidBandEdge T g - 1/2))

/-- In a physical window of width at most one every retained one-sided
neighbor has weight at least one half under the physical Cauchy kernel. -/
private theorem gap_le_physical_cauchy {T q : ℝ} (hL : 0 < unfoldingScale T)
    (hq : q ≤ unfoldingScale T) (i j : Copies T) :
    positiveGapIndicator T q (i,j) ≤ 2 * cauchyWeight (copyOrdinate T j - copyOrdinate T i) := by
  let d := copyOrdinate T j - copyOrdinate T i
  unfold positiveGapIndicator cauchyWeight
  dsimp only
  rw [show copyOrdinate T j - copyOrdinate T i = d from rfl]
  split_ifs with h
  · have hd : 0 < d := (mul_pos_iff_of_pos_left hL).mp h.1
    have hd' : d ≤ 1 := (le_of_mul_le_mul_left (h.2.trans (hq.trans_eq (mul_one _).symm)) hL)
    have hsq := mul_self_le_mul_self hd.le hd'
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hsq]
  · positivity

private theorem exterior_degree_bound {T q B : ℝ} (ht : 1 < T) (hq : q ≤ unfoldingScale T)
    (hr : ∀ i : Copies T, (∑ j : Copies T,
      cauchyWeight (copyOrdinate T i - copyOrdinate T j)) ≤ B) (E : Finset (Copies T)) :
    exceptionalGapDegreeMass T q E ≤ ((E.card : ℝ) * (4 * B)) /
      (T * Real.log T / (2 * Real.pi)) := by
  classical
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hd : 0 < T * Real.log T / (2 * Real.pi) :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  unfold exceptionalGapDegreeMass
  apply div_le_div_of_nonneg_right _ hd.le
  have H (i : Copies T) : (∑ j : Copies T,
      (positiveGapIndicator T q (i,j) + positiveGapIndicator T q (j,i))) ≤ 4 * B := by
    calc
      _ ≤ ∑ j : Copies T, 4 * cauchyWeight (copyOrdinate T i - copyOrdinate T j) := by
        apply Finset.sum_le_sum
        intro j _
        have hij := gap_le_physical_cauchy hL hq i j
        rw [← neg_sub (copyOrdinate T i) (copyOrdinate T j), cauchyWeight_neg] at hij
        have hji := gap_le_physical_cauchy hL hq j i
        linarith only [hij,hji]
      _ ≤ 4 * B := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hr i) (by norm_num)
  simpa using (Finset.sum_le_sum (s:=E) (fun i _ => H i))

open scoped Classical in
/-- Both open tails outside the closed wide band, counted with analytic multiplicity. -/
theorem wideInghamBand_exterior_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ m : ℝ, 0 ≤ m →
      ((Finset.univ \ wideInghamPairBand T m).card : ℝ) ≤ C * T * Real.exp (-m) := by
  classical
  obtain ⟨C, hC, hfar⟩ := ingham_movingBand_count_bound
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hfar] with T ht hL hF
  intro m hm
  have hl := Real.log_pos ht
  let σ := inghamVoidBandEdge T m
  let r := σ - 1/2
  have hr : 0 ≤ r := by
    dsimp [r,σ,inghamVoidBandEdge]
    rw [add_sub_cancel_left]
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL))
      (mul_nonneg (by norm_num) hm)) hl.le
  have hwidth : 3*Real.log (Real.log T) + m = (4/3)*Real.log T*(σ-1/2) := by
    dsimp [σ,inghamVoidBandEdge]
    field_simp [hl.ne']
    ring
  let E := Finset.univ \ wideInghamPairBand T m
  have he : (E.card : ℝ) ≤ 2 * (C*T*Real.exp (-m)) := by
    change ((Finset.univ \ centralStrip T (Real.log T*r)).card : ℝ) ≤ _
    rw [horizontal_strip_outside_card ht r]
    have heq : 1/2 + r = σ := by dsimp [r]; ring
    have h := strictTail_le_twice_inclusive T r hr
    rw [heq] at h
    have hσ : 1/2 ≤ σ := sub_nonneg.mp hr
    exact h.trans (mul_le_mul_of_nonneg_left (hF σ m hσ hwidth.le) (by norm_num))
  simpa only [mul_assoc] using he

/-- The absolute error satisfies an O(exp(-m)) estimate with one constant for
every nonnegative margin and every unfolded width up to log T/(2π). These
widths include all positive physical separations up to one. -/
theorem wideInghamDistinctPrimePairs_loss_bound {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → ∀ q : ℝ, q ≤ unfoldingScale T →
      |distinctPositiveMass T q - primeDistinctPairMass A T q (wideInghamPairBand T m)| ≤
        K * Real.exp (-m) := by
  classical
  obtain ⟨B,hB,hrow⟩ := exists_actual_cauchy_row_bound
  obtain ⟨C,hC,hfar⟩ := wideInghamBand_exterior_bound
  refine ⟨16*Real.pi*B*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,hfar] with T ht3 hL hF
  intro m hm
  have ht : 1 < T := by linarith only [ht3]
  have hT := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith only [ht3])
      _ = _ := by rw [Real.log_mul hT.ne' hT.ne']; ring
  let E := Finset.univ \ wideInghamPairBand T m
  have he : (E.card : ℝ) ≤ C*T*Real.exp (-m) := hF m hm
  have hd : 0 < T * Real.log T / (2 * Real.pi) := div_pos (mul_pos hT hl) (by positivity)
  intro q hq
  have h := distinctPrimePair_loss_bounds hA hb ht q (wideInghamPairBand T m)
  rw [abs_of_nonneg h.1]
  apply h.2.trans
  apply (positiveGapMass_delete_degree_bounds ht q E).2.1.trans
  apply (exterior_degree_bound ht hq (B:=B*Real.log (T+3))
    (fun i => hrow T hT.le (copyOrdinate T i)) E).trans
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ (C*T*Real.exp (-m)) * (4 * (B*(2*Real.log T))) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog hB.le) (by norm_num))
        (by have : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith); positivity) (by positivity)
    _ = _ := by
      field_simp [Real.pi_ne_zero]
      ring

/-- In the wider band all horizontal localization is unconditional. Ordinary
PCC is exactly the distinct-height signed-rank sine limit at positive rational
widths, under the project's explicit short-window upper estimate. -/
theorem positiveGapPCC_iff_wideInghamDistinctPrimePairs {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop)
    (hm : ShortWindowSecondMomentUpper) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ =>
      primeDistinctPairMass A T q (wideInghamPairBand T (g T))) atTop (𝓝 (sineGapMass q)) := by
  rw [positiveGapPCC_iff_distinctLaw_of_shortUpper hm]
  have hdiff (q : ℚ) : Tendsto (fun T : ℝ => distinctPositiveMass T q -
      primeDistinctPairMass A T q (wideInghamPairBand T (g T))) atTop (𝓝 0) := by
    obtain ⟨K,_,hK⟩ := wideInghamDistinctPrimePairs_loss_bound hA hb
    have hzero : Tendsto (fun T : ℝ => K * Real.exp (-(g T))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul K
    apply squeeze_zero_norm' _ hzero
    filter_upwards [hK,hg.eventually_ge_atTop 0,
      Real.tendsto_log_atTop.eventually_ge_atTop ((q:ℝ)*(2*Real.pi))] with T h hm hq
    have hw : (q : ℝ) ≤ unfoldingScale T := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr hq
    simpa only [Real.norm_eq_abs] using h (g T) hm q hw
  constructor <;> intro h q hq
  · simpa only [sub_sub_cancel,sub_zero] using (h q hq).sub (hdiff q)
  · simpa only [sub_add_cancel,zero_add] using (hdiff q).add (h q hq)

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.wideInghamDistinctPrimePairs_loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wideInghamDistinctPrimePairs_loss_bound

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.positiveGapPCC_iff_wideInghamDistinctPrimePairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_wideInghamDistinctPrimePairs

end RiemannResearch.Analysis.MontgomeryPositiveGap
