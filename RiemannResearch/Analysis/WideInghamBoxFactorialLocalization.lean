/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TranslatedBoxFactorialDeletion
import RiemannResearch.Analysis.SignedPrimeWideBandPairs
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# All fixed factorial orders inside a common shrinking Ingham band

The full physical normalizer is T log T / (2π). The Cauchy row bound controls
all centers and the reflected Ingham estimate controls exterior occurrences.
Projection to the set of surviving heights commutes with observing a box.
Source: user-provided extension of the wider Ingham pair estimate.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate TranslatedZeroWindow WeightedFactorialTest
open PrimeCountingWindow MontgomeryPositiveGap MontgomeryLocalMass MontgomeryPoisson

def factorialBoxLength (T : ℝ) : ℝ := T * Real.log T / (2 * Real.pi)

def factorialUnfolding (T y : ℝ) : ℝ := unfoldingScale T * y

/-- All occurrences in any fixed unfolded hull, uniformly over its center. -/
theorem eventually_unfolded_window_count_bound (a b : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,
      windowCount (position (factorialUnfolding T) T) Finset.univ a b z ≤ H * Real.log T := by
  classical
  obtain ⟨C,hC,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((b-a)*(2*Real.pi))] with T ht hw
  have ht' : 1 < T := by linarith
  have hT := zero_lt_one.trans ht'
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos ht') (by positivity)
  have hwidth : b-a ≤ unfoldingScale T := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr hw
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith only [ht])
      _ = _ := by rw [Real.log_mul hT.ne' hT.ne']; ring
  intro z
  let y := (z+a)/unfoldingScale T
  let W := windowLabels (position (factorialUnfolding T) T) Finset.univ a b z
  have hy : unfoldingScale T * y = z+a := by dsimp [y]; field_simp
  have hkernel (i : Copies T) (hi : i ∈ W) : 1 ≤ 2*cauchyWeight (y-copyOrdinate T i) := by
    obtain ⟨_, hlo, hhi⟩ := (mem_windowLabels_iff ..).mp hi
    change z+a ≤ unfoldingScale T * copyOrdinate T i at hlo
    change unfoldingScale T * copyOrdinate T i ≤ z+b at hhi
    have h0 : y ≤ copyOrdinate T i := (mul_le_mul_iff_right₀ hL).mp (hy.trans_le hlo)
    have h1 : copyOrdinate T i ≤ y+1 := (mul_le_mul_iff_right₀ hL).mp (by
      rw [mul_add,hy,mul_one]; linarith only [hhi,hwidth])
    have hs := mul_self_le_mul_self (sub_nonneg.mpr h0)
      (show copyOrdinate T i-y ≤ 1 by linarith only [h1])
    rw [cauchyWeight, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hs]
  rw [windowCount_eq_card]
  change (W.card : ℝ) ≤ _
  calc
    _ = ∑ _i ∈ W, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ W, 2*cauchyWeight (y-copyOrdinate T i) := Finset.sum_le_sum hkernel
    _ ≤ ∑ i : Copies T, 2*cauchyWeight (y-copyOrdinate T i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (by norm_num) (cauchyWeight_nonneg _))
    _ ≤ 2*(C*Real.log (T+3)) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow T hT.le y) (by norm_num)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hlog hC.le]

inductive BoxPopulation
  | occurrences
  | distinctOrdinates

/-- The distinct support retains a height if at least one of its copies is in K. -/
def actualBoxCoefficient {m : ℕ} (P : BoxPopulation) (T : ℝ) (K : Finset (Copies T))
    (B : DisjointBoxTest m) (k : ℕ) : ℝ :=
  match P with
  | .occurrences =>
    boxCoefficientMean (position (factorialUnfolding T) T) K (factorialBoxLength T) B k
  | .distinctOrdinates =>
    boxCoefficientMean (factorialUnfolding T) (K.image (copyOrdinate T)) (factorialBoxLength T) B k

/-- Counts on a projected finite support forget labels only after window membership is tested. -/
theorem windowLabels_image {α β : Type*} [DecidableEq β] (u : β → ℝ) (h : α → β) (F : Finset α)
    (a b z : ℝ) :
    windowLabels u (F.image h) a b z = (windowLabels (u ∘ h) F a b z).image h := by
  ext y
  simp only [Finset.mem_image, mem_windowLabels_iff, Function.comp_apply]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hw⟩
    exact ⟨x,⟨hx,hw⟩,rfl⟩
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hw⟩

private theorem image_loss_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (h : α → β) (F K : Finset α) :
    (F.image h \ K.image h).card ≤ (F \ K).card := by
  apply le_trans (b := ((F \ K).image h).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hf,hk⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,
    fun hm => hk (Finset.mem_image_of_mem h hm)⟩,rfl⟩

open scoped Classical in
private theorem actualBox_loss {m : ℕ} (P : BoxPopulation) (T : ℝ) (K : Finset (Copies T))
    (B : DisjointBoxTest m) {H : ℝ} (hH : 0 ≤ H) (k : ℕ) (hV : 0 < factorialBoxLength T)
    (hrow : ∀ z, windowCount (position (factorialUnfolding T) T) Finset.univ B.lower B.upper z ≤ H) :
    0 ≤ actualBoxCoefficient P T Finset.univ B (k+1) - actualBoxCoefficient P T K B (k+1) ∧
    actualBoxCoefficient P T Finset.univ B (k+1) - actualBoxCoefficient P T K B (k+1) ≤
      (((Finset.univ \ K).card : ℝ)*(B.upper-B.lower)/factorialBoxLength T) * (H^k / k.factorial) := by
  cases P with
  | occurrences => exact boxCoefficientMean_deletion_bound _ (Finset.subset_univ K) hV hH B k hrow
  | distinctOrdinates =>
    let full : Finset (Copies T) := Finset.univ
    have hs : K.image (copyOrdinate T) ⊆ full.image (copyOrdinate T) :=
      Finset.image_subset_image (Finset.subset_univ K)
    have hr (z : ℝ) :
        windowCount (factorialUnfolding T) (full.image (copyOrdinate T)) B.lower B.upper z ≤ H := by
      rw [windowCount_eq_card, windowLabels_image]
      let W := windowLabels (factorialUnfolding T ∘ copyOrdinate T) full B.lower B.upper z
      have hw : (W.image (copyOrdinate T)).card ≤ W.card := Finset.card_image_le
      change ((W.image (copyOrdinate T)).card : ℝ) ≤ H
      calc
        _ ≤ (W.card : ℝ) := by exact_mod_cast hw
        _ ≤ H := by
          have hp : position (factorialUnfolding T) T = factorialUnfolding T ∘ copyOrdinate T := by
            funext c
            rfl
          have hfull := hrow z
          rw [windowCount_eq_card, hp] at hfull
          exact hfull
    have h := boxCoefficientMean_deletion_bound (factorialUnfolding T) hs hV hH B k hr
    refine ⟨h.1, h.2.trans ?_⟩
    have hc : (((Finset.univ.image (copyOrdinate T)) \ K.image (copyOrdinate T)).card : ℝ) ≤
        (Finset.univ \ K).card := by exact_mod_cast image_loss_le (copyOrdinate T) Finset.univ K
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr B.lower_le_upper)) hV.le) (by positivity)

open scoped Classical in
private theorem price_exterior_factorial (a b H : ℝ) (hab : a ≤ b) (hH : 0 ≤ H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      ((((Finset.univ \ wideInghamPairBand T g).card : ℝ)*(b-a)) / factorialBoxLength T) *
        ((H*Real.log T)^k / k.factorial) ≤ C * Real.exp (-g) * (Real.log T)^k / Real.log T := by
  obtain ⟨E,hE,he⟩ := wideInghamBand_exterior_bound
  have hw := sub_nonneg.mpr hab
  refine ⟨2*Real.pi*E*(b-a)*H^k / k.factorial, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),he] with T ht hfar
  intro g hg
  have hT := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hv : 0 < factorialBoxLength T := div_pos (mul_pos hT hl) (by positivity)
  calc
    _ ≤ ((E*T*Real.exp (-g))*(b-a)/factorialBoxLength T) * ((H*Real.log T)^k / k.factorial) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hfar g hg) hw) hv.le) (by positivity)
    _ = _ := by
      unfold factorialBoxLength
      rw [mul_pow]
      field_simp [hT.ne',hl.ne',Real.pi_ne_zero]

open scoped Classical in
/-- Arbitrary center-dependent marks on occurrence labels satisfy the same
rate. The two length inequalities express that each label in the hull supplies
at most one mark and that only exterior labels can lose a mark. -/
theorem wideIngham_marked_list_loss_bound (a b : ℝ) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
    ∀ full kept : ℝ → List ℝ,
      (∀ z, (kept z).Sublist (full z)) →
      (∀ z w, w ∈ full z → w ∈ Icc (0:ℝ) 1) →
      (∀ z, ((full z).length : ℝ) ≤
        windowCount (position (factorialUnfolding T) T) Finset.univ a b z) →
      (∀ z, ((full z).length : ℝ) - (kept z).length ≤
        windowCount (position (factorialUnfolding T) T)
          (Finset.univ \ wideInghamPairBand T g) a b z) →
      Integrable (fun z => coefficient (full z) (k+1)) (boxCenterMeasure (factorialBoxLength T)) →
      Integrable (fun z => coefficient (kept z) (k+1)) (boxCenterMeasure (factorialBoxLength T)) →
      let μ := boxCenterMeasure (factorialBoxLength T)
      0 ≤ (∫ z, coefficient (full z) (k+1) ∂μ) - (∫ z, coefficient (kept z) (k+1) ∂μ) ∧
      (∫ z, coefficient (full z) (k+1) ∂μ) - (∫ z, coefficient (kept z) (k+1) ∂μ) ≤
        C * Real.exp (-g) * (Real.log T)^k / Real.log T := by
  obtain ⟨H,hH,hr⟩ := eventually_unfolded_window_count_bound a b
  obtain ⟨C,hC,hprice⟩ := price_exterior_factorial a b H hab hH.le k
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hr,hprice] with T ht hrow hcost
  intro g hg full kept hs hm hn hd hf hk
  have hl := Real.log_pos ht
  have hv : 0 < factorialBoxLength T := div_pos (mul_pos (zero_lt_one.trans ht) hl) (by positivity)
  let E := Finset.univ \ wideInghamPairBand T g
  let p := position (factorialUnfolding T) T
  have hi : Integrable (windowCount p E a b) (boxCenterMeasure (factorialBoxLength T)) :=
    (windowCount_integrableOn p E a b (factorialBoxLength T)).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨h0,hu⟩ := mean_coefficient_sublist_bound _ full kept (windowCount p E a b)
    (H := H * Real.log T) k hs hm (fun z => (hn z).trans (hrow z)) hd hf hk hi
  rw [integral_boxCenterMeasure hv (windowCount p E a b)] at hu
  exact ⟨h0,hu.trans ((mul_le_mul_of_nonneg_right
    (translatedWindow_integral_count_le p E hab hv) (by positivity)).trans (hcost g hg))⟩

/-- Quantitative simultaneous bound for occurrences and distinct heights at
order k+1. Keeping the division by log T also gives the correct first-order bound. -/
theorem wideIngham_factorial_loss_bound {m : ℕ} (B : DisjointBoxTest m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g → ∀ P : BoxPopulation,
      0 ≤ actualBoxCoefficient P T Finset.univ B (k+1) -
        actualBoxCoefficient P T (wideInghamPairBand T g) B (k+1) ∧
      actualBoxCoefficient P T Finset.univ B (k+1) -
        actualBoxCoefficient P T (wideInghamPairBand T g) B (k+1) ≤
        C * Real.exp (-g) * (Real.log T)^k / Real.log T := by
  obtain ⟨H,hH,hr⟩ := eventually_unfolded_window_count_bound B.lower B.upper
  obtain ⟨C,hC,hprice⟩ := price_exterior_factorial B.lower B.upper H B.lower_le_upper hH.le k
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hr,hprice] with T ht hrow hcost
  intro g hg P
  have hl := Real.log_pos ht
  have hv : 0 < factorialBoxLength T := div_pos (mul_pos (zero_lt_one.trans ht) hl) (by positivity)
  obtain ⟨hn,hu⟩ := actualBox_loss P T (wideInghamPairBand T g) B (mul_nonneg hH.le hl.le) k hv hrow
  exact ⟨hn,hu.trans (hcost g hg)⟩

/-- At margin at least k log log T, the order k+1 error is O(1/log T). -/
theorem wideIngham_factorial_loss_at_log_margin {m : ℕ} (B : DisjointBoxTest m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, (k:ℝ)*Real.log (Real.log T) ≤ g →
      ∀ P : BoxPopulation, |actualBoxCoefficient P T Finset.univ B (k+1) -
        actualBoxCoefficient P T (wideInghamPairBand T g) B (k+1)| ≤ C / Real.log T := by
  obtain ⟨C,hC,h⟩ := wideIngham_factorial_loss_bound B k
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hh hL
  intro g hg P
  have hl : 0 < Real.log T := zero_lt_one.trans_le hL
  have h0 : 0 ≤ (k:ℝ) * Real.log (Real.log T) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)
  obtain ⟨hn,hu⟩ := hh g (h0.trans hg) P
  rw [abs_of_nonneg hn]
  apply hu.trans
  apply div_le_div_of_nonneg_right _ hl.le
  rw [mul_assoc, ← Real.exp_log hl, ← Real.exp_nat_mul, ← Real.exp_add]
  have he := Real.exp_le_one_iff.mpr (show -g + (k:ℝ)*Real.log (Real.log T) ≤ 0 by
    linarith only [hg])
  exact (mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C)

/-- Order three uses the smaller explicit margin 2 log log T. -/
theorem wideIngham_third_factorial_loss {m : ℕ} (B : DisjointBoxTest m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ P : BoxPopulation,
      |actualBoxCoefficient P T Finset.univ B 3 -
        actualBoxCoefficient P T (wideInghamPairBand T (2*Real.log (Real.log T))) B 3| ≤
        C / Real.log T := by
  obtain ⟨C,hC,h⟩ := wideIngham_factorial_loss_at_log_margin B 2
  exact ⟨C,hC,h.mono (fun T ht => ht _ (by norm_num) )⟩

def commonFactorialMargin (T : ℝ) : ℝ := (Real.log (Real.log T))^2

/-- The half-width of the same band used at every order tends to zero. -/
theorem commonFactorialBand_halfWidth_tendsto :
    Tendsto (fun T : ℝ => inghamVoidBandEdge T (commonFactorialMargin T) - 1/2) atTop (𝓝 0) := by
  have hx := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).const_mul (9/4:ℝ)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul (3/4:ℝ)
  have h := h1.add h2
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ht
  simp only [Function.comp_apply, inghamVoidBandEdge, commonFactorialMargin, Real.exp_neg,
    Real.exp_log ht, pow_one]
  ring

/-- One shrinking band suffices for every fixed order and both counting conventions. -/
theorem commonInghamBand_factorial_loss_tendsto {m : ℕ} (B : DisjointBoxTest m)
    (P : BoxPopulation) (k : ℕ) :
    Tendsto (fun T => actualBoxCoefficient P T Finset.univ B k -
      actualBoxCoefficient P T (wideInghamPairBand T (commonFactorialMargin T)) B k)
      atTop (𝓝 0) := by
  cases k with
  | zero =>
    have hz (l : List ℝ) : coefficient l 0 = 1 := by cases l <;> rfl
    cases P <;> simp [actualBoxCoefficient,boxCoefficientMean,hz]
  | succ k =>
    obtain ⟨C,_,h⟩ := wideIngham_factorial_loss_at_log_margin B k
    have hx := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hlim : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
    apply squeeze_zero_norm' _ hlim
    filter_upwards [h, hx.eventually_ge_atTop (k:ℝ)] with T hh hT
    have hlog : 0 ≤ Real.log (Real.log T) := (Nat.cast_nonneg k).trans hT
    have hm : (k:ℝ)*Real.log (Real.log T) ≤ commonFactorialMargin T := by
      simpa [commonFactorialMargin,pow_two] using mul_le_mul_of_nonneg_right hT hlog
    exact hh _ hm P

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.wideIngham_third_factorial_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wideIngham_third_factorial_loss

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.commonInghamBand_factorial_loss_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commonInghamBand_factorial_loss_tendsto

end RiemannResearch.Analysis.ActualDistinctWindowDensity
