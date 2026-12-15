import RiemannResearch.Analysis.FZDampedModes
import RiemannResearch.Analysis.FZAnnularWindow
import RiemannResearch.Analysis.FZEndpointBudget
import RiemannResearch.Analysis.ActualSelbergOne
import Mathlib.Tactic

/-!
# Uniform short-arc estimates with horizontal exponential weights

For context see Ford and Zaharescu, https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf,
p. 2, reporting Fujii's unweighted discrepancy estimate. Here only an
upper bound for local counts is needed. The proof uses finite centered
Landau sums and the slope-one density estimate already in this project.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

theorem annular_count_upper :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≤ T * Real.log T := by
  have hπ : 1 / (2 * π) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  filter_upwards [(width_cost 0 1).eventually_lt_const hπ, eventually_gt_atTop (1 : ℝ)] with T h ht
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [add_zero, ← mul_div_assoc, mul_one, div_lt_iff₀ hl, one_mul, div_lt_iff₀ ht0] at h
  exact h.le.trans_eq (mul_comm _ _)

theorem damped_parameters {α W : ℝ} (ha : 0 < α) (hw : 0 ≤ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, ∃ a : ℝ,
      0 < n ∧ (n : ℝ) ≤ Real.log T ∧ 0 < a ∧ a ≤ 1 / 4 ∧
      a * Real.log T = D * Real.log (Real.log T) ∧
      2 * π * α * n ≤ Real.log T / 4 ∧ 1 ≤ (n : ℝ) * a ∧
      2 * π * α * radiusCut 1 1 (1 / 2) T 0 ≤ a ∧
      2 * π * W ≤ a * Real.log T ∧ Real.exp (-(n : ℝ) * a) ≤ a / 2 := by
  let p := 2 * π * α
  let H := 1 + 4 * p + 2 * π * W
  have hp : 0 < p := by unfold p; positivity
  have hw' : 0 ≤ 2 * π * W := by positivity
  have hH : 1 ≤ H := by unfold H; linarith
  have h0 := zero_lt_one.trans_le hH
  have h₁ : 4 * p ≤ H := by unfold H; linarith
  have h₂ : 2 * π * W ≤ H := by unfold H; linarith
  refine ⟨2 * H, by positivity, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * H)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ)),
    (thinRadius_tendsto (1 / 2)).eventually_le_const
      (by positivity : (0 : ℝ) < (1 / 4) / H)] with T hL hll hr
  let L := Real.log T
  let l := Real.log L
  have hl : 0 < L := (by positivity : 0 < 2 * H).trans_le hL
  have hll' : 1 ≤ l := hll
  let n := ⌊L / H⌋₊
  let a := H * radiusCut 1 1 (1 / 2) T 0
  have ha' : a = 2 * H * l / L := by
    unfold a radiusCut
    simp only [Nat.cast_one, one_mul, add_zero]
    change H * (l / ((1 - 1 / 2) * L)) = _
    field_simp
    ring
  have he : a * L = 2 * H * l := (eq_div_iff hl.ne').mp ha'
  have hf : (n : ℝ) * H ≤ L := (le_div_iff₀ h0).mp (Nat.floor_le (by positivity))
  have hf' : L < ((n : ℝ) + 1) * H := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one _)
  have hL' : 2 * H ≤ L := hL
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div h0).mpr (by linarith))
  have hn' : L ≤ 2 * (n : ℝ) * H := by nlinarith
  have hpos : 0 < a := by rw [ha']; have := zero_lt_one.trans_le hll'; positivity
  have hna : l ≤ (n : ℝ) * a := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc (n : ℝ), he]
    linarith only [mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hll')]
  refine ⟨n, a, hn, (le_mul_of_one_le_right (Nat.cast_nonneg _) hH).trans hf, hpos, ?_, he, ?_,
    hll'.trans hna, ?_, ?_, ?_⟩
  · unfold a
    rw [mul_comm]
    exact (le_div_iff₀ h0).mp hr
  · change p * n ≤ L / 4
    linarith only [hf, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) n)]
  · change p * radiusCut 1 1 (1 / 2) T 0 ≤ H * radiusCut 1 1 (1 / 2) T 0
    exact mul_le_mul_of_nonneg_right (by linarith) (nonneg_of_mul_nonneg_right hpos.le h0)
  · change _ ≤ a * L
    rw [he]
    nlinarith
  · have hq : Real.exp (-(n : ℝ) * a) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
    refine hq.trans ?_
    unfold l
    rw [Real.exp_neg, Real.exp_log hl, ← one_div, div_le_iff₀ hl]
    nlinarith [one_le_mul_of_one_le_of_one_le hH hll']

theorem phaseWindow_unweighted {α W : ℝ} (ha : 0 < α) (hw : 0 ≤ W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,
      phaseWindow α 0 T z W ≤ B * T * Real.log (Real.log T) := by
  obtain ⟨C, hC, hc⟩ := damped_sum_bound ha
  obtain ⟨D, hD, hd⟩ := damped_parameters ha hw
  obtain ⟨F, hF, hf⟩ := selberg_exterior uniformSelbergDensity_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨128 * D * (2 + C + 2 * F), by positivity, ?_⟩
  filter_upwards [hd, hf, annular_count_upper, eventually_gt_atTop (1 : ℝ)] with T hh ht hN hT
  obtain ⟨n, a, hn, hnL, ha₀, ha₁, he, hband, hna, hcore, hwidth, htail⟩ := hh
  have hl := Real.log_pos hT
  have hT' := zero_lt_one.trans hT
  have hE : exterior T (1 / 2) (radiusCut 1 1 (1 / 2) T 0) ≤ F * T := by
    simpa using ht 0 le_rfl
  intro z
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    damped_detect ha hl ha₀ ha₁ hband hna hcore hwidth htail z i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_one] at h
  have hu : phaseWindow α 0 T z W ≤ 128 * a *
      ((∑ i : Copies T, (dampedReading α T z a n i).re) + (Ncount 0 T : ℝ) +
        2 * n * exterior T (1 / 2) (radiusCut 1 1 (1 / 2) T 0)) := by
    simpa only [phaseWindow, tilt, zero_mul, Real.exp_zero, exterior, badWeightedSum,
      FiniteStrictTail.badSum] using h
  refine hu.trans ?_
  rw [show 128 * D * (2 + C + 2 * F) * T * Real.log (Real.log T) =
      128 * a * ((2 + C + 2 * F) * T * Real.log T) by
    linear_combination -128 * (2 + C + 2 * F) * T * he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hc T hT n hn hband z a ha₀.le, hN,
    mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * (n : ℝ)),
    mul_le_mul_of_nonneg_right hnL (by positivity : 0 ≤ C * T),
    mul_le_mul_of_nonneg_right hnL (by positivity : 0 ≤ F * T)]

theorem phaseWindow_split {T c : ℝ} (ht : 1 < T) (hc : 0 ≤ c) (α z W δ : ℝ) :
    phaseWindow α c T z W ≤ Real.exp (c * Real.log T * δ) * phaseWindow α 0 T z W +
      exterior T c δ := by
  have hl := Real.log_pos ht
  unfold phaseWindow exterior badWeightedSum FiniteStrictTail.badSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : Real.log T * |offset (point α T i) z| ≤ W
  · rw [if_pos hi, if_pos hi]
    simp only [tilt, zero_mul, Real.exp_zero, mul_one]
    split
    · exact le_add_of_nonneg_left (Real.exp_nonneg _)
    rename_i hd
    rw [add_zero, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hd) (by positivity)
  rw [if_neg hi, if_neg hi, mul_zero, zero_add]
  split <;> positivity

/-- Balancing threshold r = log(L / log L) in scaled horizontal displacement. -/
def windowLoss (c T : ℝ) := (Real.log T) ^ c * (Real.log (Real.log T)) ^ (1 - c)

theorem windowLoss_balance {L : ℝ} (hl : 1 < L) (c : ℝ) :
    let r := Real.log (L / Real.log L)
    Real.exp (c * r) * Real.log L = L ^ c * (Real.log L) ^ (1 - c) ∧
    L * Real.exp (-((1 - c) * L) * (r / L)) = L ^ c * (Real.log L) ^ (1 - c) := by
  have hL := zero_lt_one.trans hl
  have hh := Real.log_pos hl
  dsimp only
  rw [Real.log_div hL.ne' hh.ne', Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hh,
    ← Real.exp_add]
  constructor
  · conv_lhs => rhs; rw [← Real.exp_log hh]
    rw [← Real.exp_add]
    congr 1
    ring
  · conv_lhs => lhs; rw [← Real.exp_log hL]
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring

theorem phaseWindow_weighted {α W c : ℝ} (ha : 0 < α) (hw : 0 ≤ W)
    (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,
      phaseWindow α c T z W ≤ B * T * windowLoss c T := by
  obtain ⟨B, hB, hu⟩ := phaseWindow_unweighted ha hw
  obtain ⟨C, H, hC, hH, hd⟩ := uniformSelbergDensity_one
  have hd' := sub_pos.mpr hc'
  refine ⟨B + 2 * C * (1 + c / (1 - c)), by positivity, ?_⟩
  filter_upwards [hu, eventually_ge_atTop H,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with T hb ht hL
  have hT := hH.trans_le ht
  have h0 := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  let L := Real.log T
  let r := Real.log (L / Real.log L)
  have hh : 0 < Real.log L := Real.log_pos hL
  have hr : 0 ≤ r := Real.log_nonneg ((one_le_div hh).mpr
    (by linarith [Real.log_le_sub_one_of_pos hl] : Real.log (Real.log T) ≤ Real.log T))
  have he := exterior_scaled hT hc hc' (K := 2 * C * T * L) (by dsimp [L]; positivity)
    (δ := r / L) (div_nonneg hr hl.le)
    (fun t hx => strictTail_of_selbergDensity T C 1 t h0 hx (hd T ht))
  obtain ⟨h₁, h₂⟩ := windowLoss_balance hL c
  change Real.exp (c * r) * Real.log L = windowLoss c T at h₁
  change L * Real.exp (-((1 - c) * L) * (r / L)) = windowLoss c T at h₂
  intro z
  refine (phaseWindow_split hT hc α z W (r / L)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hb z) (Real.exp_nonneg _)) he).trans_eq ?_)
  rw [show c * Real.log T * (r / L) = c * r by unfold L; field_simp]
  change Real.exp (c * r) * (B * T * Real.log L) + 2 * C * T * L * (1 + c / (1 - c)) *
    Real.exp (-((1 - c) * L) * (r / L)) = _
  linear_combination B * T * h₁ + (2 * C * T * (1 + c / (1 - c))) * h₂

#print axioms phaseWindow_weighted

end RiemannResearch.Analysis.FZInterval
