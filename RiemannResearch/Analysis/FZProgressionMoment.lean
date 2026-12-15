import RiemannResearch.Analysis.FZDyadicSampling
import Mathlib.Tactic

/-!
# Two single tapers suffice for prescribed-frequency Selberg tails

See RH/FZPhaseSelberg.md (3) for the arithmetic hypothesis, motivated
by Li and Radziwiłł, arXiv:1208.2684, Theorem 3 and Section 6.
All common translates here have the same bound.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- A single logarithmic taper, with no initial plateau after the first coefficient. -/
def taperProduct (X : ℕ) (t : ℝ) :=
  riemannZeta (linePoint t) * flatMollifier 1 X (linePoint t)

theorem taper_subtract {X Y : ℕ} (hx : 1 < X) (hy : X < Y) (s : ℂ) :
    ((Real.log Y - Real.log X : ℝ) : ℂ) * flatMollifier X Y s =
      (Real.log Y : ℂ) * flatMollifier 1 Y s - (Real.log X : ℂ) * flatMollifier 1 X s := by
  let f := fun k : ℕ => ((Real.log ((k : ℝ) + 1) - Real.log k : ℝ) : ℂ) *
    InghamMollifier.mollifier k s
  have h (a b : ℕ) (ha : 1 ≤ a) (hb : a < b) :
      ((Real.log b - Real.log a : ℝ) : ℂ) * flatMollifier a b s = ∑ k ∈ Finset.Ico a b, f k := by
    have hne : Real.log b - Real.log a ≠ 0 := (sub_pos.mpr
      (Real.log_lt_log (by exact_mod_cast ha : 0 < (a : ℝ)) (by exact_mod_cast hb))).ne'
    rw [flatMollifier, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← Complex.ofReal_mul, taperWeight, mul_div_cancel₀ _ hne]
  have h₁ := h 1 Y le_rfl (hx.trans hy)
  have h₂ := h 1 X le_rfl hx
  simp only [Nat.cast_one, Real.log_one, sub_zero] at h₁ h₂
  rw [h X Y hx.le hy, h₁, h₂, ← Finset.sum_Ico_consecutive f hx.le hy.le, add_sub_cancel_left]

/-- The shifted progression is arbitrary. All products are sampled before the phase supremum.
The two slopes allow rounding the single cutoff at any intermediate exponent. -/
def ProgressionMoment (α l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
    ∃ X : ℕ, 1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
      ∀ (v : ℝ) (J : Finset ℤ), (∀ j ∈ J, node α v j ∈ Icc (S / 2) (3 * S)) →
        (∑ j ∈ J, ‖taperProduct X (node α v j)‖ ^ 2) ≤ B * S

theorem progression_card {α S v : ℝ} (ha : 0 < α) (hs : 1 ≤ S) (J : Finset ℤ)
    (hj : ∀ j ∈ J, node α v j ∈ Icc (S / 2) (3 * S)) :
    (J.card : ℝ) ≤ (3 * α + 2) * S := by
  have hs' := zero_lt_one.trans_le hs
  have hsub : J ⊆ Finset.Icc ⌊-v⌋ ⌊3 * S * α - v⌋ := by
    intro j hj'
    obtain ⟨h1, h2⟩ := hj _ hj'
    rw [node, le_div_iff₀ ha] at h1
    rw [node, div_le_iff₀ ha] at h2
    apply Finset.mem_Icc.mpr
    refine ⟨?_, Int.le_floor.mpr (by linarith)⟩
    exact_mod_cast (show (⌊-v⌋ : ℝ) ≤ (j : ℝ) by
      linarith [Int.floor_le (-v), mul_pos hs' ha])
  have h0 : ⌊-v⌋ ≤ ⌊3 * S * α - v⌋ := Int.floor_mono (by linarith [mul_pos hs' ha])
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  rw [Int.card_Icc]
  have hi : (0 : ℤ) ≤ ⌊3 * S * α - v⌋ + 1 - ⌊-v⌋ := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
  push_cast
  linarith [Int.floor_le (3 * S * α - v), Int.lt_floor_add_one (-v)]

theorem flat_from_tapers {X Y : ℕ} (hx : 1 < X) (hy : X < Y) (t : ℝ) :
    ((Real.log Y - Real.log X : ℝ) : ℂ) * productError X Y t =
      (Real.log Y : ℂ) * taperProduct Y t - (Real.log X : ℂ) * taperProduct X t -
      ((Real.log Y - Real.log X : ℝ) : ℂ) := by
  unfold productError taperProduct
  rw [mul_sub, mul_one, mul_left_comm, taper_subtract hx hy]
  ring

theorem flat_taper_square {X Y : ℕ} {C : ℝ} (hx : 1 < X) (hy : X < Y)
    (hc : Real.log Y ≤ C * (Real.log Y - Real.log X)) (t : ℝ) :
    ‖productError X Y t‖ ^ 2 ≤
      3 * C ^ 2 * (‖taperProduct Y t‖ ^ 2 + ‖taperProduct X t‖ ^ 2) + 3 := by
  have hx' := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
  have hxy := Real.log_lt_log (by exact_mod_cast (zero_lt_one.trans hx) : 0 < (X : ℝ))
    (show (X : ℝ) < Y by exact_mod_cast hy)
  have hd := sub_pos.mpr hxy
  have h : ‖productError X Y t‖ ≤ C * ‖taperProduct Y t‖ + C * ‖taperProduct X t‖ + 1 := by
    apply le_of_mul_le_mul_left _ hd
    have he := norm_sub_le ((Real.log Y : ℂ) * taperProduct Y t -
      (Real.log X : ℂ) * taperProduct X t) ((Real.log Y - Real.log X : ℝ) : ℂ)
    rw [← flat_from_tapers hx hy t] at he
    have he' := he.trans (add_le_add
      (norm_sub_le ((Real.log Y : ℂ) * taperProduct Y t)
        ((Real.log X : ℂ) * taperProduct X t)) le_rfl)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx',
      abs_of_pos (hx'.trans hxy), abs_of_pos hd] at he'
    linarith only [he', mul_le_mul_of_nonneg_right hc (norm_nonneg (taperProduct Y t)),
      mul_le_mul_of_nonneg_right (hxy.le.trans hc) (norm_nonneg (taperProduct X t))]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (C * ‖taperProduct Y t‖ - C * ‖taperProduct X t‖),
    sq_nonneg (C * ‖taperProduct X t‖ - 1), sq_nonneg (C * ‖taperProduct Y t‖ - 1)]

theorem dyadic_of_progressions {α l u v w : ℝ} (ha : 0 < α) (hu : u < v) (hw : w ≤ 1)
    (h1 : ProgressionMoment α l u) (h2 : ProgressionMoment α v w) :
    DyadicSampling α l := by
  obtain ⟨A, hA, ha'⟩ := h1
  obtain ⟨B, hB, hb'⟩ := h2
  intro H hH
  let C := (v - u)⁻¹
  have hc : 0 < v - u := sub_pos.mpr hu
  refine ⟨3 * C ^ 2 * (B + A) + 3 * (3 * α + 2), by positivity, ?_⟩
  filter_upwards [ha', hb', eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (2 * H)]
    with S hX hY hs hH'
  obtain ⟨X, hx, hx', hxx, hmx⟩ := hX
  obtain ⟨Y, hy, hy', hyy, hmy⟩ := hY
  have hl := Real.log_pos hs
  have hxy : Real.log X < Real.log Y :=
    hxx.trans_lt ((mul_lt_mul_of_pos_right hu hl).trans_le hy')
  have hxy' : X < Y := by
    by_contra! he
    exact hxy.not_ge (Real.log_le_log (by exact_mod_cast zero_lt_one.trans hy)
      (by exact_mod_cast he))
  have hY' : Real.log Y ≤ Real.log S :=
    hyy.trans (mul_le_of_le_one_left hl.le hw)
  have hY'' : (Y : ℝ) ≤ S :=
    (Real.log_le_log_iff (by exact_mod_cast zero_lt_one.trans hy) (zero_lt_one.trans hs)).mp hY'
  have hC : Real.log Y ≤ C * (Real.log Y - Real.log X) := by
    unfold C
    rw [le_inv_mul_iff₀ hc]
    linarith only [hxx, hy', mul_le_mul_of_nonneg_left hY' hc.le]
  refine ⟨X, Y, hx.le, hxy', hY'', hx', ?_⟩
  intro z J hj y hy0
  let r := z + α * y
  have he (j : ℤ) : node α z j + y = node α r j := by
    unfold node r
    field_simp
    ring
  have hr : ∀ j ∈ J, node α r j ∈ Icc (S / 2) (3 * S) := by
    intro j hj'
    rw [← he]
    obtain ⟨h, h'⟩ := hj j hj'
    obtain ⟨h1, h2⟩ := abs_le.mp hy0
    constructor <;> linarith
  simp only [he]
  refine le_trans (Finset.sum_le_sum (s := J) (fun j _ => flat_taper_square hx hxy' hC
    (node α r j))) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hmy r J hr) (hmx r J hr))
    (by positivity : 0 ≤ 3 * C ^ 2), progression_card ha hs.le J hr]

/-- Uniformity in phase for every fixed width, including exact resonances. -/
theorem prescribed_phase {α l u v w b W : ℝ} (ha : 0 < α) (hu : u < v)
    (hw : w ≤ 1) (hW : 0 ≤ W) (hb : 0 ≤ b) (hb' : b < 1) (hl : b < 2 * l)
    (h1 : ProgressionMoment α l u) (h2 : ProgressionMoment α v w) :
    PhaseSelberg α W b := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show b / 2 < min l (1 / 2) by
    exact lt_min (by linarith) (by linarith))
  obtain ⟨hp₁, hp₂⟩ := lt_min_iff.mp hp'
  exact phaseSelberg_of_flatSampling ha hW hb (by linarith) (by linarith)
    (flatSampling_of_dyadic ha (by linarith : 0 < p) hp₁
      (dyadic_of_progressions ha hu hw h1 h2))

#print axioms flat_from_tapers
#print axioms dyadic_of_progressions
#print axioms prescribed_phase

end RiemannResearch.Analysis.FZInterval
