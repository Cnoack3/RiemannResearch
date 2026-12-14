import RiemannResearch.RH.NymanFoldedLeakage
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.RH.NymanFoldedGram
import RiemannResearch.RH.NymanFoldedProduct
import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Cellwise energies of the least-squares and exact lifts

The two energies in the scalar criterion are finite sums over the same cells.
We use the physical interval, so each integral already contains the mesh factor.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

/-- The physical cell, with endpoints as in the grid projection. -/
def bin (Q j : ℕ) : Set ℝ := {t | ⌊t * (Q : ℝ)⌋₊ = j}

theorem measurableSet_bin (Q j : ℕ) : MeasurableSet (bin Q j) :=
  (show Measurable (fun x : ℝ => x * Q) from measurable_id.mul measurable_const).nat_floor
    (measurableSet_singleton j)

/-- The inner product with an unnormalized cell is the integral over it. -/
theorem cell_inner_integral (Q j : ℕ) (v : Hilbert) :
    ⟪cell Q j, v⟫_ℂ = ∫ t in bin Q j, v t ∂intervalMeasure := by
  rw [L2.inner_def, ← integral_indicator (measurableSet_bin Q j)]
  apply integral_congr_ae
  filter_upwards [cell_ae Q j] with t ht
  rw [ht]
  by_cases h : j = ⌊t * (Q : ℝ)⌋₊
  · rw [if_pos h, indicator_of_mem (show t ∈ bin Q j from h.symm)]
    simp
  · rw [if_neg h, indicator_of_notMem (show t ∉ bin Q j from Ne.symm h), inner_zero_left]

def binMean (Q j : ℕ) (v : Hilbert) : ℂ :=
  (Q : ℂ) * ∫ t in bin Q j, v t ∂intervalMeasure

private theorem cell_pair {Q i : ℕ} (hi : i ∈ Finset.Ico 2 (Q - 1)) (j : ℕ) :
    ⟪cell Q i, cell Q j⟫_ℂ = if i = j then 1 / (Q:ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
    change (‖cell Q i‖ : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, cell_sq hi]
    simp
  rw [if_neg h, L2.inner_def, ← integral_zero ℝ ℂ (μ := intervalMeasure)]
  apply integral_congr_ae
  filter_upwards [cell_ae Q i, cell_ae Q j] with t hi' hj'
  rw [hi', hj']
  by_cases ht : i = ⌊t * (Q : ℝ)⌋₊
  · rw [if_neg (show j ≠ ⌊t * (Q : ℝ)⌋₊ from fun e => h (ht.trans e.symm)), inner_zero_right]
  · rw [if_neg ht, inner_zero_left]

theorem cell_projection_mean {Q i : ℕ} (hi : i ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) :
    ∀ᵐ t ∂intervalMeasure, t ∈ bin Q i →
      ((cells Q).starProjection v) t = binMean Q i v := by
  have hm : cell Q i ∈ cells Q := Submodule.subset_span ⟨i, hi, rfl⟩
  unfold binMean
  rw [← cell_inner_integral, ← Submodule.starProjection_eq_self_iff.mpr hm,
    Submodule.inner_starProjection_left_eq_right]
  suffices hs : ∀ w ∈ cells Q, ∀ᵐ t ∂intervalMeasure, t ∈ bin Q i →
      w t = (Q : ℂ) * ⟪cell Q i, w⟫_ℂ from
    hs _ ((cells Q).starProjection_apply_mem v)
  intro w hw
  refine Submodule.span_induction
    (p := fun (z : Hilbert) _ => ∀ᵐ t ∂intervalMeasure, t ∈ bin Q i →
      z t = (Q : ℂ) * ⟪cell Q i, z⟫_ℂ) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, _, rfl⟩
    have hQ : (Q:ℂ) ≠ 0 := by
      have := Finset.mem_Ico.mp hi
      exact_mod_cast (show Q ≠ 0 by omega)
    filter_upwards [cell_ae Q j] with t ht
    intro h
    change ⌊t * (Q : ℝ)⌋₊ = i at h
    rw [ht, h, cell_pair hi]
    by_cases hij : i = j
    · subst j
      simp [hQ]
    · simp [hij, Ne.symm hij]
  · filter_upwards [Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht
    intro _
    rw [inner_zero_right, mul_zero]
    exact ht
  · intro u z _ _ hu hz
    filter_upwards [hu, hz, Lp.coeFn_add u z] with t h k he
    intro ht
    rw [he, Pi.add_apply, h ht, k ht, inner_add_right, mul_add]
  · intro c u _ hu
    filter_upwards [hu, Lp.coeFn_smul c u] with t h he
    intro ht
    rw [he, Pi.smul_apply, h ht, smul_eq_mul, inner_smul_right, mul_left_comm]

private theorem cells_supported {Q : ℕ} {v : Hilbert} (hv : v ∈ cells Q) :
    ∀ᵐ t ∂intervalMeasure, ⌊t * (Q : ℝ)⌋₊ ∉ Finset.Ico 2 (Q - 1) → v t = 0 := by
  refine Submodule.span_induction
    (p := fun (z : Hilbert) _ => ∀ᵐ t ∂intervalMeasure,
      ⌊t * (Q : ℝ)⌋₊ ∉ Finset.Ico 2 (Q - 1) → z t = 0)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, rfl⟩
    filter_upwards [cell_ae Q i] with t ht
    intro hout
    rw [ht, if_neg (show i ≠ ⌊t * (Q : ℝ)⌋₊ from fun e => hout (e ▸ hi))]
  · filter_upwards [Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht
    exact fun _ => ht
  · intro v w _ _ hv hw
    filter_upwards [hv, hw, Lp.coeFn_add v w] with t h k hsum
    intro ht
    rw [hsum, Pi.add_apply, h ht, k ht, add_zero]
  · intro c v _ hv
    filter_upwards [hv, Lp.coeFn_smul c v] with t h he
    intro ht
    rw [he, Pi.smul_apply, h ht, smul_zero]

/-- Integrated variance in a single physical cell. -/
def binEnergy (Q j : ℕ) (v : Hilbert) : ℝ :=
  ∫ t in bin Q j, ‖v t - binMean Q j v‖ ^ 2 ∂intervalMeasure

/-- A retained physical cell has mass exactly the reciprocal mesh size. -/
theorem bin_measure_real {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) :
    intervalMeasure.real (bin Q j) = 1 / (Q : ℝ) := by
  have he : ‖cell Q j‖ ^ 2 = intervalMeasure.real (bin Q j) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold cell
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    simp [bin]
  rw [cell_sq hj] at he
  exact he.symm

/-- The unnormalized cell integral in terms of its mean. -/
theorem bin_integral_eq_mean {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) :
    (∫ t in bin Q j, v t ∂intervalMeasure) =
      (1 / (Q : ℝ)) • binMean Q j v := by
  have hQ : Q ≠ 0 := by
    have h := Finset.mem_Ico.mp hj
    omega
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  dsimp [binMean]
  simp [Complex.real_smul, ← mul_assoc, hQc]

/-- Exact expansion at an arbitrary cell constant, with the signed cross term
retained. No head-space membership is required. -/
theorem bin_shift_energy (Q j : ℕ) (v : Hilbert) (c : ℂ) :
    (∫ t in bin Q j, ‖v t - c‖ ^ 2 ∂intervalMeasure) =
      (∫ t in bin Q j, ‖v t‖ ^ 2 ∂intervalMeasure) -
        2 * ⟪c, ∫ t in bin Q j, v t ∂intervalMeasure⟫_ℝ +
        intervalMeasure.real (bin Q j) * ‖c‖ ^ 2 := by
  have hv : Integrable (fun t => v t)
      (intervalMeasure.restrict (bin Q j)) :=
    integrableOn_Lp_of_measure_ne_top v (by norm_num) (measure_ne_top _ _)
  have hv₂ : Integrable (fun t => ‖v t‖ ^ 2)
      (intervalMeasure.restrict (bin Q j)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℝ) v v).restrict
  have hinner : Integrable (fun t => ⟪c, v t⟫_ℝ)
      (intervalMeasure.restrict (bin Q j)) :=
    Integrable.const_inner (𝕜 := ℝ) c hv
  have hexpand : (fun t : ℝ => ‖v t - c‖ ^ 2) =
      fun t => (‖v t‖ ^ 2 - 2 * ⟪c, v t⟫_ℝ) + ‖c‖ ^ 2 := by
    funext t
    rw [norm_sub_sq_real, real_inner_comm (v t) c]
  rw [hexpand,
    integral_add (hv₂.sub' (hinner.const_mul 2)) (integrable_const _),
    integral_sub hv₂ (hinner.const_mul 2), integral_const_mul,
    integral_inner hv c, setIntegral_const, smul_eq_mul]

/-- The centered cell energy is the second moment minus the squared mean,
with the physical normalization left explicit. -/
theorem binEnergy_eq {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) :
    binEnergy Q j v =
      (∫ t in bin Q j, ‖v t‖ ^ 2 ∂intervalMeasure) -
        ‖binMean Q j v‖ ^ 2 / (Q : ℝ) := by
  rw [binEnergy, bin_shift_energy, bin_integral_eq_mean hj,
    real_inner_smul_right, real_inner_self_eq_norm_sq, bin_measure_real hj]
  ring

/-- Exact best-constant remainder. A proposed reflection-based constant can
be compared with the true cell mean without discarding a nonnegative term. -/
theorem binEnergy_best_constant {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) (c : ℂ) :
    (∫ t in bin Q j, ‖v t - c‖ ^ 2 ∂intervalMeasure) =
      binEnergy Q j v + ‖binMean Q j v - c‖ ^ 2 / (Q : ℝ) := by
  rw [bin_shift_energy, binEnergy_eq hj, bin_integral_eq_mean hj,
    real_inner_smul_right, bin_measure_real hj, norm_sub_sq_real,
    real_inner_comm (binMean Q j v) c]
  ring

theorem binEnergy_nonneg (Q j : ℕ) (v : Hilbert) :
    0 ≤ binEnergy Q j v :=
  integral_nonneg fun _ => sq_nonneg _

theorem binEnergy_le_energy {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) :
    binEnergy Q j v ≤
      ∫ t in bin Q j, ‖v t‖ ^ 2 ∂intervalMeasure := by
  rw [binEnergy_eq hj]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem binEnergy_le_shift {Q j : ℕ}
    (hj : j ∈ Finset.Ico 2 (Q - 1)) (v : Hilbert) (c : ℂ) :
    binEnergy Q j v ≤
      ∫ t in bin Q j, ‖v t - c‖ ^ 2 ∂intervalMeasure := by
  rw [binEnergy_best_constant hj]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem head_fluctuation_cells {Q : ℕ} (hQ : 3 ≤ Q) {v : Hilbert} (hv : v ∈ headSpace Q) :
    ‖v - (cells Q).starProjection v‖ ^ 2 =
      ∑ j ∈ Finset.Ico 2 (Q - 1), binEnergy Q j v := by
  let m := (cells Q).starProjection v
  let e : ℝ → ℝ := fun t => ‖(v - m) t‖ ^ 2
  have hi : Integrable e intervalMeasure := by
    simpa only [e, real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℝ) (v - m) (v - m))
  have he : ‖v - m‖ ^ 2 = ∫ t, e t ∂intervalMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [e, real_inner_self_eq_norm_sq]
  rw [he]
  let s := Finset.Ico 2 (Q - 1)
  calc
    _ = ∫ t, ∑ j ∈ s, (bin Q j).indicator e t ∂intervalMeasure := by
      apply integral_congr_ae
      filter_upwards [head_supported hQ hv, cells_supported ((cells Q).starProjection_apply_mem v),
        Lp.coeFn_sub v m] with t hv' hm' he'
      by_cases ht : ⌊t * (Q : ℝ)⌋₊ ∈ s
      · rw [Finset.sum_eq_single_of_mem _ ht]
        · rw [indicator_of_mem (show t ∈ bin Q ⌊t * (Q : ℝ)⌋₊ from rfl)]
        · intro j _ hj
          rw [indicator_of_notMem (show t ∉ bin Q j from Ne.symm hj)]
      · have hz : e t = 0 := by
          have hm : m t = 0 := hm' ht
          have hzero : (v - m) t = 0 := by
            exact he'.trans (by rw [Pi.sub_apply, hv' ht, hm, sub_zero])
          change ‖(v - m) t‖ ^ 2 = 0
          rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        simp [Set.indicator, hz]
    _ = ∑ j ∈ s, binEnergy Q j v := by
      rw [integral_finsetSum s (fun j _ => hi.indicator (measurableSet_bin Q j))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_indicator (measurableSet_bin Q j)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := intervalMeasure) (measurableSet_bin Q j),
        ae_restrict_of_ae (cell_projection_mean hj v),
        ae_restrict_of_ae (Lp.coeFn_sub v m)] with t ht hm he'
      have hm' : m t = binMean Q j v := hm ht
      simp only [e, he', Pi.sub_apply, hm']

theorem leakage_cells {Q : ℕ} (hQ : 3 ≤ Q) (x : Hilbert) :
    leakage Q x = ∑ j ∈ Finset.Ico 2 (Q - 1),
      binEnergy Q j ((headSpace Q).starProjection ((cells Q).starProjection x)) :=
  head_fluctuation_cells hQ ((headSpace Q).starProjection_apply_mem _)

theorem exactCost_cells {Q : ℕ} (hQ : 3 ≤ Q) (x : Hilbert) :
    exactCost Q x = ∑ j ∈ Finset.Ico 2 (Q - 1),
      binEnergy Q j (synthesize Q ((cells Q).orthogonalProjectionOnto x)) := by
  let y := (cells Q).orthogonalProjectionOnto x
  have hv : synthesize Q y ∈ headSpace Q := (headSpace Q).starProjection_apply_mem _
  rw [← head_fluctuation_cells hQ hv,
    show (cells Q).starProjection (synthesize Q y) = (y : Hilbert) from
      congrArg Subtype.val (mean_synthesize Q y)]
  rfl

/-- The loss at half the usual price for within-cell fluctuations.
By Pythagoras this is the cell-mean error squared plus half the fluctuation energy. -/
def halfPriceLoss (Q : ℕ) (x v : Hilbert) : ℝ :=
  ‖(cells Q).starProjection x - v‖ ^ 2 - ‖(cells Q)ᗮ.starProjection v‖ ^ 2 / 2

/-- Exact remainder controlling how much a cheaper fluctuation penalty can save. -/
theorem halfPrice_remainder (Q : ℕ) (x : Hilbert) {v : Hilbert} (hv : v ∈ headSpace Q) :
    headGap Q x - halfPriceLoss Q x v =
      leakage Q x - ‖(cells Q).starProjection v - resolvent Q x‖ ^ 2 -
        ‖(cells Q)ᗮ.starProjection v - spill Q x - spill Q x‖ ^ 2 / 2 := by
  let V := headSpace Q
  let M := cells Q
  let y := M.starProjection x
  let p := V.starProjection y
  let a := Mᗮ.starProjection v
  let z := spill Q x
  have hz : Mᗮ.starProjection p = z := Submodule.starProjection_orthogonal_val p
  have h₁ := Submodule.norm_sq_eq_add_norm_sq_starProjection (y - v) V
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    Submodule.starProjection_eq_self_iff.mpr hv, show y - v - (V.starProjection y - v) = y - p by
      unfold p; abel] at h₁
  have h₂ := Submodule.norm_sq_eq_add_norm_sq_starProjection (v - p) M
  rw [map_sub, map_sub, hz, norm_sub_rev v p] at h₂
  have h₃ := norm_add_sq_real (a - z) z
  rw [sub_add_cancel] at h₃
  have h₄ := norm_sub_sq_real (a - z) z
  change ‖y - p‖ ^ 2 - (‖y - v‖ ^ 2 - ‖a‖ ^ 2 / 2) =
    ‖z‖ ^ 2 - ‖M.starProjection v - M.starProjection p‖ ^ 2 - ‖a - z - z‖ ^ 2 / 2
  change ‖y - v‖ ^ 2 = ‖p - v‖ ^ 2 + ‖y - p‖ ^ 2 at h₁
  change ‖p - v‖ ^ 2 = ‖M.starProjection v - M.starProjection p‖ ^ 2 + ‖a - z‖ ^ 2 at h₂
  linarith only [h₁, h₂, h₃, h₄]

/-- Difference of the two optimal values, represented as a supremum of savings. -/
def priceDrop (Q : ℕ) (x : Hilbert) : ℝ :=
  ⨆ v : headSpace Q, headGap Q x - halfPriceLoss Q x v

theorem priceDrop_bounds (Q : ℕ) (x : Hilbert) :
    leakage Q x / 2 ≤ priceDrop Q x ∧ priceDrop Q x ≤ leakage Q x := by
  let f := fun v : headSpace Q => headGap Q x - halfPriceLoss Q x v
  have hu (v : headSpace Q) : f v ≤ leakage Q x := by
    unfold f
    rw [halfPrice_remainder Q x v.property]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (sq_nonneg _))
  refine ⟨?_, ciSup_le hu⟩
  let v := (headSpace Q).orthogonalProjectionOnto ((cells Q).starProjection x)
  have h := le_ciSup (show BddAbove (Set.range f) from
    ⟨leakage Q x, by rintro _ ⟨w,rfl⟩; exact hu w⟩) v
  have he : (cells Q)ᗮ.starProjection (v : Hilbert) = spill Q x :=
    Submodule.starProjection_orthogonal_val _
  have hf : f v = leakage Q x / 2 := by
    unfold f halfPriceLoss
    rw [he]
    change headGap Q x - (headGap Q x - leakage Q x / 2) = _
    ring
  rw [hf] at h
  exact h

/-- A second sufficient condition using only a difference of optimal losses. -/
theorem rh_of_constant_priceDrop_product
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N,
      exactCost Q unitVector * priceDrop Q unitVector < ε) : RiemannHypothesis := by
  apply rh_of_constant_leakage_product
  intro ε hε N
  obtain ⟨Q,hQ,h⟩ := hp (ε / 2) (half_pos hε) N
  refine ⟨Q,hQ,?_⟩
  have hle := mul_le_mul_of_nonneg_left (priceDrop_bounds Q unitVector).1
    (show 0 ≤ exactCost Q unitVector from sq_nonneg _)
  linarith only [hle, h]

end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
