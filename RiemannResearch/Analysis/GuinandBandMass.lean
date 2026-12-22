import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.GaussianCellGeometry
import RiemannResearch.Analysis.MontgomeryCauchyGram
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Dilated Cauchy rows for a localized prime band

The unit-cell input is MontgomeryLocalMass.actual_cell_occupancy_bound.
Coarsening the cells costs just their integer width. The argument counts
every occurrence and is unconditional.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.GuinandTwinBand
open ActualZeroOrdinate LocalizedTwins MontgomeryLocalMass MontgomeryPoisson
  GaussianCellGeometry

private theorem coarse_occupancy {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ s.image (fun i => ⌊x i⌋), occupancy s (fun i => ⌊x i⌋) a ≤ C)
    {D : ℕ} (hD : 0 < D) (a : ℤ) :
    occupancy s (fun i => ⌊x i / (D : ℝ)⌋) a ≤ (D : ℝ) * C := by
  classical
  let t := s.filter (fun i => ⌊x i / (D : ℝ)⌋ = a)
  let f := fun i => ⌊x i⌋
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have him : t.image f ⊆ Finset.Ico (a * D) ((a+1) * D) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have he : ⌊x i / (D : ℝ)⌋ = a := (Finset.mem_filter.mp hi).2
    have hl := Int.floor_le (x i / (D : ℝ))
    have hu := Int.lt_floor_add_one (x i / (D : ℝ))
    rw [he] at hl hu
    refine Finset.mem_Ico.mpr ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
    · push_cast
      exact (le_div_iff₀ hD').mp hl
    · push_cast
      exact (div_lt_iff₀ hD').mp hu
  have hcard : (t.image f).card ≤ D := by
    have hc := Finset.card_le_card him
    rw [Int.card_Ico, show (a + 1) * (D : ℤ) - a * D = (D : ℤ) by ring,
      Int.toNat_natCast] at hc
    exact hc
  calc
    _ = ∑ _i ∈ t, (1 : ℝ) := by simp [occupancy, t]
    _ = ∑ b ∈ t.image f, occupancy t f b * 1 := sum_by_cells t f (fun _ => 1)
    _ ≤ ∑ _b ∈ t.image f, C := by
      apply Finset.sum_le_sum
      intro b hb
      rw [mul_one]
      have hm : b ∈ s.image f := Finset.image_mono f hsub hb
      refine le_trans ?_ (h b hm)
      have hc : (t.filter (fun i => f i = b)).card ≤
          (s.filter (fun i => f i = b)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      exact Nat.cast_le.mpr hc
    _ = ((t.image f).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

/-- The width cost in the Cauchy row is linear, uniformly in its center. -/
theorem dilated_row :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ D : ℕ, 0 < D → ∀ y : ℝ,
      (∑ i : Copies T, 1 / (1 + ((copyOrdinate T i - y) / (D : ℝ))^2)) ≤
        C * (D : ℝ) * Real.log (T + 3) := by
  obtain ⟨A,hA,ha⟩ := actual_cell_occupancy_bound
  refine ⟨32 * A, by positivity, ?_⟩
  intro T ht D hD y
  have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ A * Real.log (T+3) := by positivity
  have hm := coarse_occupancy (Finset.univ : Finset (Copies T))
    (fun i => -copyOrdinate T i) hc (ha T ht) hD
  have hr := cauchy_row_le_of_occupancy (Finset.univ : Finset (Copies T))
    (fun i => -copyOrdinate T i / (D : ℝ)) ((D : ℝ) * (A * Real.log (T+3)))
    (by positivity) (fun a _ => hm a) (-y / (D : ℝ))
  refine le_trans ?_ (hr.trans_eq (by ring))
  apply Finset.sum_le_sum
  intro i _
  rw [show -y / (D : ℝ) - -copyOrdinate T i / (D : ℝ) =
    (copyOrdinate T i - y) / (D : ℝ) by ring, cauchyWeight]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [sq_nonneg ((copyOrdinate T i - y) / (D : ℝ))]

/-- Uniform mass of the zero copies under the envelope at width 8X. -/
theorem band_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ i : Copies (2 * height X), 1 / (1 + ((copyOrdinate (2 * height X) i -
        3 * height X / 2) / (8 * (X : ℝ)))^2)) ≤ C * X * Real.log X := by
  obtain ⟨A,hA,ha⟩ := dilated_row
  refine ⟨24 * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with X hx
  have hx' : (3 : ℝ) ≤ X := by exact_mod_cast hx
  have hh : 0 ≤ 2 * height X := by unfold height; positivity
  have h := ha (2 * height X) hh (8 * X) (by omega) (3 * height X / 2)
  push_cast at h
  have hlt : 2 * height X + 3 ≤ (X : ℝ)^3 := by
    unfold height
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hx' 2,
      mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg (X : ℝ))]
  have hg := Real.log_le_log (by linarith : 0 < 2 * height X + 3) hlt
  rw [Real.log_pow] at hg
  push_cast at hg
  refine h.trans ?_
  calc
    _ ≤ A * (8 * (X : ℝ)) * (3 * Real.log X) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

end RiemannResearch.Analysis.GuinandTwinBand
