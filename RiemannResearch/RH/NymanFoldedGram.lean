import RiemannResearch.RH.NymanContinuousSpace
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Positivity
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.Analysis.CompressedSpectralCutoff
import RiemannResearch.RH.NymanGeneratorModulus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RiemannResearch.RH.NymanFoldedSpectrum
/-! # Invertibility of the actual Nyman cell compression

A column with numerator j+1 has value one on cell j and vanishes on
later cells. The triangular test gives an invertible compression and
an intrinsic fluctuation Gram operator, without a choice of eigenvectors.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
open RiemannResearch.Analysis.CompressedSpectralCutoff
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

private def liftColumn (Q j : ℕ) : Hilbert :=
  (-1 : ℂ) • generator (((j:ℝ) + 1) / Q) +
    (1 - (j:ℂ)) • generator (1 / Q) + (j:ℂ) • generator (2 / Q)

private theorem liftColumn_mem {Q j : ℕ} (hj : j ∈ Finset.Ico 2 (Q - 1)) :
    liftColumn Q j ∈ grid Q := by
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  have hQ : (3:ℝ) ≤ Q := by exact_mod_cast (show 3 ≤ Q by omega)
  have hp : (0:ℝ) < Q := by linarith
  have hlt : (j:ℝ) + 1 < Q := by exact_mod_cast (show j+1 < Q by omega)
  refine ⟨Fin 3, Finset.univ, ![((j:ℝ) + 1) / Q, 1 / Q, 2 / Q],
    ![(-1:ℂ), 1 - (j:ℂ), (j:ℂ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i
    · exact ⟨by change 0 < ((j:ℝ) + 1) / Q; positivity, (div_lt_one hp).mpr hlt⟩
    · exact ⟨one_div_pos.mpr hp, (div_lt_one hp).mpr (by linarith)⟩
    · exact ⟨by change 0 < 2 / (Q:ℝ); positivity, (div_lt_one hp).mpr (by linarith)⟩
  · intro i _
    fin_cases i
    · exact ⟨(j:ℤ) + 1, by change ((j:ℝ) + 1) / Q * Q = _; simp [hp.ne']⟩
    · exact ⟨1, by change 1 / (Q:ℝ) * Q = _; simp [hp.ne']⟩
    · exact ⟨2, by change 2 / (Q:ℝ) * Q = _; simp [hp.ne']⟩
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    ring
  · simp only [liftColumn, Fin.sum_univ_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]

private theorem liftColumn_ae (Q j : ℕ) :
    ∀ᵐ t ∂intervalMeasure, t ∈ Ioc (2/(Q:ℝ)) 1 →
      clip Q (liftColumn Q j) t = (⌊(((j:ℝ)+1)/Q)/t⌋ : ℂ) := by
  let a := ((j:ℝ) + 1) / Q
  let l := 1 / (Q:ℝ)
  let r := 2 / (Q:ℝ)
  let v := (-1:ℂ) • generator a
  let w := (1-(j:ℂ)) • generator l
  let u := (j:ℂ) • generator r
  filter_upwards [clip_ae Q (liftColumn Q j), Lp.coeFn_add (v+w) u,
    Lp.coeFn_add v w, Lp.coeFn_smul (-1:ℂ) (generator a),
    Lp.coeFn_smul (1-(j:ℂ)) (generator l), Lp.coeFn_smul (j:ℂ) (generator r),
    generator_ae a, generator_ae l, generator_ae r] with t ht he hf h₁ h₂ h₃ ha hl hr
  intro hm
  have h0 : 0 < t := lt_of_le_of_lt (by positivity) hm.1
  have hfl : ⌊l/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨by unfold l; positivity, (div_lt_one h0).mpr
      ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (Nat.cast_nonneg Q)).trans_lt hm.1)⟩
  have hfr : ⌊r/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨by unfold r; positivity, (div_lt_one h0).mpr hm.1⟩
  rw [ht, indicator_of_mem hm]
  change (v + w + u) t = (⌊a/t⌋:ℂ)
  rw [he, Pi.add_apply, hf, Pi.add_apply]
  unfold v w u
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ha, hl, hr]
  simp only [smul_eq_mul, generatorFunction, realGenerator_eq_floor_difference, hfl, hfr]
  unfold a l r
  push_cast
  ring


private theorem column_pair {Q j i : ℕ} (hj : j ∈ Finset.Ico 2 (Q - 1)) (hji : j ≤ i) :
    ⟪clip Q (liftColumn Q j), cell Q i⟫_ℂ =
      ⟪if i = j then cell Q i else 0, cell Q i⟫_ℂ := by
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  have hp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_ae Q i, liftColumn_ae Q j, Lp.coeFn_zero ℂ 2 intervalMeasure,
    ae_restrict_mem (μ := volume) (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc),
    Measure.ae_ne intervalMeasure (2 / (Q:ℝ)),
    Measure.ae_ne intervalMeasure (((j:ℝ) + 1) / Q)] with t hc hu hz ht ht₂ hne
  by_cases hi : i = ⌊t * Q⌋₊
  · have hlo : (i:ℝ) ≤ t * Q := by rw [hi]; exact Nat.floor_le (mul_nonneg ht.1.le hp.le)
    have hhi : t * Q < (i:ℝ) + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
    have hm : t ∈ Ioc (2 / (Q:ℝ)) 1 := by
      refine ⟨lt_of_le_of_ne ((div_le_iff₀ hp).mpr (le_trans ?_ hlo)) (Ne.symm ht₂), ht.2⟩
      exact_mod_cast (hj₁.trans hji)
    rw [hu hm]
    by_cases hij : i = j
    · subst j
      have h₁ : 1 < ((i:ℝ) + 1) / Q / t :=
        (one_lt_div ht.1).mpr ((lt_div_iff₀ hp).mpr hhi)
      have h₂ : ((i:ℝ) + 1) / Q / t < 2 := by
        rw [div_lt_iff₀ ht.1, div_lt_iff₀ hp]
        have hj' : (2:ℝ) ≤ i := by exact_mod_cast hj₁
        nlinarith
      have hf : ⌊((i:ℝ) + 1) / Q / t⌋ = 1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> linarith
      rw [hf, if_pos rfl, hc, if_pos hi, Int.cast_one]
    · have hlt : ((j:ℝ) + 1) / Q < t :=
        lt_of_le_of_ne ((div_le_iff₀ hp).mpr
          (le_trans (by exact_mod_cast (show j + 1 ≤ i by omega)) hlo)) (Ne.symm hne)
      have hf : ⌊((j:ℝ) + 1) / Q / t⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by positivity) ht.1.le, (div_lt_one ht.1).mpr hlt⟩
      rw [hf, if_neg hij, Int.cast_zero, hz, Pi.zero_apply]
  · rw [hc, if_neg hi, inner_zero_right, inner_zero_right]

/-- A cell vector orthogonal to all admissible clipped columns is zero.
Test at its first nonzero cell. -/
theorem cell_orthogonal_zero {Q : ℕ} {x : Hilbert} (hx : x ∈ cells Q)
    (ho : x ∈ (headSpace Q)ᗮ) : x = 0 := by
  classical
  let s := Finset.Ico 2 (Q - 1)
  let e : ↥s → Hilbert := fun i => cell Q i
  have he : cells Q = Submodule.span ℂ (Set.range e) := by
    unfold cells
    congr 1
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
  rw [he] at hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  by_contra hn
  let support := Finset.univ.filter (fun i => c i • e i ≠ 0)
  have hsup : support.Nonempty := by
    by_contra h
    apply hn
    rw [← hc]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hi'
    exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hi'⟩⟩
  let j := support.min' hsup
  have hj : c j • e j ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsup)).2
  have hxj : clip Q (liftColumn Q j) ∈ headSpace Q :=
    Submodule.le_topologicalClosure _ ⟨_, liftColumn_mem j.property, rfl⟩
  have hpair := ((headSpace Q).mem_orthogonal x).mp ho _ hxj
  rw [← hc, inner_sum, Finset.sum_eq_single j] at hpair
  · change ⟪clip Q (liftColumn Q j), c j • cell Q j⟫_ℂ = 0 at hpair
    rw [inner_smul_right, column_pair j.property le_rfl, if_pos rfl] at hpair
    rcases mul_eq_zero.mp hpair with h | h
    · exact hj (by rw [h, zero_smul])
    · exact hj (by change c j • cell Q j = 0; rw [inner_self_eq_zero.mp h, smul_zero])
  · intro i hi hij
    by_cases h : c i • e i = 0
    · rw [h, inner_zero_right]
    have hle : j ≤ i := Finset.min'_le support i (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hne : (i:ℕ) ≠ (j:ℕ) := fun hij' => hij (Subtype.ext hij')
    change ⟪clip Q (liftColumn Q j), c i • cell Q i⟫_ℂ = 0
    rw [inner_smul_right, column_pair j.property (show (j:ℕ) ≤ i from hle), if_neg hne,
      inner_zero_left, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim


/-- Compression to the true cell space is invertible at each rank. -/
theorem bijective_compression (Q : ℕ) :
    Function.Bijective (compression (cells Q) (headSpace Q)) := by
  suffices hi : Function.Injective (compression (cells Q) (headSpace Q)) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have hzero : (headSpace Q).starProjection (v : Hilbert) = 0 := by
    have hh : ⟪(headSpace Q).starProjection (v : Hilbert), (v : Hilbert)⟫_ℂ = 0 := by
      rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := cells Q) v]
      change ⟪compression (cells Q) (headSpace Q) v, v⟫_ℂ = _
      rw [hv, inner_zero_left]
    have he := (headSpace Q).re_inner_starProjection_eq_normSq (v : Hilbert)
    rw [hh, map_zero] at he
    have hs : ‖(headSpace Q).starProjection (v : Hilbert)‖ ^ 2 = 0 := he.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  apply Subtype.ext
  apply cell_orthogonal_zero v.property
  simpa only [hzero, sub_zero] using
    (Submodule.sub_starProjection_mem_orthogonal (K := headSpace Q) (v : Hilbert))

def cellEquiv (Q : ℕ) : cells Q ≃ₗ[ℂ] cells Q :=
  LinearEquiv.ofBijective (compression (cells Q) (headSpace Q)) (bijective_compression Q)

/-- Minimum-norm lift with the specified cell averages. -/
def synthesize (Q : ℕ) (y : cells Q) : Hilbert :=
  (headSpace Q).starProjection ((cellEquiv Q).symm y : Hilbert)

theorem mean_synthesize (Q : ℕ) (y : cells Q) :
    (cells Q).orthogonalProjectionOnto (synthesize Q y) = y :=
  (cellEquiv Q).apply_symm_apply y

def fluctuation (Q : ℕ) (y : cells Q) : Hilbert := synthesize Q y - (y : Hilbert)

/-- Intrinsic Gram operator. Its quadratic form is identified below. -/
def gram (Q : ℕ) : cells Q →ₗ[ℂ] cells Q :=
  (cellEquiv Q).symm.toLinearMap - LinearMap.id

theorem fluctuation_gram (Q : ℕ) (y z : cells Q) :
    ⟪fluctuation Q y, fluctuation Q z⟫_ℂ = ⟪gram Q y,z⟫_ℂ := by
  have hr (w u : cells Q) : ⟪synthesize Q w,(u : Hilbert)⟫_ℂ = ⟪w,u⟫_ℂ := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := cells Q) u,
      mean_synthesize]
  have hl (w u : cells Q) : ⟪(w : Hilbert),synthesize Q u⟫_ℂ = ⟪w,u⟫_ℂ := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := cells Q) w,
      mean_synthesize]
  have hh : ⟪synthesize Q y,synthesize Q z⟫_ℂ = ⟪(cellEquiv Q).symm y,z⟫_ℂ := by
    rw [← hl]
    unfold synthesize
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((headSpace Q).starProjection_apply_mem _)]
  unfold fluctuation
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hh, hr, hl]
  change _ - (⟪y,z⟫_ℂ - ⟪y,z⟫_ℂ) = ⟪(cellEquiv Q).symm y - y,z⟫_ℂ
  rw [inner_sub_left, sub_self, sub_zero]

/-- The true constant input has a one on every retained cell. -/
theorem cell_constant (Q : ℕ) :
    (cells Q).starProjection unitVector = ∑ j ∈ Finset.Ico 2 (Q - 1), cell Q j := by
  let s := Finset.Ico 2 (Q - 1)
  let y := ∑ j ∈ s, cell Q j
  refine (cells Q).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact Submodule.sum_mem _ (fun j hj => Submodule.subset_span ⟨j,hj,rfl⟩)
  · intro w hw
    change ⟪unitVector - y, w⟫_ℂ = 0
    refine Submodule.span_induction (p := fun w _ => ⟪unitVector - y, w⟫_ℂ = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩
      rw [L2.inner_def, ← integral_zero ℝ ℂ (μ := intervalMeasure)]
      apply integral_congr_ae
      filter_upwards [cell_ae Q i, Lp.coeFn_sub unitVector y, unitVector_ae,
        Lp.coeFn_finsetSum s (cell Q), ae_all_iff.mpr (cell_ae Q)] with t ht hs hu hy hc
      by_cases h : i = ⌊t * Q⌋₊
      · rw [hs, Pi.sub_apply, hu]
        unfold y
        rw [hy, Finset.sum_apply]
        have hm : ⌊t * Q⌋₊ ∈ s := h ▸ (show i ∈ s from hi)
        simp [hc, hm]
      · rw [ht, if_neg h, inner_zero_right]
    · exact inner_zero_right _
    · intro x z _ _ hx hz
      rw [inner_add_right, hx, hz, add_zero]
    · intro a x _ hx
      rw [inner_smul_right, hx, mul_zero]

theorem cell_sq {Q i : ℕ} (hi : i ∈ Finset.Ico 2 (Q - 1)) :
    ‖cell Q i‖ ^ 2 = 1 / (Q:ℝ) := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  have hp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let a := (i:ℝ) / Q
  let b := ((i:ℝ)+1) / Q
  have ha : 0 < a := div_pos (by exact_mod_cast (show 0 < i by omega)) hp
  have hb : b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (show i+1 ≤ Q by omega))
  have hs : Ioc a b ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc ha.le hb
  have he : ‖cell Q i‖^2 = ∫ _ in Ioc a b, (1:ℝ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← Measure.restrict_restrict_of_subset hs,
      ← integral_indicator (μ := intervalMeasure) (f := fun _ => (1:ℝ)) measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [cell_ae Q i, Measure.ae_ne intervalMeasure a,
      Measure.ae_ne intervalMeasure b] with t hc hta htb
    have ht : i = ⌊t * Q⌋₊ ↔ t ∈ Ioc a b := by
      constructor
      · intro h
        have h₀ : 0 ≤ t * Q := le_of_not_gt (fun hneg => by
          rw [Nat.floor_of_nonpos hneg.le] at h
          omega)
        exact ⟨lt_of_le_of_ne ((div_le_iff₀ hp).mpr (by rw [h]; exact Nat.floor_le h₀))
          (Ne.symm hta), ((lt_div_iff₀ hp).mpr (by rw [h]; exact Nat.lt_floor_add_one _)).le⟩
      · intro h
        exact (Nat.floor_eq_iff (mul_nonneg (ha.trans h.1).le hp.le) |>.mpr
          ⟨((div_lt_iff₀ hp).mp h.1).le, (lt_div_iff₀ hp).mp (lt_of_le_of_ne h.2 htb)⟩).symm
    rw [hc]
    by_cases h : t ∈ Ioc a b
    · rw [if_pos (ht.mpr h), indicator_of_mem h, real_inner_self_eq_norm_sq, norm_one, one_pow]
    · rw [if_neg (mt ht.mp h), indicator_of_notMem h, inner_zero_left]
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hp.le
  rw [he, setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]
  unfold a b
  ring
private def columns (Q : ℕ) : Submodule ℂ Hilbert :=
  Submodule.span ℂ ((fun j => clip Q (liftColumn Q j)) ''
    (↑(Finset.Ico 2 (Q - 1)) : Set ℕ))

private instance (Q : ℕ) : FiniteDimensional ℂ (columns Q) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

private def balanced (Q : ℕ) (a : ℝ) : Hilbert :=
  (-1:ℂ) • generator a + (2 - (a:ℂ)*Q) • generator (1 / Q) +
    ((a:ℂ)*Q - 1) • generator (2 / Q)

private theorem balanced_mem {Q : ℕ} (hQ : 3 ≤ Q) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hp : ∃ z : ℤ, a * Q = z) : clip Q (balanced Q a) ∈ columns Q := by
  obtain ⟨z,hz⟩ := hp
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hz₀ : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by rw [← hz]; exact mul_pos ha.1 hq)
  have hz₁ : z < (Q:ℤ) := by
    exact_mod_cast (show (z:ℝ) < Q by rw [← hz]; exact mul_lt_of_lt_one_left hq ha.2)
  have he : (a:ℂ) * Q = (z:ℂ) := by exact_mod_cast congrArg Complex.ofReal hz
  have ha' : a = (z:ℝ) / Q := (eq_div_iff hq.ne').mpr hz
  unfold balanced
  rw [he, ha']
  by_cases h : z = 1
  · subst z
    norm_num
  by_cases h' : z = 2
  · subst z
    norm_num
  let j := z.toNat - 1
  have hj : j ∈ Finset.Ico 2 (Q - 1) := Finset.mem_Ico.mpr (by unfold j; omega)
  have heq : z = (j:ℤ)+1 := by unfold j; omega
  apply Submodule.subset_span
  refine ⟨j, hj, ?_⟩
  rw [heq]
  unfold liftColumn
  push_cast
  rw [show 2 - ((j:ℂ)+1) = 1 - j by ring, add_sub_cancel_right]
private theorem head_le_columns {Q : ℕ} (hQ : 3 ≤ Q) : headSpace Q ≤ columns Q := by
  unfold headSpace
  refine Submodule.topologicalClosure_minimal _ ?_ (columns Q).closed_of_finiteDimensional
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ι,S,a,c,ha,hp,hs,ht,rfl⟩ := hx
  have he : ∑ i ∈ S, (-c i) • balanced Q (a i) = ∑ i ∈ S, c i • generator (a i) := by
    have h₁ : (∑ i ∈ S, -c i * (2 - (a i:ℂ)*Q)) = 0 := by
      simp only [neg_mul, mul_sub, ← mul_assoc, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hs, ht, zero_mul, sub_zero, neg_zero]
    have h₂ : (∑ i ∈ S, -c i * ((a i:ℂ)*Q - 1)) = 0 := by
      simp only [neg_mul, mul_sub, ← mul_assoc, mul_one, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hs, ht, zero_mul, sub_zero, neg_zero]
    simp only [balanced, smul_add, smul_smul, neg_mul_neg, mul_one, Finset.sum_add_distrib,
      ← Finset.sum_smul, h₁, h₂, zero_smul, add_zero]
  rw [← he, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (balanced_mem hQ (ha i hi) (hp i hi))
/-- Every clipped head vanishes on the two initial cells and the last cell.
Only the strict upper bound on each numerator is needed at the right edge. -/
theorem head_supported {Q : ℕ} (hQ : 3 ≤ Q) {u : Hilbert} (hu : u ∈ headSpace Q) :
    ∀ᵐ t ∂intervalMeasure, ⌊t * (Q : ℝ)⌋₊ ∉ Finset.Ico 2 (Q - 1) → u t = 0 := by
  have hp : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  refine Submodule.span_induction
    (p := fun (v : Hilbert) _ => ∀ᵐ t ∂intervalMeasure, ⌊t * (Q : ℝ)⌋₊ ∉ Finset.Ico 2 (Q - 1) → v t = 0)
    ?_ ?_ ?_ ?_ (head_le_columns hQ hu)
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨_, hj'⟩ := Finset.mem_Ico.mp hj
    filter_upwards [clip_ae Q (liftColumn Q j), liftColumn_ae Q j,
      Measure.ae_ne intervalMeasure (((j:ℝ) + 1) / Q)] with t hc hf hn
    intro hout
    by_cases hm : t ∈ Ioc (2 / (Q:ℝ)) 1
    · have ht : 0 < t := lt_of_le_of_lt (by positivity) hm.1
      have hlo : 2 ≤ ⌊t * (Q : ℝ)⌋₊ :=
        Nat.le_floor (by push_cast; exact ((div_lt_iff₀ hp).mp hm.1).le)
      have hhi : j + 1 ≤ ⌊t * (Q : ℝ)⌋₊ := by
        rw [Finset.mem_Ico] at hout
        omega
      have hlt : ((j:ℝ) + 1) / Q < t :=
        lt_of_le_of_ne ((div_le_iff₀ hp).mpr
          (le_trans (by exact_mod_cast hhi) (Nat.floor_le (mul_nonneg ht.le hp.le)))) (Ne.symm hn)
      rw [hf hm, Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one ht).mpr hlt⟩,
        Int.cast_zero]
    · rw [hc, indicator_of_notMem hm]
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

/-- A clipped grid vector is determined by its cell means. Test its last
active column against the cell with the same index. -/
theorem head_orthogonal_zero {Q : ℕ} (hQ : 3 ≤ Q) {x : Hilbert} (hx : x ∈ headSpace Q)
    (ho : x ∈ (cells Q)ᗮ) : x = 0 := by
  classical
  let s := Finset.Ico 2 (Q - 1)
  let e : ↥s → Hilbert := fun i => clip Q (liftColumn Q i)
  have he : columns Q = Submodule.span ℂ (Set.range e) := by
    unfold columns
    congr 1
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
  have hmem := head_le_columns hQ hx
  rw [he] at hmem
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  by_contra hn
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  have hsup : support.Nonempty := by
    by_contra h
    apply hn
    rw [← hc]
    exact Finset.sum_eq_zero fun i hi => by
      have hz : c i = 0 := by
        by_contra hh
        exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hh⟩⟩
      rw [hz, zero_smul]
  let j := support.max' hsup
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (support.max'_mem hsup)).2
  have hxj : cell Q j ∈ cells Q := Submodule.subset_span ⟨j,j.property,rfl⟩
  have hpair := ((cells Q).mem_orthogonal' x).mp ho _ hxj
  rw [← hc, sum_inner, Finset.sum_eq_single j] at hpair
  · change ⟪c j • clip Q (liftColumn Q j), cell Q j⟫_ℂ = 0 at hpair
    rw [inner_smul_left, column_pair j.property le_rfl, if_pos rfl] at hpair
    rcases mul_eq_zero.mp hpair with h | h
    · exact hj (by simpa using h)
    · have hp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      have ht := cell_sq j.property
      rw [inner_self_eq_zero.mp h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
      exact (one_div_pos.mpr hp).ne ht
  · intro i hi hij
    by_cases h : c i = 0
    · rw [h, zero_smul, inner_zero_left]
    have hle : i ≤ j := Finset.le_max' support i (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hne : (j:ℕ) ≠ (i:ℕ) := fun hij' => hij (Subtype.ext hij'.symm)
    change ⟪c i • clip Q (liftColumn Q i), cell Q j⟫_ℂ = 0
    rw [inner_smul_left, column_pair i.property (show (i:ℕ) ≤ j from hle), if_neg hne,
      inner_zero_left, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem synthesize_unique {Q : ℕ} (hQ : 3 ≤ Q) (y : cells Q) {v : Hilbert}
    (hv : v ∈ headSpace Q) (hmean : (cells Q).orthogonalProjectionOnto v = y) :
    v = synthesize Q y := by
  apply sub_eq_zero.mp
  apply head_orthogonal_zero hQ (Submodule.sub_mem _ hv ((headSpace Q).starProjection_apply_mem _))
  have hzero : (cells Q).orthogonalProjectionOnto (v - synthesize Q y) = 0 := by
    rw [map_sub, mean_synthesize, hmean, sub_self]
  have h := (cells Q).sub_starProjection_mem_orthogonal (v - synthesize Q y)
  rw [Submodule.starProjection_apply, hzero, Submodule.coe_zero, sub_zero] at h
  exact h

open scoped Topology
open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- Spectral correspondence for the actual fluctuation Gram operator. -/
theorem gram_eigen {Q : ℕ} (i : Fin (Module.finrank ℂ (cells Q))) :
    let h := compression_symm (cells Q) (headSpace Q)
    let b := h.eigenvectorBasis rfl i
    let r := h.eigenvalues rfl i
    0 < r ∧ gram Q b = ((r⁻¹ - 1 : ℝ) : ℂ) • b := by
  let h := compression_symm (cells Q) (headSpace Q)
  let b := h.eigenvectorBasis rfl i
  let r := h.eigenvalues rfl i
  have he : cellEquiv Q b = (r:ℂ) • b := h.apply_eigenvectorBasis rfl i
  have hn : r ≠ 0 := by
    intro hr
    apply (h.eigenvectorBasis rfl).orthonormal.ne_zero i
    apply (cellEquiv Q).injective
    change cellEquiv Q b = _
    simp [he, hr]
  have hnonneg : 0 ≤ r := by
    have hs := (headSpace Q).re_inner_starProjection_eq_normSq (b : Hilbert)
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := cells Q) b] at hs
    change Complex.re ⟪cellEquiv Q b, b⟫_ℂ = _ at hs
    have hb : ⟪b,b⟫_ℂ = 1 := by
      have hn' : ‖b‖ = 1 := (h.eigenvectorBasis rfl).orthonormal.1 i
      simp [inner_self_eq_norm_sq_to_K, hn']
    rw [he, inner_smul_left, hb, mul_one] at hs
    have ht : 0 ≤ Complex.re (starRingEnd ℂ (r:ℂ)) := hs.symm ▸ sq_nonneg _
    simpa using ht
  refine ⟨lt_of_le_of_ne hnonneg (Ne.symm hn), ?_⟩
  change (cellEquiv Q).symm b - b = ((r⁻¹ - 1 : ℝ) : ℂ) • b
  apply (cellEquiv Q).injective
  rw [map_sub, LinearEquiv.apply_symm_apply, map_smul, he, smul_smul]
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  rw [sub_mul, inv_mul_cancel₀ hr, one_mul, sub_smul, one_smul]

/-- Closed high spectral projection for K* K, in physical cell coordinates. -/
def gramHigh (Q : ℕ) (a : ℝ) (x : Hilbert) : Hilbert :=
  let h := compression_symm (cells Q) (headSpace Q)
  let b := h.eigenvectorBasis rfl
  (cells Q).subtype (∑ i, (if a ≤ (h.eigenvalues rfl i)⁻¹ - 1 then
    b.repr ((cells Q).orthogonalProjectionOnto x) i else 0) • b i)

theorem gramHigh_eq (Q : ℕ) {a : ℝ} (ha : 0 < a) (x : Hilbert) :
    gramHigh Q a x = high Q (1 / (1 + a)) x := by
  unfold gramHigh high embedded lower
  dsimp only
  apply congrArg (cells Q).subtype
  apply Finset.sum_congr rfl
  intro i _
  have hr := (gram_eigen (Q := Q) i).1
  have he : a ≤ ((compression_symm (cells Q) (headSpace Q)).eigenvalues rfl i)⁻¹ - 1 ↔
      (compression_symm (cells Q) (headSpace Q)).eigenvalues rfl i ≤ 1 / (1 + a) := by
    rw [le_sub_iff_add_le, add_comm a, le_inv_comm₀ (show 0 < 1 + a by positivity) hr, one_div]
  simp only [he]

/-- A true strong limit at every fixed positive Gram cutoff. -/
theorem gramHigh_tendsto {a : ℝ} (ha : 0 < a) (x : Hilbert) :
    Tendsto (fun Q => gramHigh Q a x) atTop (𝓝 (x - closedSpace.starProjection x)) := by
  simp_rw [gramHigh_eq _ ha]
  exact high_tendsto (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)) x

theorem gramHigh_constant_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Q => ‖gramHigh Q a unitVector‖ ^ 2) atTop
      (𝓝 (1 - ⨆ K, normalizedLegalTailMeanCapacity K)) := by
  simp_rw [gramHigh_eq _ ha]
  exact high_constant_tendsto (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

/-- The full high projection estimate is precisely RH. -/
theorem gramHigh_constant_zero_iff_rh :
    Tendsto (fun Q => ‖gramHigh Q 1 unitVector‖ ^ 2) atTop (𝓝 0) ↔ RiemannHypothesis := by
  simp_rw [gramHigh_eq _ zero_lt_one, one_add_one_eq_two]
  exact high_constant_zero_iff_rh
end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
