import RiemannResearch.RH.SparseParetoArithmeticCore

/-! # Exact loss of a labeled residue coordinate under sparse projection

The full conductor prefix has an invertible real change of basis. Comparing
the full and selected orthonormal families gives a finite sum for the
infinite sparse-projection defect. This proves the coordinate criterion of
the sparse arithmetic-core paper, Section 6.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
open MellinFrequency CoefficientStabilization IntegerDPP

private def fullVector (j : ℕ) : Space := (modeFeature_memLp j).toLp (modeFeature j)

private theorem fullVector_ae (j : ℕ) :
    ⇑(fullVector j) =ᵐ[frequencyMeasure] modeFeature j := (modeFeature_memLp j).coeFn_toLp

private theorem fullVector_orthonormal : Orthonormal ℂ fullVector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def, ← frequencyMeasure_gram]
  apply integral_congr_ae
  filter_upwards [fullVector_ae i, fullVector_ae j] with t hi hj
  rw [hi, hj]
  exact mul_comm _ _

private def fullCoreVector (j : ℕ) : CoreSpace := globalUnitary.symm (fullVector j)

private theorem fullCore_orthonormal : Orthonormal ℂ fullCoreVector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← globalUnitary.inner_map_map (fullCoreVector i) (fullCoreVector j)]
  simpa only [fullCoreVector, LinearIsometryEquiv.apply_symm_apply] using
    (orthonormal_iff_ite.mp fullVector_orthonormal) i j

private theorem full_factor (n : ℕ) (j : Fin n) (t : ℝ) :
    modeFeature j.val t = zetaEnvelope t * modeSymbol n j t := by
  rw [modeFeature_expansion n j t]
  simp only [residueAtom_transform, modeSymbol, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem fullCore_ae (n : ℕ) (j : Fin n) :
    ⇑(fullCoreVector j.val) =ᵐ[coreMeasure] modeSymbol n j := by
  have hU := envelopeUnitary_ae frequencyMeasure envelope_ne_zero_ae (fullCoreVector j.val)
  change ⇑(globalUnitary (globalUnitary.symm (fullVector j.val))) =ᵐ[frequencyMeasure] _ at hU
  rw [globalUnitary.apply_symm_apply] at hU
  apply (ae_withDensity_iff measurable_weight).2
  filter_upwards [hU, fullVector_ae j.val, envelope_ne_zero_ae] with t ht hv hn
  intro _
  exact mul_left_cancel₀ hn (ht.symm.trans (hv.trans (full_factor n j t)))

open Classical in
private theorem projection_on_full (j : ℕ) :
    projection (fullVector j) = if j ∈ Set.range index then fullVector j else 0 := by
  classical
  split_ifs with hj
  · obtain ⟨k, rfl⟩ := hj
    have he : synthesis.adjoint.comp synthesis = 1 :=
      synthesis.norm_map_iff_adjoint_comp_self.1 synthesisIsometry.norm_map
    change projection (vector k) = vector k
    rw [← synthesis_unit k]
    change synthesis ((synthesis.adjoint.comp synthesis) (lp.single 2 k 1)) = _
    rw [he]
    rfl
  · have ha : synthesis.adjoint (fullVector j) = 0 := by
      apply lp.ext
      funext k
      rw [adjoint_coordinate]
      change inner ℂ (fullVector (index k)) (fullVector j) = 0
      rw [(orthonormal_iff_ite.mp fullVector_orthonormal) (index k) j]
      exact if_neg (fun he => hj ⟨k, he⟩)
    change synthesis (synthesis.adjoint (fullVector j)) = 0
    rw [ha, map_zero]

open Classical in
private theorem coreProjection_on_full (j : ℕ) :
    coreProjection (fullCoreVector j) =
      if j ∈ Set.range index then fullCoreVector j else 0 := by
  change globalUnitary.symm (projection (globalUnitary (globalUnitary.symm (fullVector j)))) = _
  rw [globalUnitary.apply_symm_apply, projection_on_full]
  by_cases hj : j ∈ Set.range index <;> simp [hj, fullCoreVector]

/-- Inverting the full real coefficient matrix recovers a labeled symbol
pointwise at every physical height. -/
theorem rawSymbol_expansion (i : ℕ) (t : ℝ) :
    (∑ j : Fin (i + 1), (rawCoefficient i j : ℂ) * modeSymbol (i + 1) j t) =
      residueSymbol i t := by
  classical
  let n := i + 1
  let p : Fin n := ⟨i, Nat.lt_succ_self _⟩
  let C := modeMatrix n
  let D := fullGram n * C.transpose
  have hCD : C * D = 1 := by simpa only [D, C, ← Matrix.mul_assoc] using modeMatrix_gram n
  have hDC : D * C = 1 := mul_eq_one_comm.mp hCD
  have hentry (l : Fin n) : (∑ j : Fin n, D p j * C j l) = if p = l then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M => M p l) hDC
  change (∑ j : Fin n, (D p j : ℂ) * modeSymbol n j t) = residueSymbol p.val t
  calc
    _ = ∑ l : Fin n, ((∑ j : Fin n, D p j * C j l : ℝ) : ℂ) * residueSymbol l.val t := by
      simp only [C, modeSymbol, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_eq_single p]
      · simp [hentry]
      · intro l _ hl
        simp only [hentry, if_neg (Ne.symm hl), Complex.ofReal_zero, zero_mul]
      · simp

def rawCoreVector (i : ℕ) : CoreSpace :=
  ∑ j : Fin (i + 1), (rawCoefficient i j : ℂ) • fullCoreVector j.val

theorem rawCoreVector_ae (i : ℕ) : ⇑(rawCoreVector i) =ᵐ[coreMeasure] residueSymbol i := by
  let v := fun j : Fin (i + 1) => (rawCoefficient i j : ℂ) • fullCoreVector j.val
  have hv (j : Fin (i + 1)) : ⇑(v j) =ᵐ[coreMeasure] fun t =>
      (rawCoefficient i j : ℂ) * modeSymbol (i + 1) j t := by
    filter_upwards [Lp.coeFn_smul (rawCoefficient i j : ℂ) (fullCoreVector j.val),
      fullCore_ae (i + 1) j] with t hs ht
    exact hs.trans (congrArg ((rawCoefficient i j : ℂ) * ·) ht)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.2 hv] with t hs ht
  exact hs.trans ((Finset.sum_congr rfl (fun j _ => ht j)).trans (rawSymbol_expansion i t))

open Classical in
theorem rawCoreVector_defect (i : ℕ) : ‖rawCoreVector i - coreProjection (rawCoreVector i)‖ ^ 2 =
    ∑ j : Fin (i + 1), if j.val ∈ Set.range index then 0 else (rawCoefficient i j) ^ 2 := by
  let c : Fin (i + 1) → ℝ := fun j => if j.val ∈ Set.range index then 0 else rawCoefficient i j
  have he : rawCoreVector i - coreProjection (rawCoreVector i) =
      ∑ j : Fin (i + 1), (c j : ℂ) • fullCoreVector j.val := by
    unfold rawCoreVector
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, coreProjection_on_full]
    by_cases hj : j.val ∈ Set.range index
    · simp only [c, if_pos hj, Complex.ofReal_zero, zero_smul, sub_self]
    · simp only [c, if_neg hj, smul_zero, sub_zero]
  have ho : Orthonormal ℂ (fun j : Fin (i + 1) => fullCoreVector j.val) :=
    fullCore_orthonormal.comp _ Fin.val_injective
  rw [he, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [ho.inner_sum (fun j => (c j : ℂ)) (fun j => (c j : ℂ)) Finset.univ]
  change (∑ j : Fin (i + 1), (starRingEnd ℂ) (c j : ℂ) * (c j : ℂ)).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hj : j.val ∈ Set.range index
  · simp only [c, if_pos hj, zero_mul]
  · simp only [c, if_neg hj, pow_two]

theorem rawDefect : RawDefectTarget :=
  fun i => ⟨rawCoreVector i, rawCoreVector_ae i, rawCoreVector_defect i⟩

theorem rawCoefficient_last (i : ℕ) :
    rawCoefficient i (Fin.last i) = residueModeScale i := by
  have h := residueAtom_inner_mode i i le_rfl
  rw [if_pos rfl] at h
  rw [← h]
  change rawCoefficient i (Fin.last i) = inner ℝ (residueAtom i) (residueMode (Fin.last i).val)
  rw [residueMode_expansion_finite (i + 1) (Fin.last i)]
  simp only [rawCoefficient, Matrix.mul_apply, Matrix.transpose_apply, inner_sum, inner_smul_right,
    fullGram, RiemannResearch.Analysis.FiniteHilbertGram.gramMatrix]
  exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])

theorem defect_pos_of_last_omitted (i : ℕ) (hi : i ∉ Set.range index) :
    0 < ‖rawCoreVector i - coreProjection (rawCoreVector i)‖ ^ 2 := by
  classical
  rw [rawCoreVector_defect]
  have hlast : (Fin.last i).val ∉ Set.range index := hi
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun j : Fin (i + 1) => if j.val ∈ Set.range index then 0 else (rawCoefficient i j) ^ 2)
    (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ (Fin.last i)))
  rw [if_neg hlast, rawCoefficient_last]
  exact sq_pos_of_pos (residueModeScale_pos i)

theorem conductorThreeDefect : ConductorThreeDefectTarget := by
  have h : 1 ∉ Set.range index := fun ⟨k, hk⟩ => second_full_mode_omitted k hk
  exact ⟨rawCoreVector 1, rawCoreVector_ae 1, defect_pos_of_last_omitted 1 h⟩

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
