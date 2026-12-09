import RiemannResearch.RH.SparseParetoArithmeticCore
import RiemannResearch.RH.ParetoHaarComparison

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

/-- Input equality in the sparse projection is equivalent to vanishing of
every omitted full-prefix coordinate of the labeled symbol. -/
theorem projection_fixes_raw_iff (i : ℕ) : coreProjection (rawCoreVector i) = rawCoreVector i ↔
    ∀ j : Fin (i + 1), j.val ∉ Set.range index → rawCoefficient i j = 0 := by
  classical
  constructor
  · intro he j hj
    have hz := rawCoreVector_defect i
    rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
    have hjle := Finset.single_le_sum
      (f := fun l : Fin (i + 1) => if l.val ∈ Set.range index then 0 else (rawCoefficient i l) ^ 2)
      (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ j)
    rw [if_neg hj, ← hz] at hjle
    nlinarith [sq_nonneg (rawCoefficient i j)]
  · intro ha
    have hz := rawCoreVector_defect i
    have hsum : (∑ j : Fin (i + 1),
        if j.val ∈ Set.range index then 0 else (rawCoefficient i j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        split_ifs with hj
        · rfl
        · rw [ha j hj, zero_pow (by decide : 2 ≠ 0)]
    rw [hsum] at hz
    have hn : ‖rawCoreVector i - coreProjection (rawCoreVector i)‖ = 0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

theorem conductorThree_defect_sq :
    ‖rawCoreVector 1 - coreProjection (rawCoreVector 1)‖ ^ 2 = residueModeScale 1 ^ 2 := by
  classical
  have h0 : 0 ∈ Set.range index := ⟨0, index_zero⟩
  have h1 : 1 ∉ Set.range index := fun ⟨k, hk⟩ => second_full_mode_omitted k hk
  rw [rawCoreVector_defect, Fin.sum_univ_two]
  change (if 0 ∈ Set.range index then 0 else _) +
    (if 1 ∈ Set.range index then 0 else (rawCoefficient 1 (Fin.last 1)) ^ 2) = _
  rw [if_pos h0, if_neg h1, zero_add, rawCoefficient_last]

open RiemannResearch.Analysis in
theorem prime_two_from_selected (t : ℝ) :
    PrimeOrdinatePhaseGram.column 2 t = (Real.sqrt 2 : ℂ) *
      star (1 / 2 - ((Real.sqrt (Real.log 2) / 2 : ℝ) : ℂ) * arithmeticCore 0 t) := by
  rw [recover_prime_column Nat.prime_two t, first_core]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  have hl : Real.sqrt (Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hfac : ((Real.sqrt (Real.log 2) / 2 : ℝ) : ℂ) *
      ((2 / Real.sqrt (Real.log 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hreal : Real.sqrt (Real.log 2) / 2 * (2 / Real.sqrt (Real.log 2)) = 1 := by
      field_simp
    rw [hreal, Complex.ofReal_one]
  rw [← mul_assoc, hfac, one_mul]

open RiemannResearch.Analysis in
theorem primeGram_from_raw (T a b : ℝ) :
    PrimeOrdinatePhaseGram.gram T a b =
      ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
        ((Real.log p / Real.log T : ℝ) : ℂ) *
          ((1 / (p : ℂ) - residueSymbol (p - 2) a) *
            star (1 / (p : ℂ) - residueSymbol (p - 2) b)) := by
  unfold PrimeOrdinatePhaseGram.gram
  apply Finset.sum_congr rfl
  intro p hp
  have hprim := (Finset.mem_filter.mp hp).2
  rw [recover_prime_column hprim a, recover_prime_column hprim b]
  have hroot : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hreal : star ((Real.sqrt (p : ℝ) : ℝ) : ℂ) = (Real.sqrt (p : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [star_mul, star_star, hreal]
  have hw : ((Real.log p / (p : ℝ) / Real.log T : ℝ) : ℂ) * (p : ℂ) =
      ((Real.log p / Real.log T : ℝ) : ℂ) := by
    have hpn : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprim.ne_zero
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    rw [div_right_comm, div_mul_cancel₀ _ hpn]
  calc
    _ = (((Real.log p / (p : ℝ) / Real.log T : ℝ) : ℂ) *
        ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ))) *
          ((1 / (p : ℂ) - residueSymbol (p - 2) a) *
            star (1 / (p : ℂ) - residueSymbol (p - 2) b)) := by ring
    _ = _ := by rw [hroot, hw]

/-- Schur complement of the first physical Gram entry. -/
theorem conductorThree_schur : ‖rawCoreVector 1 - coreProjection (rawCoreVector 1)‖^2 =
    (fullGram 2).det / (fullGram 1).det := by
  rw [conductorThree_defect_sq]
  exact (eq_div_iff (fullGram_det_pos 1).ne').2 (residueModeScale_sq_mul_det 1)

def threeSlope : ℝ := inner ℝ (residueAtom 0) (residueAtom 1) / ‖residueAtom 0‖^2

/-- The odd classes 3 and 5 mod 6 occur with decreasing Pareto mass. -/
theorem threeSlope_bounds : 0 ≤ threeSlope ∧ threeSlope ≤ 2/3 := by
  have h23 : inner ℝ (residueAtom 0) (residueAtom 1) =
      (progressionWeight 6 1 + 2 * progressionWeight 6 5) / 6 := by
    change inner ℝ (normalizedResidueHilbert 2 _) (normalizedResidueHilbert 3 _) = _
    rw [normalizedResidueHilbert_inner, periodic_paretoInner_mixed 6 (by norm_num)
      (residue 2) (residue 3) (fun k => residue_abs_le 2 k (by norm_num))
      (fun k => residue_abs_le 3 k (by norm_num)) (residue_period_of_dvd (show 2 ∣ 6 by norm_num))
      (residue_period_of_dvd (show 3 ∣ 6 by norm_num))]
    norm_num [Fin.sum_univ_succ, residue] <;> ring
  have h22 : ‖residueAtom 0‖^2 =
      (progressionWeight 6 1 + progressionWeight 6 3 + progressionWeight 6 5) / 4 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (normalizedResidueHilbert 2 _) (normalizedResidueHilbert 2 _) = _
    rw [normalizedResidueHilbert_inner, periodic_paretoInner 6 (by norm_num) (residue 2)
      (fun k => residue_abs_le 2 k (by norm_num)) (residue_period_of_dvd (show 2 ∣ 6 by norm_num))]
    norm_num [Fin.sum_univ_succ, residue] <;> ring
  have h35 : progressionWeight 6 5 ≤ progressionWeight 6 3 :=
    (progressionWeight_summable 6 5 (by decide)).tsum_le_tsum
      (fun j => positiveWeight_le_of_pos_le (by omega) (by omega))
      (progressionWeight_summable 6 3 (by decide))
  have hpos : 0 < ‖residueAtom 0‖^2 := by
    rw [residueAtom_zero_norm_sq]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨div_nonneg (by rw [h23]; linarith [progressionWeight_nonneg 6 1,
    progressionWeight_nonneg 6 5]) hpos.le, (div_le_iff₀ hpos).2 ?_⟩
  rw [h22, h23]
  linarith

theorem projection_three_ae : ⇑(coreProjection (rawCoreVector 1)) =ᵐ[coreMeasure]
    fun t => (threeSlope : ℂ) * residueSymbol 0 t := by
  classical
  have h0 : 0 ∈ Set.range index := ⟨0, index_zero⟩
  have h1 : 1 ∉ Set.range index := fun ⟨k, hk⟩ => second_full_mode_omitted k hk
  have hproj : coreProjection (rawCoreVector 1) = (rawCoefficient 1 0 : ℂ) • fullCoreVector 0 := by
    rw [rawCoreVector, map_sum, Fin.sum_univ_two, map_smul, map_smul, coreProjection_on_full,
      coreProjection_on_full]
    change _ • (if 0 ∈ Set.range index then fullCoreVector 0 else 0) +
      _ • (if 1 ∈ Set.range index then fullCoreVector 1 else 0) = _
    rw [if_pos h0, if_neg h1, smul_zero, add_zero]
  have hpair : rawCoefficient 1 0 = inner ℝ (residueAtom 1) (residueMode (0 : Fin 2).val) := by
    rw [residueMode_expansion_finite 2 (0 : Fin 2)]
    simp only [rawCoefficient, Matrix.mul_apply, Matrix.transpose_apply, inner_sum, inner_smul_right,
      fullGram, RiemannResearch.Analysis.FiniteHilbertGram.gramMatrix]
    exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : (2/Real.sqrt (Real.log 2))^2 = 4/Real.log 2 := by
    rw [div_pow, Real.sq_sqrt hlog.le]; norm_num
  have hcoeff : rawCoefficient 1 0 * (2/Real.sqrt (Real.log 2)) = threeSlope := by
    rw [hpair, Fin.val_zero, residueMode_zero, inner_smul_right, real_inner_comm (residueAtom 0) (residueAtom 1)]
    change (2 / Real.sqrt (Real.log 2) * _) * _ = _
    rw [threeSlope, residueAtom_zero_norm_sq]
    calc
      _ = (2/Real.sqrt (Real.log 2))^2 * inner ℝ (residueAtom 0) (residueAtom 1) := by ring
      _ = _ := by rw [hs]; field_simp
  rw [hproj]
  filter_upwards [Lp.coeFn_smul (rawCoefficient 1 0 : ℂ) (fullCoreVector 0),
    fullCore_ae 1 (0 : Fin 1)] with t hx ht
  change _ = (threeSlope : ℂ) * residueSymbol 0 t
  rw [hx]
  change (rawCoefficient 1 0 : ℂ) * fullCoreVector 0 t = _
  have ht0 : fullCoreVector 0 t = arithmeticCore 0 t := ht
  rw [ht0, first_core, ← mul_assoc, ← Complex.ofReal_mul, hcoeff]

private theorem critical_power_norm (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ)^(-criticalPoint t)‖ = (Real.sqrt p)⁻¹ := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  change ‖((p : ℝ) : ℂ)^(-criticalPoint t)‖ = _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h, Complex.neg_re, criticalPoint_re,
    Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]

/-- The omitted coordinate cannot vanish, even at an individual zero ordinate. -/
theorem three_symbol_gap (t : ℝ) :
    (Real.sqrt 3 - Real.sqrt 2)/3 ≤ ‖residueSymbol 1 t - (threeSlope : ℂ) * residueSymbol 0 t‖ := by
  let h := threeSlope
  obtain ⟨h0, h2⟩ := threeSlope_bounds
  have ha : 0 ≤ (1/3 : ℝ) - h/2 := by dsimp [h]; linarith
  let z (p : ℕ) := (p : ℂ)^(-criticalPoint t)
  have zn (p : ℕ) (hp : 0 < p) : ‖z p‖ = (Real.sqrt p)⁻¹ := critical_power_norm p hp t
  have hs2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
    field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
    field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hz2 : ‖z 2‖ = Real.sqrt 2 / 2 := by
    have hs := zn 2 (by decide)
    norm_num only [Nat.cast_ofNat] at hs
    exact hs.trans hs2
  have hz3 : ‖z 3‖ = Real.sqrt 3 / 3 := by
    have hs := zn 3 (by decide)
    norm_num only [Nat.cast_ofNat] at hs
    exact hs.trans hs3
  let y : ℂ := (((1/3 : ℝ) - h/2 : ℝ) : ℂ) + (h : ℂ) * z 2
  have hy : ‖y‖ ≤ Real.sqrt 2 / 3 := by
    calc
      _ ≤ ‖(((1/3 : ℝ)-h/2 : ℝ) : ℂ)‖ + ‖(h : ℂ)*z 2‖ := norm_add_le _ _
      _ = (1/3 - h/2) + h*(Real.sqrt 2 / 2) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg h0, hz2]
      _ = 1/3 + h*((Real.sqrt 2 - 1)/2) := by ring
      _ ≤ 1/3 + (2/3)*((Real.sqrt 2 - 1)/2) := by
        have hr : 1 ≤ Real.sqrt 2 := by simpa using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
        exact add_le_add_right (mul_le_mul_of_nonneg_right h2 (by linarith)) _
      _ = _ := by ring
  have he : residueSymbol 1 t - (h : ℂ)*residueSymbol 0 t = y-z 3 := by
    dsimp [residueSymbol, y, z]
    push_cast
    norm_num <;> ring
  have hh := norm_sub_norm_le (z 3) y
  rw [hz3, norm_sub_rev] at hh
  change _ ≤ ‖residueSymbol 1 t - (h : ℂ)*residueSymbol 0 t‖
  rw [he]
  linarith

open RiemannResearch.Analysis in
theorem three_phase_gap (t : ℝ) :
    Real.sqrt 3 * ((Real.sqrt 3 - Real.sqrt 2)/3) ≤
      ‖PrimeOrdinatePhaseGram.column 3 t - (Real.sqrt 3 : ℂ) *
        star (1/3 - (threeSlope : ℂ)*residueSymbol 0 t)‖ := by
  rw [recover_prime_column Nat.prime_three t]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  rw [← mul_sub, ← star_sub, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : ((1/3 : ℂ) - residueSymbol 1 t) - (1/3 - (threeSlope : ℂ)*residueSymbol 0 t) =
      -(residueSymbol 1 t - (threeSlope : ℂ)*residueSymbol 0 t) := by ring
  rw [he, norm_neg]
  exact mul_le_mul_of_nonneg_left (three_symbol_gap t) (Real.sqrt_nonneg _)

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
