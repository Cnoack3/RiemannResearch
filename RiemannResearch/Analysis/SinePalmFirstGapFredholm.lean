import RiemannResearch.Analysis.SinePalmWindowModulus
import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Fredholm determinant of the first sine-Palm gap

The right-hand gap is the event that at least one reduced Palm point
belongs to (0,s]. We identify its one-mark Janossy series with one minus
the Fredholm void series. The integral identity partitions the cube
according to its maximal coordinate. Coincident coordinates contribute
zero to the determinant, so the partition identity holds pointwise.

The spacing formulation is Arias de Reyna and Rodgers, Theorem 2(iv)
and Remark 33, https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

open SinePalmRankTail PrimeCountingWindow
open RiemannResearch.RH.Pareto.ResidueMellin

/-- The distribution function of the first positive point of the reduced
sine Palm process, expressed using its Fredholm determinant on (0,s]. -/
def palmFirstGapCDF (s : ℝ) : ℝ := 1 - palmTwoGapVoid 0 s

private def palmCube (s : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Ioc 0 s

private theorem cube_measurable (s : ℝ) (k : ℕ) : MeasurableSet (palmCube s k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem cube_volume {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    volume.real (palmCube s k) = s ^ k := by
  simpa [Measure.real, palmCube] using
    Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => (0 : ℝ)) (b := fun _ => s) (fun _ => hs)

private def palmDet {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det

private theorem palmDet_continuous (k : ℕ) : Continuous (palmDet (k := k)) := by
  unfold palmDet
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))).sub
    ((Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))).mul
      (Real.continuous_sinc.comp (continuous_const.mul (continuous_apply j))))

private theorem palmDet_integrableOn (s : ℝ) (k : ℕ) :
    IntegrableOn (palmDet (k := k)) (palmCube s k) := by
  refine (integrableOn_const (by simp [palmCube, Real.volume_pi_Ioc]) :
    IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) (palmCube s k)).mono'
    (palmDet_continuous k).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖(Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef z).det_nonneg]
  exact reducedSineKernel_det_le_one z

private def maxCell {k : ℕ} (i : Fin k) : Set (Fin k → ℝ) :=
  {z | ∀ j, j ≠ i → z j < z i}

private theorem maxCell_measurable {k : ℕ} (i : Fin k) : MeasurableSet (maxCell i) := by
  classical
  have h :
      maxCell i = ⋂ j : Fin k, if j = i then univ else {z : Fin k → ℝ | z j < z i} := by
    ext z
    simp only [maxCell, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hz j
      by_cases hj : j = i <;> simp [hj, hz j]
    · intro hz j hj
      simpa [hj] using hz j
  rw [h]
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

private theorem sum_maxCells {k : ℕ} (i₀ : Fin k) (z : Fin k → ℝ) :
    (∑ i, (maxCell i).indicator palmDet z) = palmDet z := by
  classical
  by_cases hi : Function.Injective z
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) z
      ⟨i₀, Finset.mem_univ _⟩
    have hmi : z ∈ maxCell i :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_univ _)) (fun h => hj (hi h))
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact indicator_of_mem hmi _
    · intro j _ hj
      apply indicator_of_notMem
      exact fun hm => lt_asymm (hmi j hj) (hm i hj.symm)
  · have hz : palmDet z = 0 := by
      obtain ⟨i,j,hij,hEq⟩ := Function.not_injective_iff.mp hi
      unfold palmDet
      apply Matrix.det_zero_of_row_eq (Ne.symm hEq)
      funext l
      simp only [Matrix.of_apply, hij]
    simp [Set.indicator_apply, hz]

private theorem integral_maxCells_eq {s : ℝ} {k : ℕ} (a i : Fin k) :
    (∫ z in palmCube s k, (maxCell i).indicator palmDet z) =
      ∫ z in palmCube s k, (maxCell a).indicator palmDet z := by
  classical
  let p := Equiv.swap i a
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) p
  have he (z : Fin k → ℝ) (j : Fin k) : e z (p j) = z j :=
    by
      simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin k => ℝ) p z j)
  have hpa : p i = a := Equiv.swap_apply_left i a
  have hb : e ⁻¹' palmCube s k = palmCube s k := by
    ext z
    constructor
    · intro hz j _
      exact (he z j) ▸ hz (p j) (Set.mem_univ _)
    · intro hz j _
      obtain ⟨l, rfl⟩ := p.surjective j
      rw [he]
      exact hz l (Set.mem_univ _)
  have hm (z : Fin k → ℝ) : e z ∈ maxCell a ↔ z ∈ maxCell i := by
    constructor
    · intro h j hj
      have hne : p j ≠ a := fun hEq => hj (p.injective (hEq.trans hpa.symm))
      simpa only [← hpa, he] using h (p j) hne
    · intro h j hj
      obtain ⟨l, rfl⟩ := p.surjective j
      have hne : l ≠ i := fun hEq => hj ((congrArg p hEq).trans hpa)
      simpa only [← hpa, he] using h l hne
  have hd (z : Fin k → ℝ) : palmDet (e z) = palmDet z := by
    unfold palmDet
    rw [← Matrix.det_submatrix_equiv_self p (Matrix.of
      (fun (i j : Fin k) => reducedSineKernel (e z i) (e z j)))]
    congr 1
    ext j l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, he]
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) p).setIntegral_preimage_emb
    e.measurableEmbedding ((maxCell a).indicator (palmDet (k := k))) (palmCube s k)
  rw [hb] at h
  refine h.symm.trans ?_ |>.symm
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    change (maxCell a).indicator palmDet (e z) = (maxCell i).indicator palmDet z
    simp only [Set.indicator_apply, hm, hd])

private theorem cube_integral_eq_card_mul_max {s : ℝ} {k : ℕ} (a : Fin k) :
    (∫ z in palmCube s k, palmDet z) =
      (k : ℝ) * ∫ z in palmCube s k, (maxCell a).indicator palmDet z := by
  classical
  calc
    _ = ∫ z in palmCube s k, ∑ i, (maxCell i).indicator palmDet z :=
      integral_congr_ae (ae_of_all _ fun z => (sum_maxCells a z).symm)
    _ = ∑ i : Fin k, ∫ z in palmCube s k, (maxCell i).indicator palmDet z := by
      rw [integral_finsetSum _ (fun i _ =>
        (palmDet_integrableOn s k).indicator (maxCell_measurable i))]
    _ = _ := by
      simp_rw [integral_maxCells_eq a]
      simp

private def firstCoordinate (r : ℕ) : Fin (1 + r) := (0 : Fin 1).castAdd r

private theorem maxCell_first {r : ℕ} {z : Fin (1 + r) → ℝ} :
    (∀ i : Fin r, z (i.natAdd 1) < z (firstCoordinate r)) ↔
      z ∈ maxCell (firstCoordinate r) := by
  constructor
  · intro h j hj
    have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext (by simpa [firstCoordinate] using h0))
    let i : Fin r := ⟨j.val - 1, by omega⟩
    have he : i.natAdd 1 = j := Fin.ext (by
      change 1 + (j.val - 1) = j.val
      omega)
    simpa only [he] using h i
  · intro h j
    apply h
    intro hEq
    have hv := congrArg Fin.val hEq
    change 1 + j.val = 0 at hv
    omega

/-- The mark in the Janossy integrand is the highest of its r+1 coordinates.
The r! coefficient becomes (r+1)! after integrating the symmetric density. -/
theorem first_palmCoeff_eq_windowMoment (s : ℝ) (r : ℕ) :
    palmCoeff (d := 0) s (fun _ => s) r = palmWindowMoment 0 s (r + 1) := by
  classical
  rw [Nat.add_comm r 1]
  have he :
      palmCoeff (d := 0) s (fun _ => s) r =
        (∫ z in palmCube s (1 + r), (maxCell (firstCoordinate r)).indicator palmDet z) /
          r.factorial := by
    unfold palmCoeff
    congr 1
    apply setIntegral_congr_fun (cube_measurable _ _)
    intro z hz
    have hm : StrictMono (fun i : Fin 1 => z (i.castAdd r)) := by
      intro i j hij
      exact ((ne_of_lt hij) (Subsingleton.elim i j)).elim
    have hs : ∀ i : Fin 1, z (i.castAdd r) ≤ s := fun i =>
      (hz (i.castAdd r) (Set.mem_univ _)).2
    have hfirst : (0 : Fin 1).castAdd r = firstCoordinate r := rfl
    simp only [hm, hs, true_and, Fin.last_zero, hfirst, forall_const, maxCell_first,
      Set.indicator_apply, palmDet]
  rw [he, palmWindowMoment, neg_zero]
  change _ = (∫ z in palmCube s (1 + r), palmDet z) / (((1 + r).factorial : ℕ) : ℝ)
  rw [cube_integral_eq_card_mul_max (firstCoordinate r)]
  have hf : ((1 + r).factorial : ℝ) = (↑(1 + r) : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.add_comm 1 r, Nat.factorial_succ, Nat.cast_mul]
  rw [hf, mul_div_mul_left _ _ (by positivity : ((1 + r : ℕ) : ℝ) ≠ 0)]

private theorem palmWindowMoment_zero {s : ℝ} (hs : 0 ≤ s) :
    palmWindowMoment 0 s 0 = 1 := by
  unfold palmWindowMoment
  simp only [neg_zero, Matrix.det_isEmpty, Nat.factorial_zero, Nat.cast_one, div_one,
    setIntegral_const, smul_eq_mul, mul_one]
  simpa only [palmCube, pow_zero] using cube_volume hs 0

private theorem signed_window_summable {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun k => (-1 : ℝ) ^ k * palmWindowMoment 0 s k) := by
  apply (NormedSpace.expSeries_div_hasSum_exp s).summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (palmWindowMoment_bounds le_rfl hs k).1]
  simpa only [zero_add] using (palmWindowMoment_bounds le_rfl hs k).2

/-- The first-gap Janossy expansion equals one minus the full Fredholm
determinant of the reduced sine Palm kernel on the right-hand interval. -/
theorem first_palmBlockSeries_eq_fredholm {s : ℝ} (hs : 0 ≤ s) :
    palmBlockSeries (d := 0) s (fun _ => s) = palmFirstGapCDF s := by
  let a (k : ℕ) := (-1 : ℝ) ^ k * palmWindowMoment 0 s k
  have ha : Summable a := signed_window_summable hs
  have hz : a 0 = 1 := by simp [a, palmWindowMoment_zero hs]
  have he (k : ℕ) : a (k + 1) = -((-1 : ℝ) ^ k * palmCoeff (d := 0) s (fun _ => s) k) := by
    simp only [a, pow_succ, first_palmCoeff_eq_windowMoment]
    ring
  change (∑' k, (-1 : ℝ)^k * palmCoeff (d := 0) s (fun _ => s) k) = 1 - ∑' k, a k
  rw [← ha.sum_add_tsum_nat_add 1, Finset.sum_range_one, hz]
  simp_rw [he, tsum_neg]
  ring


open ThreePrimeFirstGap

/-- The Fredholm gap CDF has a continuous model-side modulus. -/
theorem palmFirstGapCDF_abs_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |palmFirstGapCDF t - palmFirstGapCDF s| ≤ |Real.exp t - Real.exp s| := by
  have hdiff : palmFirstGapCDF t - palmFirstGapCDF s =
      -(palmTwoGapVoid 0 t - palmTwoGapVoid 0 s) := by
    unfold palmFirstGapCDF
    ring
  rw [hdiff, abs_neg]
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    simpa only [zero_add] using
      palmTwoGapVoid_nested_modulus (a := 0) (b := s) (c := 0) (d := t)
        le_rfl hs le_rfl h
  · rw [abs_sub_comm (palmTwoGapVoid 0 t), abs_sub_comm (Real.exp t),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    simpa only [zero_add] using
      palmTwoGapVoid_nested_modulus (a := 0) (b := t) (c := 0) (d := s)
        le_rfl ht le_rfl h

theorem continuousOn_palmFirstGapCDF : ContinuousOn palmFirstGapCDF (Ici 0) := by
  intro s hs
  have h : Tendsto Real.exp (𝓝[Ici 0] s) (𝓝 (Real.exp s)) :=
    Real.continuous_exp.continuousAt.continuousWithinAt
  have hu := (h.sub (tendsto_const_nhds (x := Real.exp s))).norm
  simp only [sub_self, norm_zero, Real.norm_eq_abs] at hu
  have hf : Tendsto (fun t => palmFirstGapCDF t - palmFirstGapCDF s)
      (𝓝[Ici 0] s) (𝓝 0) := by
    apply squeeze_zero_norm' _ hu
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs]
    exact palmFirstGapCDF_abs_sub_le hs ht
  change Tendsto palmFirstGapCDF (𝓝[Ici 0] s) (𝓝 (palmFirstGapCDF s))
  simpa only [sub_add_cancel, zero_add] using
    hf.add (tendsto_const_nhds (x := palmFirstGapCDF s))

/-- The CDF of the first component of the specified sine model is its
right-hand reduced Palm Fredholm gap CDF. -/
theorem firstPalmLaw_cdf_eq_fredholm {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) {s : ℝ} (hs : 0 ≤ s) :
    (firstPalmLaw P : Measure ℝ).real (Iic s) = palmFirstGapCDF s := by
  rw [firstPalmLaw_cdf h s hs, first_palmBlockSeries_eq_fredholm hs]

/-- The Fredholm first-gap law puts zero mass on every nonnegative point. -/
theorem firstPalmLaw_singleton_eq_zero {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) {s : ℝ} (hs : 0 ≤ s) :
    (firstPalmLaw P : Measure ℝ) {s} = 0 := by
  rcases hs.eq_or_lt with hzero | hpos
  · subst s
    exact measure_mono_null (by simp) (AriasRodgersSpacing.firstPalmLaw_Iic_zero h.palm)
  let μ := (firstPalmLaw P : Measure ℝ)
  let a := μ.real {s}
  have hbound (t : ℝ) (ht : 0 ≤ t) (hts : t < s) :
      a ≤ Real.exp s - Real.exp t := by
    have hd : Disjoint (Iic t) ({s} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (not_le_of_gt hts)
    have hu : Iic t ∪ ({s} : Set ℝ) ⊆ Iic s :=
      union_subset (Iic_subset_Iic.mpr hts.le) (by simp)
    have hle := measureReal_mono (μ := μ) hu (measure_ne_top μ _)
    rw [measureReal_union hd (measurableSet_singleton s), firstPalmLaw_cdf_eq_fredholm h ht,
      firstPalmLaw_cdf_eq_fredholm h hpos.le] at hle
    change palmFirstGapCDF t + a ≤ palmFirstGapCDF s at hle
    have hm := (le_abs_self (palmFirstGapCDF s - palmFirstGapCDF t)).trans
      (palmFirstGapCDF_abs_sub_le ht hpos.le)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hts.le))] at hm
    linarith only [hle, hm]
  have hlim : Tendsto (fun t => Real.exp s - Real.exp t) (𝓝[<] s) (𝓝 0) := by
    have he : Tendsto Real.exp (𝓝[<] s) (𝓝 (Real.exp s)) :=
      Real.continuous_exp.continuousAt.continuousWithinAt
    simpa using (tendsto_const_nhds (x := Real.exp s)).sub he
  have hm : a ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with t ht ht0
    exact hbound t ht0.le ht
  have ha : (μ {s}).toReal = 0 := le_antisymm hm ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp ha).resolve_right (measure_ne_top μ _)


open MontgomeryPositiveGap

/-- A diagonal bound on a symmetric box gives a power bound for every
reduced sine determinant, in all factorial orders. -/
theorem reduced_det_le_abs_box_power {s : ℝ} (hs : 0 < s) {k : ℕ}
    (z : Fin k → ℝ) (hz : ∀ i, |z i| ≤ s) :
    (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det ≤ ((Real.pi ^ 2 / 3) * s ^ 2) ^ k := by
  let C := (Real.pi ^ 2 / 3) * s ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let A := Matrix.of (fun i j : Fin k => reducedSineKernel (z i) (z j))
  let B := C⁻¹ • A
  have hB : B.PosSemidef := (reducedSineKernel_posSemidef z).smul (inv_nonneg.mpr hC.le)
  have ha (i : Fin k) : A i i ≤ C := by
    have hp : |Real.pi * z i| ≤ Real.pi * s := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hz i) Real.pi_pos.le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at hsq
    change reducedSineKernel (z i) (z i) ≤ C
    rw [reducedSineKernel_diag]
    calc
      _ ≤ (Real.pi * z i)^2 / 3 := GaussianGapTests.one_sub_sinc_sq_le _
      _ ≤ (Real.pi * s)^2 / 3 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      _ = _ := by dsimp [C]; ring
  have htrace : 0 ≤ (1 - B).trace := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ (1 - B) i i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, B, Matrix.smul_apply, smul_eq_mul]
    apply sub_nonneg.mpr
    calc
      _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (ha i) (inv_nonneg.mpr hC.le)
      _ = _ := inv_mul_cancel₀ hC.ne'
  have hb : B.det ≤ 1 := hB.det_le_exp_neg_trace_defect.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htrace))
  have he : C • B = A := by
    simp only [B, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  change A.det ≤ C ^ k
  rw [← he, Matrix.det_smul, Fintype.card_fin]
  exact mul_le_of_le_one_right (by positivity) hb

private theorem reduced_det_le_box_power {s : ℝ} (hs : 0 < s) {k : ℕ}
    (z : Fin k → ℝ) (hz : z ∈ palmCube s k) :
    palmDet z ≤ ((Real.pi ^ 2 / 3) * s ^ 2) ^ k :=
  reduced_det_le_abs_box_power hs z fun i => by
    have hi := hz i (Set.mem_univ _)
    simpa only [abs_of_nonneg hi.1.le] using hi.2

private theorem palmWindowMoment_le_cubic_power {s : ℝ} (hs : 0 < s) (k : ℕ) :
    palmWindowMoment 0 s k ≤ ((Real.pi ^ 2 / 3) * s ^ 3) ^ k / k.factorial := by
  let C := Real.pi ^ 2 / 3
  let B := palmCube s k
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (C * s ^ 2) ^ k) B :=
    integrableOn_const (by simp [B, palmCube, Real.volume_pi_Ioc])
  have hb : ∀ᵐ z ∂(volume.restrict B), ‖palmDet z‖ ≤ (C * s ^ 2) ^ k := by
    filter_upwards [ae_restrict_mem (cube_measurable s k)] with z hz
    have hn : 0 ≤ palmDet z := (reducedSineKernel_posSemidef z).det_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact reduced_det_le_box_power hs z hz
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B) hi hb
  have hvol : volume.real B = s ^ k := cube_volume hs.le k
  rw [setIntegral_const, smul_eq_mul, hvol, Real.norm_eq_abs] at h
  have had : palmWindowMoment 0 s k = (∫ z in B, palmDet z) / k.factorial := by
    simp only [palmWindowMoment, neg_zero, B, palmCube, palmDet]
  rw [had]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [← mul_pow]
  congr 1
  ring

/-- The terms of order at least two in the reduced Palm Fredholm expansion. -/
theorem palmFirstGapCDF_sub_sineGapMass_le {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    |palmFirstGapCDF s - sineGapMass s| ≤
      ((Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)) * s ^ 6 := by
  let C := Real.pi ^ 2 / 3
  let a (k : ℕ) := (-1 : ℝ)^k * palmWindowMoment 0 s k
  have hsum : Summable a := signed_window_summable hs.le
  have htail : Summable (fun k => a (k + 2)) := (summable_nat_add_iff 2).mpr hsum
  have hg := (NormedSpace.expSeries_div_hasSum_exp C).mul_left (C ^ 2 * s ^ 6)
  have hdom (k : ℕ) : ‖a (k + 2)‖ ≤ (C ^ 2 * s ^ 6) * (C ^ k / k.factorial) := by
    rw [Real.norm_eq_abs]
    simp only [a, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (palmWindowMoment_bounds le_rfl hs.le (k + 2)).1]
    refine (palmWindowMoment_le_cubic_power hs (k + 2)).trans ?_
    change (C * s ^ 3) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ _
    rw [mul_pow, pow_add C, pow_add (s ^ 3), ← pow_mul, ← pow_mul]
    have hsp : s ^ (3 * k) ≤ 1 := pow_le_one₀ hs.le hs₁
    have hd : C ^ k * C ^ 2 * (s ^ (3 * k) * s ^ (3 * 2)) ≤
        (C ^ 2 * s ^ 6) * C ^ k := by
      calc
        _ = ((C ^ 2 * s ^ 6) * C ^ k) * s ^ (3 * k) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by dsimp [C]; positivity) hsp
    exact (div_le_div₀ (by dsimp [C]; positivity) hd (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ k + 2 by omega)))).trans_eq (by ring)
  have h := (norm_tsum_le_tsum_norm htail.norm).trans (htail.norm.tsum_le_tsum hdom hg.summable)
  rw [hg.tsum_eq, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs] at h
  have h01 : (∑ k ∈ Finset.range 2, a k) = 1 - sineGapMass s := by
    have h1 : palmWindowMoment 0 s 1 = sineGapMass s := by
      simpa [sineGapMass] using palmWindowMoment_one le_rfl hs.le
    simp [Finset.sum_range_succ, a, palmWindowMoment_zero hs.le, h1, sub_eq_add_neg]
  have he : palmFirstGapCDF s - sineGapMass s = -(∑' k, a (k + 2)) := by
    change 1 - (∑' k, a k) - sineGapMass s = _
    rw [← hsum.sum_add_tsum_nat_add 2, h01]
    ring
  rw [he, abs_neg]
  calc
    _ ≤ _ := h
    _ = _ := by dsimp [C]; ring

/-- The alternating Taylor upper bound on the nonnegative half-line. -/
theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f := fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf (t : ℝ) : HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
    apply h.congr_deriv
    norm_num <;> ring
  have hzero : (0 : ℝ) ∈ Ici 0 := by simp
  have hfm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t).deriv]
      have ht₀ : 0 ≤ t := interior_subset ht
      linarith only [Real.sin_ge_sub_cube ht₀]
  have hf₀ : f 0 = 0 := by simp [f]
  let g := fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
    apply h.congr_deriv
    norm_num [f] <;> ring
  have hgm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t).deriv, ← hf₀]
      exact hfm hzero (interior_subset ht) (interior_subset ht)
  have hg₀ : g 0 = 0 := by simp [g]
  have hmono := hgm hzero (show x ∈ Ici 0 from hx) hx
  rw [hg₀] at hmono
  exact sub_nonneg.mp hmono

private theorem sinc_quartic_bound {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ 2 / 3 - (1 - Real.sinc x ^ 2) ≤ (2 / 45 : ℝ) * x ^ 4 := by
  rcases hx.eq_or_lt with h | hp
  · subst x
    norm_num
  let a := 1 - x ^ 2 / 6
  have hx2 : x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx hx₁ 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hl : a ≤ Real.sinc x := by
    rw [Real.sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
    dsimp [a]
    nlinarith only [Real.sin_ge_sub_cube hx]
  have hu : Real.sinc x - a ≤ x ^ 4 / 120 := by
    rw [sub_le_iff_le_add, Real.sinc_of_ne_zero hp.ne', div_le_iff₀ hp]
    dsimp [a]
    nlinarith only [sin_le_quintic hx]
  have hsum : Real.sinc x + a ≤ 2 := by
    dsimp [a]
    linarith only [Real.sinc_le_one x, sq_nonneg x]
  have hsq : Real.sinc x ^ 2 - a ^ 2 ≤ (x ^ 4 / 120) * 2 := by
    calc
      _ = (Real.sinc x - a) * (Real.sinc x + a) := by ring
      _ ≤ _ := mul_le_mul hu hsum (add_nonneg (ha.trans hl) ha) (by positivity)
  dsimp [a] at hsq
  nlinarith only [hsq]

private theorem sineGapMass_cubic_error {s : ℝ} (hs : 0 ≤ s) (hp : Real.pi * s ≤ 1) :
    |sineGapMass s - (Real.pi ^ 2 / 9) * s ^ 3| ≤ (2 * Real.pi ^ 4 / 225) * s ^ 5 := by
  have hφ : Continuous (fun t : ℝ => 1 - Real.sinc (Real.pi * t) ^ 2) := by fun_prop
  have hψ : Continuous (fun t : ℝ => (Real.pi ^ 2 / 3) * t ^ 2) := by fun_prop
  have hc : Continuous (fun t : ℝ => (2 * Real.pi ^ 4 / 45) * t ^ 4) := by fun_prop
  have he : (∫ t in (0 : ℝ)..s, (Real.pi ^ 2 / 3) * t ^ 2) =
      (Real.pi ^ 2 / 9) * s ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr (ActualZeroOrdinate.sineGapMass_le_cubic hs)), ← he]
  unfold sineGapMass
  rw [neg_sub, ← intervalIntegral.integral_sub
    (hψ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ t in (0 : ℝ)..s, (2 * Real.pi ^ 4 / 45) * t ^ 4 := by
      apply intervalIntegral.integral_mono_on hs ((hψ.sub hφ).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro t ht
      have h := sinc_quartic_bound (mul_nonneg Real.pi_pos.le ht.1)
        ((mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le).trans hp)
      change (Real.pi ^ 2 / 3) * t ^ 2 - (1 - Real.sinc (Real.pi * t) ^ 2) ≤
        (2 * Real.pi ^ 4 / 45) * t ^ 4
      nlinarith only [h]
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- The first sine-Palm gap has cubic repulsion with coefficient pi²/9.
The estimate keeps the scalar Taylor error and the Fredholm tail. -/
theorem palmFirstGapCDF_cubic_error {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hp : Real.pi * s ≤ 1) :
    |palmFirstGapCDF s - (Real.pi ^ 2 / 9) * s ^ 3| ≤
      (2 * Real.pi ^ 4 / 225 +
        (Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)) * s ^ 5 := by
  let A := 2 * Real.pi ^ 4 / 225
  let B := (Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)
  have hpow : s ^ 6 ≤ s ^ 5 := by
    rw [show (6 : ℕ) = 5 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hs₁
  calc
    _ = |(palmFirstGapCDF s - sineGapMass s) +
        (sineGapMass s - (Real.pi ^ 2 / 9) * s ^ 3)| := by congr 1; ring
    _ ≤ |palmFirstGapCDF s - sineGapMass s| +
        |sineGapMass s - (Real.pi ^ 2 / 9) * s ^ 3| := abs_add_le _ _
    _ ≤ B * s ^ 6 + A * s ^ 5 := add_le_add (palmFirstGapCDF_sub_sineGapMass_le hs hs₁)
      (sineGapMass_cubic_error hs.le hp)
    _ ≤ B * s ^ 5 + A * s ^ 5 :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by dsimp [B]; positivity)) le_rfl
    _ = _ := by dsimp [A, B]; ring


/-- The small-gap limit gives the exact cubic repulsion coefficient. -/
theorem palmFirstGapCDF_div_cube_tendsto :
    Tendsto (fun s => palmFirstGapCDF s / s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 9)) := by
  let C := 2 * Real.pi ^ 4 / 225 + (Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt
  have hsmall : Tendsto (fun s : ℝ => C * s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hi.pow 2).const_mul C
  have herr : Tendsto (fun s => palmFirstGapCDF s / s ^ 3 - Real.pi ^ 2 / 9)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    have hδ : 0 < min 1 Real.pi⁻¹ := lt_min zero_lt_one (inv_pos.mpr Real.pi_pos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s hs hlt
    have hp : Real.pi * s ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) Real.pi_pos.le
      simpa [Real.pi_ne_zero] using hh
    have hr := palmFirstGapCDF_cubic_error hs (hlt.le.trans (min_le_left _ _)) hp
    have hs3 : 0 < s ^ 3 := pow_pos hs _
    have he : palmFirstGapCDF s / s ^ 3 - Real.pi ^ 2 / 9 =
        (palmFirstGapCDF s - (Real.pi ^ 2 / 9) * s ^ 3) / s ^ 3 := by
      rw [sub_div, mul_div_assoc, div_self hs3.ne', mul_one]
    rw [Real.norm_eq_abs, he, abs_div, abs_of_pos hs3, div_le_iff₀ hs3, mul_assoc, ← pow_add]
    exact hr
  have h := herr.add (tendsto_const_nhds (x := (Real.pi ^ 2 / 9 : ℝ)))
  rw [zero_add] at h
  exact h.congr (fun s => sub_add_cancel _ _)

end RiemannResearch.Analysis.SinePalmGapBlockSieve
