import RiemannResearch.Analysis.EmpiricalPrimeWordFMZ
import RiemannResearch.Analysis.PrimePowerFMZParseval
import RiemannResearch.Analysis.HilbertNuclearWeakLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Covariance on the compact prime orbit of the actual zero occurrences

For a fixed square-summable prime-power profile, take the mean outer product
of its rotated vectors. The Haar operator is diagonal with entries
`‖h i‖²`. The actual operators converge in nuclear norm. The signed FMZ
coefficient gives their first logarithmic correction entry by entry.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactGaugeOrbit SquareSummableSynthesis HilbertNuclear

local instance : MeasurableSpace PrimeTorus := borel _
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

abbrev Index := Nat.Primes × ℕ
abbrev Operator := HilbertSpace →L[ℂ] HilbertSpace

/-- The product character appearing in the row `i`, column `j` entry. -/
def entryWord (i j : Index) : PrimeWord :=
  primePowerWord i ++ (primePowerWord j).map (fun a => (a.1, -a.2))

theorem entry_character (i j : Index) (z : PrimeTorus) :
    character (entryWord i j) z = primePhase z i * star (primePhase z j) := by
  have h (k : Index) : character (primePowerWord k) z = primePhase z k := by
    simp [primePowerWord, character, coordinatePower, primePhase]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (zpow_natCast (z k.1 : ℂ) (k.2+1))
  rw [entryWord, character_append, ← star_character]
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, h]

theorem entry_haar (i j : Index) :
    haarMoment (entryWord i j) = if i = j then 1 else 0 := by
  rw [haarMoment_frequency, entryWord, wordFrequency_append, wordFrequency_neg, ← sub_eq_add_neg]
  simp only [sub_eq_zero, primePowerWord_frequency_injective.eq_iff]

def covariance (h : HilbertSpace) (μ : ProbabilityMeasure PrimeTorus) : Operator :=
  ∫ z, rankOne (primeOrbit h z) (primeOrbit h z) ∂μ

private theorem continuous_outer (h : HilbertSpace) :
    Continuous fun z => rankOne (primeOrbit h z) (primeOrbit h z) := by
  change Continuous fun z => ((ContinuousLinearMap.smulRightL ℂ HilbertSpace HilbertSpace)
    (innerSL ℂ (primeOrbit h z))) (primeOrbit h z)
  exact ((ContinuousLinearMap.smulRightL ℂ HilbertSpace HilbertSpace).continuous.comp
    ((innerSL ℂ).continuous.comp (primeOrbit_continuous h))).clm_apply (primeOrbit_continuous h)

private def entry (i j : Index) : Operator →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : Index => ℂ) 2 i).comp
    (ContinuousLinearMap.apply ℂ HilbertSpace (lp.single 2 j 1))

private theorem outer_entry (h : HilbertSpace) (i j : Index) (z : PrimeTorus) :
    entry i j (rankOne (primeOrbit h z) (primeOrbit h z)) =
      (h i * star (h j)) * character (entryWord i j) z := by
  change (inner ℂ (primeOrbit h z) (lp.single 2 j 1) • primeOrbit h z) i = _
  rw [lp.inner_single_right, RCLike.inner_apply, entry_character]
  change (1 * star (h j * primePhase z j)) * (h i * primePhase z i) = _
  rw [star_mul]
  ring

theorem covariance_entry (h : HilbertSpace) (μ : ProbabilityMeasure PrimeTorus) (i j : Index) :
    covariance h μ (lp.single 2 j 1) i =
      (h i * star (h j)) * ∫ z, character (entryWord i j) z ∂μ := by
  change entry i j (∫ z, rankOne (primeOrbit h z) (primeOrbit h z) ∂μ) = _
  rw [← (entry i j).integral_comp_comm ((continuous_outer h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [outer_entry]
  exact integral_const_mul _ _

/-- Product Haar makes the uncentered second moment diagonal, also at zero coordinates. -/
theorem haar_covariance_entry (h : HilbertSpace) (i j : Index) :
    covariance h primeHaar (lp.single 2 j 1) i = if i = j then h i * star (h i) else 0 := by
  rw [covariance_entry, primeHaar_word, entry_haar]
  split_ifs with hij <;> simp_all

/-- The logarithmic correction is obtained after centering at the Haar operator. -/
theorem log_scaled_covariance_entry (h : HilbertSpace) (i j : Index) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) *
      ((covariance h (empiricalProbability T) - covariance h primeHaar) (lp.single 2 j 1) i))
      atTop (𝓝 ((h i * star (h j)) *
        (((2 * Real.pi : ℝ) : ℂ) * Z07EmpiricalFMZ.fmzCoefficient (entryWord i j)))) := by
  apply ((Z07EmpiricalFMZ.log_scaled_empiricalMoment (entryWord i j)).const_mul
    (h i * star (h j))).congr'
  apply Eventually.of_forall
  intro T
  change (h i * star (h j)) * ((Real.log T : ℂ) * (_ - _)) =
    (Real.log T : ℂ) * (covariance h (empiricalProbability T) (lp.single 2 j 1) i -
      covariance h primeHaar (lp.single 2 j 1) i)
  rw [covariance_entry, covariance_entry, primeHaar_word]
  unfold Z07EmpiricalFMZ.empiricalMoment
  ring

private theorem covariance_pairing (h : HilbertSpace) (μ : ProbabilityMeasure PrimeTorus)
    (x y : HilbertSpace) : inner ℂ x (covariance h μ y) =
      ∫ z, inner ℂ x (primeOrbit h z) * inner ℂ (primeOrbit h z) y ∂μ := by
  let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ HilbertSpace y)
  change L (∫ z, rankOne (primeOrbit h z) (primeOrbit h z) ∂μ) = _
  rw [← L.integral_comp_comm ((continuous_outer h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z =>
    InnerProductSpace.inner_right_rankOne_apply x (primeOrbit h z) (primeOrbit h z) y))

private def axis (h : HilbertSpace) (i : Index) : HilbertSpace := lp.single 2 i (h i)

private theorem norm_axis (h : HilbertSpace) (i : Index) : ‖axis h i‖ = ‖h i‖ :=
  lp.norm_single (by norm_num) _ _

private theorem haar_expansion (h : HilbertSpace) :
    HasSum (fun i => rankOne (axis h i) (axis h i)) (covariance h primeHaar) := by
  classical
  have hs : Summable fun i => rankOne (axis h i) (axis h i) := by
    apply Summable.of_norm
    apply (SampledGauge.summable_norm_sq h).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    simpa only [norm_axis, pow_two] using rankOne_norm_le (axis h i) (axis h i)
  suffices hh : (∑' i, rankOne (axis h i) (axis h i)) = covariance h primeHaar by
    simpa only [hh] using hs.hasSum
  apply ext_single
  intro j
  ext i
  change entry i j (∑' k, rankOne (axis h k) (axis h k)) = _
  rw [(entry i j).map_tsum hs, haar_covariance_entry]
  rw [tsum_eq_single j]
  · change (inner ℂ (axis h j) (lp.single 2 j 1) • axis h j) i = _
    rw [lp.inner_single_right, RCLike.inner_apply]
    by_cases hij : i = j <;> simp [axis, lp.coeFn_single, hij, mul_comm]
  · intro k hk
    change (inner ℂ (axis h k) (lp.single 2 j 1) • axis h k) i = 0
    rw [lp.inner_single_right, RCLike.inner_apply]
    simp [axis, Pi.single_eq_of_ne (Ne.symm hk)]

private def sample (h : HilbertSpace) (T : ℝ) (c : Copies T) : HilbertSpace :=
  (((Real.sqrt (Ncount 0 T : ℝ))⁻¹ : ℝ) : ℂ) • primeOrbit h (phasePoint c.1.1.im)

private theorem inv_sqrt_sq (n : ℕ) : ((Real.sqrt (n : ℝ))⁻¹)^2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem sample_outer (h : HilbertSpace) (T : ℝ) (c : Copies T) :
    rankOne (sample h T c) (sample h T c) =
      ((Ncount 0 T : ℝ)⁻¹ : ℝ) • rankOne (primeOrbit h (phasePoint c.1.1.im))
        (primeOrbit h (phasePoint c.1.1.im)) := by
  let v := primeOrbit h (phasePoint c.1.1.im)
  let r := (Real.sqrt (Ncount 0 T : ℝ))⁻¹
  have hr : (r : ℂ) * r = (((Ncount 0 T : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (show r*r = _ from (pow_two r).symm.trans (inv_sqrt_sq _))
  ext x : 1
  change inner ℂ ((r : ℂ) • v) x • ((r : ℂ) • v) =
    ((Ncount 0 T : ℝ)⁻¹ : ℝ) • (inner ℂ v x • v)
  have hs := Complex.coe_smul ((Ncount 0 T : ℝ)⁻¹) (inner ℂ v x • v)
  refine Eq.trans ?_ hs
  rw [inner_smul_left, smul_smul, smul_smul]
  congr 1
  rw [← hr]
  simp [mul_comm, mul_assoc]

private theorem sample_mass (h : HilbertSpace) (T : ℝ) (c : Copies T) :
    ‖sample h T c‖ ^ 2 = (Ncount 0 T : ℝ)⁻¹ * ‖h‖^2 := by
  rw [sample, norm_smul, mul_pow, primeOrbit_norm, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_sqrt_sq]

private theorem covariance_eq_sample (h : HilbertSpace) (T : ℝ) (hn : 0 < Ncount 0 T) :
    covariance h (empiricalProbability T) =
      ∑ c : Copies T, rankOne (sample h T c) (sample h T c) := by
  simp_rw [sample_outer]
  unfold covariance
  rw [empiricalProbability_eq_raw T hn]
  unfold rawEmpiricalMeasure
  rw [integral_finsetSum_measure (fun c _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Ncount 0 T : ℝ)⁻¹)]

/-- Trace-class convergence for every square-summable prime-power profile.
Every sample column has squared norm `‖h‖²/N(T)`, so the total trace agrees
with the Haar trace at every nonempty cutoff. -/
theorem traceNorm_covariance_tendsto (h : HilbertSpace) :
    Tendsto (fun T => traceNorm (covariance h (empiricalProbability T) - covariance h primeHaar))
      atTop (𝓝 0) := by
  let A := fun T => ∑ c : Copies T, rankOne (sample h T c) (sample h T c)
  let m := fun T => ∑ c : Copies T, ‖sample h T c‖ ^ 2
  have he : A =ᶠ[atTop] fun T => covariance h (empiricalProbability T) :=
    eventually_count_pos.mono fun T ht => (covariance_eq_sample h T ht).symm
  have hm : Tendsto m atTop (𝓝 (‖h‖ ^ 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_count_pos] with T hT
    have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [m, sample_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
    field_simp
  have hw (x y : HilbertSpace) : Tendsto (fun T => inner ℂ x (A T y)) atTop
      (𝓝 (inner ℂ x (covariance h primeHaar y))) := by
    have ht := tendsto_covariance_pairing h empiricalProbability primeHaar
      (fun s => by rw [primeHaar_word]; exact tendsto_integral_character s) x y
    simp_rw [← covariance_pairing] at ht
    exact ht.congr' (he.mono fun T hT => congrArg (fun B : Operator => inner ℂ x (B y)) hT.symm)
  have hd : HasSum (fun i => ‖axis h i‖ ^ 2) (‖h‖ ^ 2) := by
    simpa only [norm_axis, SampledGauge.norm_sq_eq_tsum h] using (SampledGauge.summable_norm_sq h).hasSum
  have hs := traceNorm_tendsto_of_weak_of_mass A (covariance h primeHaar) (sample h) (axis h)
    (fun T => hasSum_fintype _) (haar_expansion h) (fun T => hasSum_fintype _) hd
    hw hm
  exact hs.congr' (he.mono fun T ht => congrArg (fun B : Operator => traceNorm (B - covariance h primeHaar)) ht)

/-- The empirical covariance is locally Lipschitz in the profile in trace norm,
with the same bound at every nonempty actual height. -/
theorem empirical_covariance_trace_lipschitz (h g : HilbertSpace) (T : ℝ) (hn : 0 < Ncount 0 T) :
    traceNorm (covariance h (empiricalProbability T) - covariance g (empiricalProbability T)) ≤
      ENNReal.ofReal ((‖h‖+‖g‖)*‖h-g‖) := by
  classical
  let X := fun f v : HilbertSpace => ∑ c : Copies T, rankOne (sample f T c) (sample v T c)
  have hm (f : HilbertSpace) : ∑' c : Copies T, ‖sample f T c‖^2 = ‖f‖^2 := by
    have hn' : (Ncount 0 T:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [tsum_fintype]
    simp only [sample_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_copies]
    field_simp
  have hX (f v : HilbertSpace) : traceNorm (X f v) ≤ ENNReal.ofReal (‖f‖*‖v‖) := by
    have hh := traceNorm_cross_le (sample f T) (sample v T) (hasSum_fintype _).summable (hasSum_fintype _).summable (hasSum_fintype _)
    simpa only [hm,← mul_pow,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hh
  have hd (c : Copies T) : sample (h-g) T c = sample h T c - sample g T c := by
    simp only [sample,← smul_sub]
    congr 1
    ext i
    change (h i-g i)*_ = h i*_-g i*_
    ring
  have hid : X h h-X g g = X (h-g) h + X g (h-g) := by
    dsimp only [X]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [hd]
    ext x : 1
    change inner ℂ (sample h T c) x • (sample h T c) - inner ℂ (sample g T c) x • (sample g T c) = _
    simp [inner_sub_left,sub_smul,smul_sub] <;> abel
  rw [covariance_eq_sample h T hn,covariance_eq_sample g T hn]
  change traceNorm (X h h-X g g) ≤ _
  rw [hid]
  refine (traceNorm_add_le _ _).trans ((add_le_add (hX _ _) (hX _ _)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1
  ring

/-- Profiles may move with height if they converge strongly in the Hilbert space. -/
theorem traceNorm_covariance_tendsto_moving_profile (f : ℝ → HilbertSpace) {h : HilbertSpace}
    (hf : Tendsto f atTop (𝓝 h)) :
    Tendsto (fun T => traceNorm (covariance (f T) (empiricalProbability T) - covariance h primeHaar)) atTop (𝓝 0) := by
  apply (traceNorm_tendsto_iff_gap _ _ _ (traceNorm_covariance_tendsto h)).mpr
  have hd := (tendsto_const_nhds (x:=h)).sub hf
  have hb := (tendsto_const_nhds (x:=‖h‖)).add hf.norm |>.mul hd.norm
  simp only [sub_self,norm_zero,mul_zero] at hb
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hb
  rw [ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht (Eventually.of_forall fun _ => bot_le)
  exact eventually_count_pos.mono (fun T hn => empirical_covariance_trace_lipschitz h (f T) T hn)

end RiemannResearch.Analysis.PrimeOrbitCovariance
