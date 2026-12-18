import RiemannResearch.RH.ParetoMultiPalm
import RiemannResearch.RH.ParetoUnitBandKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The sine sampling matrix at distinct real sites is nonsingular

Expand the band integral and eliminate one exponential at a time
by a first-order differential operator.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open SpectralObstruction MeasureTheory Set
variable {ι : Type*}

private theorem exp_independent (s : Finset ι) (w : ι → ℂ) (hw : Function.Injective w)
    (a : ι → ℂ)
    (h : ∀ t ∈ Ioo (-(1 : ℝ) / 2) (1 / 2), ∑ i ∈ s, a i * Complex.exp (w i * t) = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, a j * (w j - w i) = 0 := by
      apply ih
      intro t ht
      have hd : HasDerivAt
          (fun r : ℝ => ∑ j ∈ insert i s, a j * Complex.exp (w j * r))
          (∑ j ∈ insert i s, a j * (Complex.exp (w j * t) * (w j * 1))) t := by
        apply HasDerivAt.fun_sum
        intro j _
        exact (((hasDerivAt_id t).ofReal_comp.const_mul (w j)).cexp).const_mul (a j)
      have hz : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 t]
          (fun r : ℝ => ∑ j ∈ insert i s, a j * Complex.exp (w j * r)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact (h r hr).symm
      have hd0 := (hd.congr_of_eventuallyEq hz).unique (hasDerivAt_const t (0 : ℂ))
      have hh := congrArg (fun q : ℂ => q - w i * (∑ j ∈ insert i s,
        a j * Complex.exp (w j * t))) hd0
      conv_rhs at hh => rw [h t ht, mul_zero, sub_zero]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi] at hh
      have he : a i * (Complex.exp (w i * t) * (w i * 1)) -
          w i * (a i * Complex.exp (w i * t)) = 0 := by ring
      rw [he, zero_add] at hh
      refine Eq.trans (Finset.sum_congr rfl ?_) hh
      intro j _
      ring
    have hzero (j : ι) (hj : j ∈ s) : a j = 0 :=
      (mul_eq_zero.mp (hs j hj)).resolve_right (sub_ne_zero.mpr
        (fun he => hi (hw he ▸ hj)))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hh := h 0 (by constructor <;> norm_num)
      rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [hzero k hk, zero_mul])] at hh
      simpa using hh
    · exact hzero j hj

private def freq (x : ℝ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * x

private theorem freq_inj : Function.Injective freq := by
  intro x y h
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ hp h)

private def wave (x t : ℝ) := Complex.exp (freq x * t)

private theorem pair_wave (x y : ℝ) :
    (∫ t in -(1 : ℝ) / 2..1 / 2, starRingEnd ℂ (wave x t) * wave y t) = sineEntry x y := by
  have he (t : ℝ) : starRingEnd ℂ (wave x t) * wave y t =
      Complex.exp ((-2 * (Real.pi * (x-y) : ℝ) * Complex.I) * t) := by
    rw [wave, wave, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [freq, map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [he]
  simpa [unitBandKernel, sineEntry, neg_div] using unitBandKernel_eq 0 (x-y)

variable [Fintype ι]

private def packet (z : ι → ℝ) (a : ι → ℂ) (t : ℝ) := ∑ j, a j * wave (z j) t

private theorem packet_cont (z : ι → ℝ) (a : ι → ℂ) : Continuous (packet z a) := by
  unfold packet wave
  fun_prop

private theorem packet_zero_integral (z : ι → ℝ) (a : ι → ℂ)
    (ha : (sample sineEntry z z).mulVec a = 0) :
    (∫ t in -(1 : ℝ) / 2..1 / 2, starRingEnd ℂ (packet z a t) * packet z a t) = 0 := by
  have he (i : ι) : (∫ t in -(1 : ℝ) / 2..1 / 2, starRingEnd ℂ (wave (z i) t) *
      packet z a t) = 0 := by
    have hf (t : ℝ) : starRingEnd ℂ (wave (z i) t) * packet z a t =
        ∑ j, a j * (starRingEnd ℂ (wave (z i) t) * wave (z j) t) := by
      rw [packet, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp_rw [hf]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, pair_wave]
      rw [show (∑ j, a j * sineEntry (z i) (z j)) =
        (sample sineEntry z z).mulVec a i from Finset.sum_congr rfl fun j _ => mul_comm _ _]
      rw [ha, Pi.zero_apply]
    · intro j _
      apply Continuous.intervalIntegrable
      unfold wave
      fun_prop
  have hf (t : ℝ) : starRingEnd ℂ (packet z a t) * packet z a t =
      ∑ i, starRingEnd ℂ (a i) * (starRingEnd ℂ (wave (z i) t) * packet z a t) := by
    simp only [packet, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  simp_rw [hf]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, he, mul_zero, Finset.sum_const_zero]
  · intro j _
    apply Continuous.intervalIntegrable
    have hc := packet_cont z a
    unfold wave
    fun_prop

variable [DecidableEq ι]

theorem sine_sample_det_ne_zero {z : ι → ℝ} (hz : Function.Injective z) :
    (sample sineEntry z z).det ≠ 0 := by
  intro hd
  obtain ⟨a, ha, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := packet_zero_integral z a hm
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow] at h
  rw [intervalIntegral.integral_of_le (by norm_num)] at h
  have hcast := integral_ofReal (𝕜 := ℂ)
    (μ := volume.restrict (Ioc (-(1 : ℝ) / 2) (1 / 2))) (f := fun t => ‖packet z a t‖^2)
  have h' := hcast.symm.trans h
  have hr : (∫ t in Ioc (-(1 : ℝ) / 2) (1 / 2), ‖packet z a t‖^2) = 0 :=
    Complex.ofReal_eq_zero.mp h'
  have hc := (packet_cont z a).norm.pow 2
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun t => sq_nonneg (‖packet z a t‖))
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hr
  have he : ∀ t ∈ Ioo (-(1 : ℝ) / 2) (1 / 2), packet z a t = 0 := by
    intro t ht
    by_contra hn
    let U := Ioo (-(1 : ℝ) / 2) (1 / 2) ∩ {r : ℝ | 0 < ‖packet z a r‖^2}
    have ho : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hc)
    have hp : 0 < volume U := ho.measure_pos volume ⟨t, ht, pow_pos (norm_pos_iff.mpr hn) _⟩
    have hnul := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp hae)
    apply hp.ne'
    refine measure_mono_null ?_ hnul
    intro r hr'
    exact fun hh => hr'.2.ne' (hh (Ioo_subset_Ioc_self hr'.1))
  apply ha
  exact funext fun i => exp_independent Finset.univ (freq ∘ z)
    (freq_inj.comp hz) a he i (Finset.mem_univ i)

/-- No inverse or separation assumption beyond distinct anchors. -/
theorem distinct_multiPalm (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℝ) {z : ι → ℝ} (hz : Function.Injective z) :
    (∀ᶠ j in atTop, (sample (centeredGram (N j) c) z z).det ≠ 0) ∧
    (∀ x y, Tendsto (fun j => multiPalm (centeredGram (N j) c) z x y) atTop
      (𝓝 (multiPalm sineEntry z x y))) ∧
    ∀ (k : ℕ) (w : Fin k → ℝ),
      Tendsto (fun j => (sample (multiPalm (centeredGram (N j) c) z) w w).det)
        atTop (𝓝 (sample (multiPalm sineEntry z) w w).det) := by
  have h := sine_sample_det_ne_zero hz
  have hg := centeredGram_limit N hN c
  exact ⟨(sample_det_limit hg z z).eventually_ne h,
    multiPalm_limit hg z h, fun _ w => multiPalm_det_limit hg z h w w⟩

/-- Moving actual zero coordinates. A relabelling f j sends each limiting
anchor to its exact finite location. The unrestricted Gram limit and the
legal diagonal are separate input estimates at this scale. -/
theorem moving_legal_multiPalm (N : ℕ → ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ)
    {z : ι → ℝ} (hz : Function.Injective z)
    (hzero : ∀ j, zeroChart (N j) (c j) (f j ∘ z))
    (hg : ∀ x y, Tendsto (fun j => centeredGram (N j) (c j) (f j x) (f j y))
      atTop (𝓝 (sineEntry x y)))
    (ha : ∀ x, Tendsto (fun j => (centeredLegal (N j) (c j) (f j x) (f j x)).re)
      atTop (𝓝 (multiPalm sineEntry z x x).re)) (x y : ℝ) :
    Tendsto (fun j => centeredLegal (N j) (c j) (f j x) (f j y))
      atTop (𝓝 (multiPalm sineEntry z x y)) := by
  let v := fun j u => centeredVector (N j) (c j) (f j u)
  let P := fun j => deletedSpace (v j) z
  let W := fun j => complexLegalClassSpace (N j)
  let B := fun j u t => ⟪(P j).starProjection (v j u), (P j).starProjection (v j t)⟫_ℂ
  let G := fun j u t => centeredGram (N j) (c j) (f j u) (f j t)
  have hdet := sine_sample_det_ne_zero hz
  have hb (u t : ℝ) : Tendsto (fun j => B j u t) atTop (𝓝 (multiPalm sineEntry z u t)) := by
    apply (multiPalm_limit (A := G) hg z hdet u t).congr'
    filter_upwards [(sample_det_limit (A := G) hg z z).eventually_ne hdet] with j hj
    exact (multiPalm_projection (K := G j) (v j) z (fun _ _ => rfl) hj u t).symm
  have hle (j : ℕ) : W j ≤ P j := legal_le_deleted (hzero j)
  exact kernel_limit_of_gram_error (E := fun j => ClassFiber (N j))
    (A := fun j u t => centeredLegal (N j) (c j) (f j u) (f j t))
    (B := B) (fun j u => (P j).starProjection (v j u) - (W j).starProjection (v j u))
    (fun j u t => nested_gram_error _ _ (hle j) (v j u) (v j t)) hb ha x y

end RiemannResearch.RH.Pareto.ResidueMellin
