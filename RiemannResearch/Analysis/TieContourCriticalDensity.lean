import RiemannResearch.Analysis.SignedPrimeRadialCount
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.MarkedZetaZeros
import RiemannResearch.Analysis.PrimePassageTracyWidom

/-!
# Horizontal contour counts at tied ordinates

At an ordinate t, translate the poles of the fiber by 1 / 2 + it. Their
translated positions are the real numbers β - 1 / 2. A small circle recovers
the order on the line even when several zero occurrences share t.
-/

noncomputable section
open Filter Set Metric Complex Zeta23 Asymptotics
open scoped BigOperators Topology Interval

namespace RiemannResearch.Analysis.TieContourCriticalDensity

open ActualZeroOrdinate SignedPrimeRadialCount LowFrequencyMellinPrimeDetector
open ActualZeroCollisionCertificate SignedOccurrenceSlidingDetector
open DyadicAnchoredSinePairs DyadicPrimeGapZeroMode GLSSHorizontalThirdMoment

/-- A copy contributes its centered horizontal pole. On a single ordinate
this is the actual zero translated by the center of the circle. -/
def pole {T : ℝ} (c : Copies T) : ℂ := ((c.1.1.re - 1 / 2 : ℝ) : ℂ)

private theorem norm_pole {T : ℝ} (c : Copies T) : ‖pole c‖ = copyDisplacement T c := by
  rw [pole, Complex.norm_real, Real.norm_eq_abs, copyDisplacement]

/-- Contour integral of the sum of the principal parts of the selected copies. -/
def horizontalCircle {T : ℝ} (s : Finset (Copies T)) (r : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (∮ z in C(0, r), ∑ c ∈ s, (z - pole c)⁻¹)

theorem horizontalCircle_eq_count {T r : ℝ} (s : Finset (Copies T))
    (hr : 0 < r) (hreg : ∀ c ∈ s, copyDisplacement T c ≠ r) :
    horizontalCircle s r = ∑ c ∈ s, if copyDisplacement T c < r then (1 : ℂ) else 0 := by
  classical
  have ha (c) (hc : c ∈ s) : ‖pole c‖ ≠ r := by simpa only [norm_pole] using hreg c hc
  have hi (c) (hc : c ∈ s) : CircleIntegrable (fun z : ℂ => (z - pole c)⁻¹) 0 r :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by
      simpa [Metric.mem_sphere, abs_of_pos hr] using ha c hc))
  rw [horizontalCircle, circleIntegral.integral_fun_sum hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [oneRootIntegral hr (ha c hc), norm_pole]
  split_ifs
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  · exact mul_zero _

/-- The inner circle eventually counts exactly the critical-line copies in
any finite selection. The admissible radius depends on the selection. -/
theorem eventually_horizontalCircle {T : ℝ} (s : Finset (Copies T)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), horizontalCircle s r =
      ∑ c ∈ s, if c.1.1.re = 1 / 2 then (1 : ℂ) else 0 := by
  classical
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : Copies T,
      copyDisplacement T c ≠ r ∧ (copyDisplacement T c < r ↔ c.1.1.re = 1 / 2) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hc : c.1.1.re = 1 / 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hp : 0 < r := hr
      simp [copyDisplacement, hc, hp, hp.ne]
    · have hp : 0 < copyDisplacement T c := abs_pos.mpr (sub_ne_zero.mpr hc)
      have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < copyDisplacement T c :=
        nhdsWithin_le_nhds (Iio_mem_nhds hp)
      exact he.mono fun r hr => ⟨hr.ne', iff_of_false (not_lt_of_ge hr.le) hc⟩
  filter_upwards [self_mem_nhdsWithin, hall] with r hr hall
  rw [horizontalCircle_eq_count s hr (fun c _ => (hall c).1)]
  exact Finset.sum_congr rfl fun c _ => if_congr (hall c).2 rfl rfl

/-- All copies on one ordinate, including repeated copies of a single root. -/
noncomputable def fiberCopies (t : ℝ) : Finset (Copies t) := by
  classical
  exact Finset.univ.filter (fun c => copyOrdinate t c = t)

/-- The pole displacement on a fiber is the original complex zero minus the circle center. -/
theorem pole_eq_zero_sub_center {t : ℝ} {c : Copies t} (hc : c ∈ fiberCopies t) :
    pole c = c.1.1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  have him : c.1.1.im = t := (Finset.mem_filter.mp hc).2
  apply Complex.ext <;> simp [pole, him]

/-- Integrating at a tied height recovers its critical-line order exactly. -/
theorem tieCircle_eq_criticalOrder (t : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), horizontalCircle (fiberCopies t) r =
      ∑ c ∈ fiberCopies t, if c.1.1.re = 1 / 2 then (1 : ℂ) else 0 :=
  eventually_horizontalCircle (fiberCopies t)

/-- Sum of the local pole integrals over the whole finite prefix. -/
theorem eventually_prefixCircle (T : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (horizontalCircle (Finset.univ : Finset (Copies T)) r).re =
      (N0 0 T : ℝ) := by
  filter_upwards [eventually_horizontalCircle (Finset.univ : Finset (Copies T))] with r hr
  rw [hr, Complex.re_sum, onLineCount_eq_realSum, realSum_eq_copies]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> rfl

/-- Count the strict exterior directly with the published, error-inclusive signed upper. -/
theorem exterior_charge_le_prescribed_upper {A T δ : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hAT : A ≤ T) (hT : 2 ≤ T)
    (hreg : ∀ s, IsNontrivialZero s → s.im ≠ T) (hδ : 0 ≤ δ) :
    δ ^ 2 * strictTail T δ / 4 ≤
      truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T) := by
  have h : δ ^ 2 * strictTail T δ ≤ horizontalEnergy T := by
    rw [strictTail_eq_realSum, horizontalEnergy]
    unfold realSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    dsimp only
    split_ifs with hd
    · have hsq := sq_le_sq' (by linarith [abs_nonneg (ρ.re - 1 / 2)]) hd.le
      rw [sq_abs] at hsq
      rw [mul_one, mul_comm (δ ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (zeroMult ρ))
    · simp only [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)).trans
    (MarkedZetaZeros.horizontalEnergy_div_four_le_prescribed_upper hA hb hAT hT hreg)

/-- HMH gives density one for the inner contour census, with multiplicities. -/
theorem innerCircle_density_of_hmh
    (hm : (fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ =>
      limUnder (𝓝[>] (0 : ℝ))
        (fun r => (horizontalCircle (Finset.univ : Finset (Copies T)) r).re) /
      (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have he (T : ℝ) :
      limUnder (𝓝[>] (0 : ℝ)) (fun r => (horizontalCircle (Finset.univ : Finset (Copies T)) r).re) =
        (N0 0 T : ℝ) :=
    (tendsto_const_nhds.congr' ((eventually_prefixCircle T).mono fun _ h => h.symm)).limUnder_eq
  simpa only [he] using criticalDensity_of_uniformRadialBound
    (uniformRadialBound_of_horizontalMultiplicity hm)

/-- Fujii and vanishing retained stop loss in a Selberg moving band imply the
density-one limit of the actual inner contour census. -/
theorem innerCircle_density_of_selberg_stopLoss {A a : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hF : FujiiThirdMomentAt 2)
    (ha : 0 < a) (hD : UniformSelbergDensity a) (δ w : ℝ → ℝ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ∈ Icc (0 : ℝ) (1 / 2))
    (hδlog : Tendsto (fun T => Real.log T * δ T) atTop atTop)
    (hw : ∀ᶠ T : ℝ in atTop, 0 < w T)
    (hc : Tendsto (fun T => restrictedCoverageLoss A T (2 * T) (w T)
      (Finset.univ.filter fun i => δ (2 * T) < copyDisplacement (2 * T) i) /
        mass (block T)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ =>
      limUnder (𝓝[>] (0 : ℝ))
        (fun r => (horizontalCircle (Finset.univ : Finset (Copies T)) r).re) /
      (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  innerCircle_density_of_hmh (hmh_and_density_of_fujii_coverage hA hb hF w hw
    ((selberg_restrictedCoverageLoss_tendsto_iff hA hb ha hD δ w hδ hδlog hw).mpr hc)).1

/-- Selberg removes the exterior for any admissible moving band. The exact
remaining density condition counts the punctured interior, including its outer boundary. -/
theorem criticalDensity_iff_nearOffLine_selberg {a : ℝ} (ha : 0 < a)
    (hD : UniformSelbergDensity a) (δ : ℝ → ℝ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ∈ Icc (0 : ℝ) (1 / 2))
    (hδlog : Tendsto (fun T => Real.log T * δ T) atTop atTop) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T => nearOffLineCount T (δ T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hfar := selberg_exterior_ratio_tendsto ha hD δ hδ hδlog
  have hpart : ∀ᶠ T : ℝ in atTop,
      (N0 0 T : ℝ) / (Ncount 0 T : ℝ) + nearOffLineCount T (δ T) / (Ncount 0 T : ℝ) +
        strictTail T (δ T) / (Ncount 0 T : ℝ) = 1 := by
    filter_upwards [eventually_count_pos, hδ] with T hN hd
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [← add_div, ← add_div, div_eq_iff hn, one_mul]
    linarith only [nearOffLineCount_add_tail T (δ T) hd.1, strictTail_zero_add_onLineCount T]
  constructor
  · intro h
    have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub hfar
    rw [sub_self, sub_zero] at hs
    apply hs.congr'
    filter_upwards [hpart] with T ht
    linarith only [ht]
  · intro h
    have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub hfar
    simp only [sub_zero] at hs
    apply hs.congr'
    filter_upwards [hpart] with T ht
    linarith only [ht]

open PrimePhasePassage.SharedArray

/-- Horizontal exterior edits of the occurrence scores are bounded by the
strict tail at every threshold. This includes the zero strike. -/
theorem cdf_edit_le_exterior (T δ s : ℝ) (f g : Copies T → ℝ)
    (he : ∀ c, copyDisplacement T c ≤ δ → f c = g c) :
    |copyCDF T f s - copyCDF T g s| ≤ strictTail T δ / (Ncount 0 T : ℝ) := by
  classical
  let E := Finset.univ.filter (fun c : Copies T => δ < copyDisplacement T c)
  have hc : strictTail T δ = (E.card : ℝ) := by
    unfold strictTail FiniteStrictTail.tail
    rw [← Finset.sum_filter]
    simp [E]
  rw [hc]
  apply copyCDF_edit_bound
  intro c h
  apply he c
  simpa [E] using h

/-- The aggregate signed upper controls the empirical CDF perturbation at
each positive horizontal strike and regular height. -/
theorem cdf_edit_le_prescribed_upper {A T δ : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hAT : A ≤ T) (hT : 2 ≤ T)
    (hreg : ∀ s, IsNontrivialZero s → s.im ≠ T) (hδ : 0 < δ)
    (hN : 0 < Ncount 0 T) (s : ℝ) (f g : Copies T → ℝ)
    (he : ∀ c, copyDisplacement T c ≤ δ → f c = g c) :
    |copyCDF T f s - copyCDF T g s| ≤
      4 * (truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T)) / (δ ^ 2 * (Ncount 0 T : ℝ)) := by
  refine (cdf_edit_le_exterior T δ s f g he).trans ?_
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) hn)).mpr
  rw [show strictTail T δ / (Ncount 0 T : ℝ) * (δ ^ 2 * (Ncount 0 T : ℝ)) =
       δ ^ 2 * strictTail T δ by field_simp]
  linarith only [exterior_charge_le_prescribed_upper hA hb hAT hT hreg hδ.le]

/-- Empirical CDF for the critical-line occurrences with their own normalizer. -/
def lineCDF (T s : ℝ) (f : Copies T → ℝ) : ℝ :=
  (∑ c : Copies T, if c.1.1.re = 1 / 2 ∧ f c ≤ s then (1 : ℝ) else 0) / (N0 0 T : ℝ)

/-- At density one, any occurrence CDF limit transfers to the
critical-line sample with its own count as denominator. -/
theorem lineCDF_tendsto_of_density (f : (T : ℝ) → Copies T → ℝ) (s L : ℝ)
    (hline : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1))
    (hL : Tendsto (fun T => copyCDF T (f T) s) atTop (𝓝 L)) :
    Tendsto (fun T => lineCDF T s (f T)) atTop (𝓝 L) := by
  let g (T : ℝ) (c : Copies T) := if c.1.1.re = 1 / 2 then f T c else s + 1
  have htail : Tendsto (fun T => strictTail T 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hline
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T hn
    have hp : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    change 1 - (N0 0 T : ℝ) / (Ncount 0 T : ℝ) = strictTail T 0 / (Ncount 0 T : ℝ)
    rw [← div_self hp, ← sub_div]
    congr 1
    linarith only [strictTail_zero_add_onLineCount T]
  have hd : Tendsto (fun T => copyCDF T (f T) s - copyCDF T (g T) s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun T => norm_nonneg _) _ htail
    intro T
    rw [Real.norm_eq_abs]
    apply cdf_edit_le_exterior T 0
    intro c hc
    have he : c.1.1.re = 1 / 2 := sub_eq_zero.mp (abs_nonpos_iff.mp hc)
    simp [g, he]
  have hg : Tendsto (fun T => copyCDF T (g T) s) atTop (𝓝 L) := by
    have h := hL.sub hd
    simpa using h
  have h := hg.div hline (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hn
  have hp : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  change copyCDF T (g T) s / ((N0 0 T : ℝ) / (Ncount 0 T : ℝ)) = lineCDF T s (f T)
  unfold copyCDF lineCDF
  have hcancel (x y : ℝ) : x / (Ncount 0 T : ℝ) / (y / (Ncount 0 T : ℝ)) = x / y := by
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hp, hy]
  rw [hcancel]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.1.1.re = 1 / 2
  · simp [g, hc]
  · have hncond : ¬ (c.1.1.re = 1 / 2 ∧ f T c ≤ s) := fun h => hc h.1
    have hgt : ¬ s + 1 ≤ s := by linarith
    simp only [g, if_neg hc, if_neg hgt, if_neg hncond]

/-- The revised paper's arithmetic passage CDF on critical-line labels, under
HMH and its stated full-occurrence Airy limit. -/
theorem linePassageCDF_of_hmh (s : ℝ)
    (hm : (fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ)))
    (hTW : Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (GUEHermite.SoftEdge.airyFredholm s))) :
    Tendsto (fun T => lineCDF T s (fun c => originScore T c.1.1.im)) atTop
      (𝓝 (GUEHermite.SoftEdge.airyFredholm s)) :=
  lineCDF_tendsto_of_density _ _ _
    (criticalDensity_of_uniformRadialBound (uniformRadialBound_of_horizontalMultiplicity hm)) hTW

#print axioms criticalDensity_iff_nearOffLine_selberg
#print axioms cdf_edit_le_prescribed_upper
#print axioms linePassageCDF_of_hmh
#print axioms tieCircle_eq_criticalOrder
#print axioms exterior_charge_le_prescribed_upper
#print axioms innerCircle_density_of_selberg_stopLoss

end RiemannResearch.Analysis.TieContourCriticalDensity
