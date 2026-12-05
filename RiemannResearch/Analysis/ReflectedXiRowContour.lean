import RiemannResearch.Analysis.RegularReflectedRowContour
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree

/-!
# The two surviving sides of the reflected ξ contour

Take the entire Riemann ξ function and the average K of the centered
cosh weights on the middle third of one prime row. At any nonnegative
regular upper height H, the real weighted residue sum equals the
right vertical real integral minus the upper half-horizontal imaginary
integral, divided by π. We integrate round [−1,2] × [0,H]. Absence
of real zeros handles the bottom edge, and the functional equation and
conjugation fold the edges. Analytic multiplicities are preserved.
A cofinal upper bound at one fixed regular height characterizes
criticality throughout that prefix. Successful bounds at unbounded
regular rational heights characterize RH. The upper bounds remain open.

The horizontal substitution and vertical reflection below adapt the
unweighted proof in Zeta23.RvM.Fold, vendored from anthropics/formal-math
(Apache-2.0). The weighted argument principle is
Zeta23.Analytic.rectangleIntegral'_mul_logDeriv.
-/

noncomputable section
open Complex MeasureTheory Set intervalIntegral Zeta23
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate
open Zeta23.XiPrime (xi xi_analyticAt)
open Zeta23.XiPrime.ZeroFree
  (xi_eq_zero_iff analyticOrderNatAt_xi logDeriv_xi_one_sub logDeriv_xi_conj)

private theorem xi_regular_zero : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ 0 := by
  intro ρ hρ he
  have h := ActualZeroReciprocalConstant.twenty_lt_ordinate_sq ⟨ρ,hρ⟩
  change 20 < ρ.im ^ 2 at h
  norm_num [he] at h

/-- The weighted argument principle for the entire ξ on the upper rectangle. -/
theorem weightedXiRectangle_eq_sum {H : ℝ} (hH : 0 ≤ H)
    (hreg : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ H)
    (K : ℂ → ℂ) (hK : Differentiable ℂ K) :
    RectangleIntegral' (fun s => K s * logDeriv xi s) (-1) (2 + H * I) =
      ActualZeroOrdinate.sum H K := by
  classical
  let z : ℂ := -1
  let w : ℂ := 2 + H * I
  have hzre : z.re = -1 := by simp [z]
  have hzim : z.im = 0 := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = H := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact hH
  have hmem (s : ℂ) : s ∈ Rectangle z w ↔
      (-1 ≤ s.re ∧ s.re ≤ 2) ∧ (0 ≤ s.im ∧ s.im ≤ H) := by
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (-1:ℝ) ≤ 2 by norm_num), uIcc_of_le hH, mem_Icc]
  have hZ : ∀ s ∈ Rectangle z w, xi s = 0 ↔ s ∈ ActualZeroOrdinate.cutoff H := by
    intro s hs
    rw [xi_eq_zero_iff, mem_cutoff]
    obtain ⟨_, hi, hi'⟩ := (hmem s).mp hs
    exact ⟨fun h => ⟨h,lt_of_le_of_ne hi (xi_regular_zero s h).symm,hi'⟩, fun h => h.1⟩
  have hZsub : (ActualZeroOrdinate.cutoff H : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    obtain ⟨⟨_,hr,hr'⟩,hi,hi'⟩ := mem_cutoff.mp hs
    exact (hmem s).mpr ⟨⟨by linarith,by linarith⟩,hi.le,hi'⟩
  have hborder : ∀ s ∈ RectangleBorder z w, xi s ≠ 0 := by
    intro s hs hh
    have hnz := (xi_eq_zero_iff s).mp hh
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
    · exact xi_regular_zero s hnz h
    · linarith [hnz.2.1]
    · exact hreg s hnz h
    · linarith [hnz.2.2]
  have hf : AnalyticOnNhd ℂ xi (Rectangle z w) := fun s _ => xi_analyticAt s
  have hg : AnalyticOnNhd ℂ K (Rectangle z w) := fun s _ => hK.analyticAt s
  refine (Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hf hg hborder
    (ActualZeroOrdinate.cutoff H) hZ hZsub).trans ?_
  exact Finset.sum_congr rfl (fun s hs => by rw [analyticOrderNatAt_xi (mem_cutoff.mp hs).1])

private theorem xi_horizontal_fold (F : ℂ → ℂ)
    (hf : ∀ s : ℂ, F (1 - conj s) = -conj (F s)) (T : ℝ)
    (hc : Continuous (fun σ : ℝ => F (σ + T * I))) :
    ∫ σ in (-1 : ℝ)..2, F (σ + T * I) =
      2 * I * ((∫ σ in (1 / 2 : ℝ)..2, F (σ + T * I)).im : ℂ) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) (1 / 2))
    (hc.intervalIntegrable (μ := volume) (1 / 2) 2)
  rw [← hsplit]
  set A := ∫ σ in (1 / 2 : ℝ)..2, F (σ + T * I) with hA
  have hleft : ∫ σ in (-1 : ℝ)..(1 / 2), F (σ + T * I) = -conj A := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => F (x + T * I))
      (a := (1 / 2 : ℝ)) (b := 2) (1 : ℝ)
    norm_num at hsub
    rw [← hsub, hA, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have e : (1 : ℂ) - conj (x + T * I) = 1 - (x : ℂ) + T * I := by
      simp [Complex.ext_iff]
    simpa only [e] using hf (x + T * I)
  rw [hleft, neg_add_eq_sub, Complex.sub_conj]
  push_cast
  ring

private theorem xi_vertical_fold (F : ℂ → ℂ)
    (hf : ∀ s : ℂ, F (1 - conj s) = -conj (F s)) (H : ℝ) :
    ∫ t in (0:ℝ)..H, F (-1 + t * I) = -conj (∫ t in (0:ℝ)..H, F (2 + t * I)) := by
  rw [← intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  have e : (1 : ℂ) - conj (2 + t * I) = -1 + t * I := by
    simp [Complex.ext_iff]; norm_num
  simpa only [e] using hf (2 + t * I)

/-- The right side and upper half-side, with the contour signs. -/
def twoEdgeReading (F : ℂ → ℂ) (H : ℝ) : ℝ :=
  ((∫ t in (0:ℝ)..H, (F (2 + t * I)).re) -
    (∫ σ in (1/2:ℝ)..2, (F (σ + H * I)).im)) / Real.pi

private theorem twoEdgeReading_eq_rectangle (F : ℂ → ℂ)
    (hf : ∀ s : ℂ, F (1 - conj s) = -conj (F s))
    (hr : ∀ s : ℂ, F (conj s) = conj (F s)) (H : ℝ)
    (h0 : Continuous (fun σ : ℝ => F (σ + (0:ℝ) * I)))
    (hH : Continuous (fun σ : ℝ => F (σ + H * I)))
    (hv : Continuous (fun t : ℝ => F (2 + t * I))) :
    (twoEdgeReading F H : ℂ) = RectangleIntegral' F (-1) (2 + H * I) := by
  have him (x : ℝ) : (F (x:ℂ)).im = 0 := by
    have h := congrArg Complex.im (hr (x:ℂ))
    simp only [Complex.conj_ofReal, Complex.conj_im] at h
    linarith
  have hz : (∫ σ in (1/2:ℝ)..2, F (σ + (0:ℝ) * I)).im = 0 := by
    have h := Complex.imCLM.intervalIntegral_comp_comm
      (h0.intervalIntegrable (μ := volume) (1/2) 2)
    change (∫ σ in (1/2:ℝ)..2, (F (σ + (0:ℝ) * I)).im) = _ at h
    exact h.symm.trans (by simp [him])
  have ht : (∫ σ in (1/2:ℝ)..2, (F (σ + H * I)).im) =
      (∫ σ in (1/2:ℝ)..2, F (σ + H * I)).im :=
    Complex.imCLM.intervalIntegral_comp_comm (hH.intervalIntegrable _ _)
  have hv' : (∫ t in (0:ℝ)..H, (F (2 + t * I)).re) =
      (∫ t in (0:ℝ)..H, F (2 + t * I)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hv.intervalIntegrable _ _)
  have he : RectangleIntegral F (-1) (2 + H * I) =
      2 * I * (((∫ t in (0:ℝ)..H, F (2 + t * I)).re : ℂ) -
        ((∫ σ in (1/2:ℝ)..2, F (σ + H * I)).im : ℂ)) := by
    simp only [RectangleIntegral,HIntegral,VIntegral,
      show (-1:ℂ).re = -1 by simp, show (-1:ℂ).im = 0 by simp,
      show (2 + H * I : ℂ).re = 2 by simp, show (2 + H * I : ℂ).im = H by simp,
      smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat]
    rw [xi_horizontal_fold F hf 0 h0, hz, xi_horizontal_fold F hf H hH,
      xi_vertical_fold F hf H]
    generalize (∫ t in (0:ℝ)..H, F (2 + t * I)) = B
    have heq : conj B = (2 * B.re : ℝ) - B := by
      rw [← Complex.add_conj]
      ring
    rw [heq]
    push_cast
    ring
  unfold twoEdgeReading
  rw [ht, hv']
  change _ = (1 / (2 * Real.pi * I)) • RectangleIntegral _ _ _
  rw [he,smul_eq_mul]
  generalize (∫ t in (0:ℝ)..H, F (2 + t * I)) = B
  generalize (∫ σ in (1/2:ℝ)..2, F (σ + H * I)) = A
  push_cast
  field_simp

/-- Weighted ξ fold for any entire weight symmetric under conjugation and s ↦ 1 − s. -/
theorem twoEdgeXi_eq_realSum {H : ℝ} (hH : 0 ≤ H)
    (hreg : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ H)
    (K : ℂ → ℂ) (hK : Differentiable ℂ K)
    (he : ∀ s, K (1 - s) = K s) (hc : ∀ s, K (conj s) = conj (K s)) :
    twoEdgeReading (fun s => K s * logDeriv xi s) H =
      realSum H (fun s => (K s).re) := by
  let F : ℂ → ℂ := fun s => K s * logDeriv xi s
  have hf (s : ℂ) : F (1 - conj s) = -conj (F s) := by
    simp only [F,he,hc,logDeriv_xi_one_sub,logDeriv_xi_conj,map_mul,mul_neg]
  have hr (s : ℂ) : F (conj s) = conj (F s) := by
    simp only [F,hc,logDeriv_xi_conj,map_mul]
  have hcont (s : ℂ) (hs : ¬ IsNontrivialZero s) : ContinuousAt F s := by
    have h := xi_analyticAt s
    exact (hK s).continuousAt.mul (h.deriv.continuousAt.div h.continuousAt
      (fun hh => hs ((xi_eq_zero_iff s).mp hh)))
  have hh (T : ℝ) (hT : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ T) :
      Continuous (fun σ : ℝ => F (σ + T * I)) := by
    refine continuous_iff_continuousAt.mpr fun σ => ?_
    exact ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + T * I)
      (hcont (σ + T * I) (fun hs => hT _ hs (by simp))) (by fun_prop)
  have hv : Continuous (fun t : ℝ => F (2 + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (f := fun x : ℝ => 2 + x * I)
      (hcont (2 + t * I) (fun hs => by have h := hs.2.2; norm_num at h)) (by fun_prop)
  have h := (twoEdgeReading_eq_rectangle F hf hr H (hh 0 xi_regular_zero) (hh H hreg) hv).trans
    (weightedXiRectangle_eq_sum hH hreg K hK)
  simpa [F,realSum,ActualZeroOrdinate.sum,Complex.re_sum,Complex.mul_re] using congrArg Complex.re h

/-- The centered entire cosh kernel averaged over the m central primes. -/
def xiRowKernel (m j : ℕ) (s : ℂ) : ℂ :=
  (∑ r ∈ Finset.range m, Complex.cosh ((s - 1/2) * (logCell m j (m+r) : ℂ))) / (m : ℂ)

theorem xiRowKernel_differentiable (m j : ℕ) : Differentiable ℂ (xiRowKernel m j) := by
  unfold xiRowKernel Complex.cosh
  fun_prop

theorem xiRowKernel_even (m j : ℕ) (s : ℂ) : xiRowKernel m j (1 - s) = xiRowKernel m j s := by
  simp only [xiRowKernel,show 1 - s - 1/2 = -(s - 1/2) by ring,neg_mul,Complex.cosh_neg]

theorem xiRowKernel_conj (m j : ℕ) (s : ℂ) :
    xiRowKernel m j (conj s) = conj (xiRowKernel m j s) := by
  simp only [xiRowKernel,map_div₀,map_natCast,map_sum,← Complex.cosh_conj,map_mul,map_sub,
    map_one,map_ofNat,Complex.conj_ofReal]

private theorem re_cosh_complex (z : ℂ) : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [Complex.cosh,Real.cosh_eq]
  simp [Complex.exp_re]
  ring

theorem xiRowKernel_re (m j : ℕ) (s : ℂ) : (xiRowKernel m j s).re = reflectedCentralMean m j s := by
  unfold xiRowKernel reflectedCentralMean
  rw [show (m:ℂ) = ((m:ℝ):ℂ) by norm_cast,Complex.div_ofReal_re,Complex.re_sum]
  apply congrArg (fun x : ℝ => x / m)
  apply Finset.sum_congr rfl
  intro r _
  simp [re_cosh_complex,reflectedCentralCell,Complex.mul_re,Complex.mul_im]

def reflectedXiRowContour (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  twoEdgeReading (fun s => xiRowKernel (n^3) j s * logDeriv xi s) H

/-- Exact two-edge formula at every nonnegative regular height. -/
theorem reflectedXiRowContour_eq_trace {H : ℝ} (hH : 0 ≤ H)
    (hreg : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ H) (n : ℕ) (j : Fin n) :
    reflectedXiRowContour H n j = reflectedPrimeRowTrace H n j := by
  have hd := xiRowKernel_differentiable (n^3) j
  unfold reflectedXiRowContour reflectedPrimeRowTrace
  rw [twoEdgeXi_eq_realSum hH hreg _ hd (xiRowKernel_even _ _) (xiRowKernel_conj _ _)]
  simp only [xiRowKernel_re]

theorem fixedReflectedXiRowContour_iff_critical {H : ℝ} (hH : 0 ≤ H)
    (hreg : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ H) :
    FixedCofinalRowBound (reflectedXiRowContour H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  unfold FixedCofinalRowBound
  simp_rw [reflectedXiRowContour_eq_trace hH hreg]
  exact fixedReflectedRowTraceBound_iff_critical H

theorem unboundedRegularRationalXiRowContours_iff_RH :
    (∀ H : ℝ, ∃ q : ℚ, H ≤ (q:ℝ) ∧ RegularRowHeight (q:ℝ) ∧
      FixedCofinalRowBound (reflectedXiRowContour (q:ℝ))) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply unboundedCriticalPrefixes_iff_RH.mp
    intro H
    obtain ⟨q,hq,hreg,hbound⟩ := h H
    exact ⟨q,hq,(fixedReflectedXiRowContour_iff_critical
      (zero_le_one.trans hreg.1) hreg.2).mp hbound⟩
  · intro hrh H
    obtain ⟨q,hq,hreg,hbound⟩ := unboundedRegularRationalRowRectangles_iff_RH.mpr hrh H
    refine ⟨q,hq,hreg,(fixedReflectedXiRowContour_iff_critical
      (zero_le_one.trans hreg.1) hreg.2).mpr ?_⟩
    exact (regularPrimeRowRectangleBound_iff_critical hreg).mp hbound

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.unboundedRegularRationalXiRowContours_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unboundedRegularRationalXiRowContours_iff_RH
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
