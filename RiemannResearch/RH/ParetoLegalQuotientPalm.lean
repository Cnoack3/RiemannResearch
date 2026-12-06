import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import RiemannResearch.RH.ParetoLCMTargetProbe
import RiemannResearch.RH.ResidueGramDigamma
import RiemannResearch.RH.ParetoResidueMoments
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthogonal compression of the full-divisor Mellin diagonal
The angular Mellin feature is evaluated in the finite weighted class quotient.
The multiples coordinate of every legal packet is zero.  Comparison is with
the unconditioned class diagonal. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

theorem quotientEval_norm_sq_of_trial {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) : ‖quotientEval N f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hp := quotient_error_norm_sq hf
  have hm := quotient_error_norm_sq ((trialSpace (N + 1)).neg_mem hf)
  rw [map_neg, sub_neg_eq_add, sub_neg_eq_add] at hm
  rw [norm_sub_sq_real, norm_sub_sq_real] at hp
  rw [norm_add_sq_real, norm_add_sq_real] at hm
  linarith only [hp, hm, quotientTarget_norm_sq N, hilbertOne_norm_sq]

/-- Complete physical norm at any multiple period, as a finite sum of class
weights (each class weight includes all progression tails). -/
theorem actualPrimeGenerator_norm_sq_classes (N d : ℕ) (hd : 0 < d) (hdiv : d ∣ N + 1) :
    ‖actualPrimeGenerator d‖ ^ 2 =
      ∑ r : Fin (N + 1), classWeight N r *
        (RiemannResearch.RH.ArithmeticCumulative.residueFraction d (r.val + 1)) ^ 2 := by
  have hf : actualPrimeGenerator d ∈ trialSpace (N + 1) := by
    rw [actualPrimeGenerator_eq_normalizedResidue d hd]
    exact atom_mem_trial (N + 1) d (Nat.succ_pos N) hd hdiv
  rw [← quotientEval_norm_sq_of_trial hf, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro r _
  change (Real.sqrt (classWeight N r) *
    hilbertSequence (actualPrimeGenerator d) (r.val + 1)) ^ 2 = _
  rw [actualPrimeGenerator_sequence, mul_pow, Real.sq_sqrt (classWeight_pos N r).le]

/-- In the first prime stage the physical normalizer is explicit. -/
theorem actualPrimeGenerator_norm_sq_two :
    ‖actualPrimeGenerator 2‖ ^ 2 = Real.log 2 / 4 := by
  rw [actualPrimeGenerator_eq_normalizedResidue 2 (by norm_num), ← real_inner_self_eq_norm_sq,
    normalizedResidueHilbert_inner, paretoInner_residue_two]
  norm_num

/-- Exact finite digamma computation of the squared normalizer. -/
theorem actualPrimeGenerator_norm_sq_digamma (d : ℕ) (hd : 0 < d) :
    ‖actualPrimeGenerator d‖ ^ 2 =
      1 / ((d : ℝ) * d * d) * ∑ r : Fin d,
        (((r.val + 1) % d : ℕ) : ℝ) ^ 2 *
          ((Complex.digamma ((((r.val + 2 : ℕ) : ℝ) / d : ℝ) : ℂ)).re -
           (Complex.digamma ((((r.val + 1 : ℕ) : ℝ) / d : ℝ) : ℂ)).re) := by
  rw [actualPrimeGenerator_eq_normalizedResidue d hd, ← real_inner_self_eq_norm_sq]
  let value (m : ℕ) : ℝ :=
    1 / ((d : ℝ) * d * m) * ∑ r : Fin m,
      (((r.val + 1) % d : ℕ) : ℝ) * (((r.val + 1) % d : ℕ) : ℝ) *
        ((Complex.digamma ((((r.val + 2 : ℕ) : ℝ) / m : ℝ) : ℂ)).re -
         (Complex.digamma ((((r.val + 1 : ℕ) : ℝ) / m : ℝ) : ℂ)).re)
  have h : inner ℝ (normalizedResidueHilbert d hd) (normalizedResidueHilbert d hd) =
      value (Nat.lcm d d) := normalizedResidueHilbert_inner_digamma d d hd hd
  rw [Nat.lcm_self] at h
  simpa only [value, sq] using h

/-- The Mellin value of every full-divisor packet in its physical weighted coordinates. -/
theorem legalMellin_eq_quotientFeature {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) (t : ℝ) :
    paretoMellin f (criticalPoint t) =
      ∑ r : Fin N, classFrequencyFeature N r t *
        ((quotientEval N f r.castSucc : ℝ) : ℂ) := by
  have hper (r : Fin (N + 1)) (k : ℕ) :
      hilbertSequence f (r.val + (N + 1) * k + 1) = hilbertSequence f (r.val + 1) := by
    rw [← trial_sequence_mod hf (r.val + (N + 1) * k + 1), ← trial_sequence_mod hf (r.val + 1)]
    congr 1
    rw [show r.val + (N + 1) * k + 1 = (r.val + 1) + (N + 1) * k by omega]
    simp
  let B := ∑ r : Fin (N + 1), |hilbertSequence f r.val|
  have hB (n : ℕ) : |hilbertSequence f n| ≤ B := by
    rw [← trial_sequence_mod hf n]
    let r : Fin (N + 1) := ⟨n % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    exact Finset.single_le_sum (f := fun i : Fin (N + 1) => |hilbertSequence f i.val|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ r)
  have hz : hilbertSequence f (N + 1) = 0 := by
    rw [← trial_sequence_mod hf (N + 1), Nat.mod_self, hilbertSequence_zero]
  rw [paretoMellin_eq_classFeatures_add_multiples N f hper hB t, hz]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  change _ = _ * (((Real.sqrt (classWeight N r.castSucc) * hilbertSequence f (r.val + 1) : ℝ) : ℂ))
  rw [Complex.ofReal_mul]

/-- Pad the real or imaginary part of a feature by zero on the multiples class. -/
def paddedFeaturePart {N : ℕ} (a : Fin N → ℂ) (h : ℂ → ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (Fin.snoc (fun i => h (a i)) 0)

theorem paddedFeaturePart_norm_sq {N : ℕ} (a : Fin N → ℂ) (h : ℂ → ℝ) :
    ‖paddedFeaturePart a h‖ ^ 2 = ∑ i : Fin N, h (a i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [paddedFeaturePart]

/-- Angular Mellin diagonal of the orthogonal projection onto the legal quotient.
It uses the zeta Mellin evaluations above, whose real and imaginary parts have these
two Riesz vectors. -/
def legalQuotientDiagonal (N : ℕ) (c x : ℝ) : ℝ :=
  let L := Real.log ((N : ℝ)+1)
  let a := fun r : Fin N => classFrequencyFeature N r (c + 2 * Real.pi * x / L)
  let V := quotientLegalSpace N
  (‖V.starProjection (paddedFeaturePart a Complex.re)‖ ^ 2 +
    ‖V.starProjection (paddedFeaturePart a Complex.im)‖ ^ 2) / L

theorem legalQuotientDiagonal_nonneg (N : ℕ) (c x : ℝ) : 0 ≤ legalQuotientDiagonal N c x := by
  have hL : 0 ≤ Real.log ((N : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hL

theorem legalQuotientDiagonal_le_ordinary (N : ℕ) (c x : ℝ) :
    legalQuotientDiagonal N c x ≤ (unfoldedResidueKernel N c x x).re := by
  let L := Real.log ((N : ℝ)+1)
  let t := c + 2 * Real.pi * x / L
  let a := fun r : Fin N => classFrequencyFeature N r t
  let V := quotientLegalSpace N
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hc (h : ℂ → ℝ) : ‖V.starProjection (paddedFeaturePart a h)‖ ^ 2 ≤
      ‖paddedFeaturePart a h‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le _) _
  have hsum : ‖paddedFeaturePart a Complex.re‖ ^ 2 + ‖paddedFeaturePart a Complex.im‖ ^ 2 =
      ∑ r : Fin N, ‖a r‖ ^ 2 := by
    rw [paddedFeaturePart_norm_sq, paddedFeaturePart_norm_sq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdiag : (unfoldedResidueKernel N c x x).re = (∑ r : Fin N, ‖a r‖ ^ 2) / L := by
    change (phaseStrippedCross t t N).re = _
    rw [phaseStrippedCross_eq_classFrequencyKernel_div]
    have hfk : classFrequencyKernel N t t = ((∑ r : Fin N, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [classFrequencyKernel, a, Complex.ofReal_sum, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hfk]
    change (((∑ r : Fin N, ‖a r‖ ^ 2 : ℝ) : ℂ) / (L : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hdiag, ← hsum]
  exact div_le_div_of_nonneg_right (add_le_add (hc Complex.re) (hc Complex.im)) hL

theorem inner_paddedFeaturePart {N : ℕ} (a : Fin N → ℂ) (h : ℂ → ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    inner ℝ (paddedFeaturePart a h) v = ∑ i : Fin N, h (a i) * v i.castSucc := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [Fin.sum_univ_castSucc]
  simp [paddedFeaturePart, mul_comm]

/-- The projected source vectors represent both components of the actual
angular Mellin evaluation on every legal vector. -/
theorem legalMellin_components {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) (t : ℝ) :
    (paretoMellin f (criticalPoint t)).re =
      inner ℝ (paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.re)
        (quotientEval N f) ∧
    (paretoMellin f (criticalPoint t)).im =
      inner ℝ (paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.im)
        (quotientEval N f) := by
  rw [legalMellin_eq_quotientFeature hf t, inner_paddedFeaturePart, inner_paddedFeaturePart]
  simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]

/-- At every positive period these are the same physical legal subspace, including
all composite conductors and prime powers. -/
theorem fullDivisorParetoStage_eq_trialSpace (L : ℕ+) :
    RiemannResearch.RH.QFullDivisorProjection.paretoStage L = trialSpace (L : ℕ) := by
  rw [RiemannResearch.RH.QFullDivisorProjection.paretoStage,
    RiemannResearch.RH.QSquarefreeLatticePackets.divisorStage, Submodule.map_span, trialSpace]
  congr 1
  ext y
  constructor
  · rintro ⟨v, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, L.ne_zero⟩⟩, ?_⟩
    exact (actualPrimeGenerator_eq_normalizedResidue d (Nat.pos_of_dvd_of_pos hd L.pos)).symm
  · rintro ⟨d, rfl⟩
    refine ⟨RiemannResearch.RH.ZetaTwoHilbert.qResidue d.val,
      ⟨d.val, Nat.dvd_of_mem_divisors d.property, rfl⟩, ?_⟩
    exact actualPrimeGenerator_eq_normalizedResidue d.val (Nat.pos_of_mem_divisors d.property)

theorem continuous_paddedFeaturePart {N : ℕ} (a : ℝ → Fin N → ℂ) (h : ℂ → ℝ)
    (ha : ∀ i, Continuous (fun x => a x i)) (hh : Continuous h) :
    Continuous (fun x => paddedFeaturePart (a x) h) := by
  have hcoords : Continuous (fun x => fun i : Fin N => h (a x i)) :=
    continuous_pi fun i => hh.comp (ha i)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
    (hcoords.finSnoc (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const))

theorem continuous_legalQuotientDiagonal (N : ℕ) (c : ℝ) :
    Continuous (legalQuotientDiagonal N c) := by
  let L := Real.log ((N : ℝ)+1)
  let a := fun (x : ℝ) (r : Fin N) => classFrequencyFeature N r (c + 2 * Real.pi * x / L)
  let V := quotientLegalSpace N
  have ha (r : Fin N) : Continuous (fun x => a x r) :=
    (continuous_classFrequencyFeature N r).comp (by fun_prop)
  have hd (h : ℂ → ℝ) (hh : Continuous h) :
      Continuous (fun x => ‖V.starProjection (paddedFeaturePart (a x) h)‖ ^ 2) :=
    ((V.starProjection.continuous.comp (continuous_paddedFeaturePart a h ha hh)).norm).pow 2
  exact ((hd Complex.re Complex.continuous_re).add
    (hd Complex.im Complex.continuous_im)).div_const L

theorem intervalIntegrable_legalQuotientDiagonal (N : ℕ) (c a b : ℝ) :
    IntervalIntegrable (legalQuotientDiagonal N c) volume a b :=
  (continuous_legalQuotientDiagonal N c).intervalIntegrable _ _

theorem integrableOn_legalQuotientDiagonal_Icc (N : ℕ) (c a b : ℝ) :
    IntegrableOn (legalQuotientDiagonal N c) (Icc a b) :=
  (continuous_legalQuotientDiagonal N c).continuousOn.integrableOn_Icc

private theorem legalCenter_log_atTop (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => Real.log ((N j : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun j =>
    show (N j : ℝ) ≤ (N j : ℝ) + 1 by linarith) (tendsto_natCast_atTop_atTop.comp hN))

theorem legalQuotientTrace_comparableCenter_tendsto_zero (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, (N j : ℝ) ≤ c j ∧ c j ≤ 2 * (N j : ℝ))
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun j => ∫ x in a..b, legalQuotientDiagonal (N j) (c j) x)
      atTop (𝓝 0) := by
  let R := max |a| |b|
  have hl := legalCenter_log_atTop N hN
  have hu : Tendsto (fun j => comparableHeightPalmBound / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul] using hu.mul_const |b-a|)
  filter_upwards [hc, hN.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (2 * Real.pi * R))] with j hj hn hw
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  have hax : |x| ≤ R := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hx.1.le),
      hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hoff : |2 * Real.pi * x| ≤ Real.log ((N j : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_left hax (by positivity)).trans hw
  rw [Real.norm_eq_abs, abs_of_nonneg (legalQuotientDiagonal_nonneg _ _ _)]
  exact (legalQuotientDiagonal_le_ordinary _ _ _).trans
    (unfoldedOrdinary_comparableCenter_le hn hj hoff)


/-- At comparable heights the reduced auxiliary trace minus the full legal trace
tends to zero because both local traces vanish. This regime cannot yield the
positive unit-intensity sine Palm trace on a nondegenerate interval. -/
theorem fullDivisor_comparableCenter_trace_deficit_tendsto_zero
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (c : ℕ → ℝ)
    (hc : ∀ᶠ j in atTop, (N j : ℝ) ≤ c j ∧ c j ≤ 2 * (N j : ℝ))
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun j => (∫ x in a..b, (palmAtOrigin (unfoldedResidueKernel (N j) (c j)) x x).re) -
      ∫ x in a..b, legalQuotientDiagonal (N j) (c j) x)
      atTop (𝓝 0) := by
  simpa only [sub_zero] using
    (unfoldedPalm_trace_comparableCenter_tendsto_zero N hN c hc a b hab).sub
      (legalQuotientTrace_comparableCenter_tendsto_zero N hN c hc a b hab)

end RiemannResearch.RH.Pareto.ResidueMellin
