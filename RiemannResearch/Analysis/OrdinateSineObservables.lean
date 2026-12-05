import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.DyadicPrimeSineGap

/-! # Multiplicity, chronological covariance and dyadic kernel observations
The count uses analytic multiplicities. For a fixed lag the two torus
observations share a Haar point. For a microscopic dyadic gap the prime and
sine evaluations have the same limiting Lipschitz test values.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Finset
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.OrdinateSineObservables
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactGaugeOrbitLaw MontgomeryPrimeTrace DyadicPrimeSineGap

theorem count_partition (T : ℝ) :
    (Ncount 0 T : ℝ) = rightBoundaryCount T (1/2) + 2*rightStrictTail T 0 := by
  rw [← strictTail_zero_add_onLineCount, strictTail_eq_twice_right T 0 le_rfl,
    onLineCount_eq_realSum, rightBoundaryCount, add_comm]

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩
local instance : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- Every observation uses a valid start of the complete chronological block. -/
def chronologicalBlockAverage (T : ℝ) (k : ℕ) (F : C((Fin (k+1) → PrimeTorus),ℂ)) :=
  (∑ j ∈ Finset.range (Ncount 0 T - k), F (fun i => phasePoint (cutoffOrdinate T (j+i.val)))) /
    ((Ncount 0 T - k : ℕ):ℂ)

private theorem block_flow_bound {k : ℕ} (F : C((Fin (k+1) → PrimeTorus),ℂ)) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : PrimeTorus, ∀ u : Fin (k+1) → ℝ,
      ‖F (fun i => z*phasePoint (u i)) - F (fun _ => z)‖ ≤ ε+C*‖u‖ := by
  let H : C((Fin (k+1) → ℝ) × PrimeTorus, ℂ) :=
    ⟨fun x => F (fun i => x.2*phasePoint (x.1 i)) - F (fun _ => x.2),
      (F.continuous.comp (continuous_pi fun i => continuous_snd.mul
        (continuous_phasePoint.comp ((continuous_apply i).comp continuous_fst)))).sub
        (F.continuous.comp (continuous_pi fun _ => continuous_snd))⟩
  have h0 : H.curry 0 = 0 := by ext z; simp [H]
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (H.curry.continuous.continuousAt (x := 0))) ε hε
  let C := 2*‖F‖/δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro z u
  by_cases h : ‖u‖ < δ
  · have hi := hd (show dist u 0 < δ by simpa using h)
    rw [h0,dist_zero_right] at hi
    exact ((H.curry u).norm_coe_le_norm z).trans (by linarith [mul_nonneg hC (norm_nonneg u)])
  · have h₁ := (norm_sub_le (F (fun i => z*phasePoint (u i))) (F (fun _ => z))).trans
        (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
    have h₂ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hC
    have h₃ : C*δ = 2*‖F‖ := by dsimp [C]; field_simp
    linarith only [h₁,h₂,h₃,hε]

/-- The law of every fixed block of consecutive prime-torus observations is diagonal Haar.
In particular, three consecutive observations converge to (U,U,U). -/
theorem chronological_block_haar (k : ℕ) (F : C((Fin (k+1) → PrimeTorus),ℂ)) :
    Tendsto (fun T => chronologicalBlockAverage T k F) atTop (𝓝 (∫ z, F (fun _ => z) ∂primeHaar)) := by
  let G : C(PrimeTorus × PrimeTorus,ℂ) := ⟨fun x => F (fun _ => x.1),
    F.continuous.comp (continuous_pi fun _ => continuous_fst)⟩
  let B (T : ℝ) := (∑ j ∈ Finset.range (Ncount 0 T - k),
    F (fun i => phasePoint (cutoffOrdinate T (j+i.val)))) / (Ncount 0 T:ℂ)
  have hk : Tendsto (fun T : ℝ => (k:ℝ)/Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hg := tendsto_chronologicalPairAverage (fun _ => k) hk G
  rw [diagonalHaar_integral] at hg
  have hd : Tendsto (fun T => B T - chronologicalPairAverage T k G) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨C,hC,hflow⟩ := block_flow_bound F (half_pos hε)
    have hlim := (tendsto_lag_height_div_count (fun _ => k) hk).const_mul C
    simp only [mul_zero] at hlim
    filter_upwards [hlim.eventually_lt_const (half_pos hε),eventually_count_pos] with T ht hN
    let γ := cutoffOrdinate T
    let J := Ncount 0 T-k
    have hN' : (0:ℝ) < Ncount 0 T := by exact_mod_cast hN
    have hm := cutoffOrdinate_monotone T
    have hsum := OrdinateLagPhase.lag_gap_sum_le γ hm J k
    have hgap : (∑ j ∈ Finset.range J, (γ (j+k)-γ j)) ≤ (k:ℝ)*T :=
      hsum.trans (mul_le_mul_of_nonneg_left (by
        have hb := (cutoffOrdinate_bounds hN).1
        have he := cutoffOrdinate_le T (J+k)
        dsimp [γ]; linarith) (Nat.cast_nonneg k))
    have hrow (j : ℕ) :
        ‖F (fun i => phasePoint (γ (j+i.val))) - F (fun _ => phasePoint (γ j))‖ ≤
          ε/2 + C*(γ (j+k)-γ j) := by
      let u (i : Fin (k+1)) := γ (j+i.val)-γ j
      have he (i : Fin (k+1)) : phasePoint (γ (j+i.val)) = phasePoint (γ j)*phasePoint (u i) := by
        simp [u,← phasePoint_add]
      have hn : ‖u‖ ≤ γ (j+k)-γ j := by
        apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hm (Nat.le_add_right j k)))).mpr
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_add_right j i.val)))]
        exact sub_le_sub_right (hm (Nat.add_le_add_left (by have := i.isLt; omega) _)) _
      simp_rw [he]
      exact (hflow _ u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hC))
    rw [dist_zero_right]
    change ‖(_ : ℂ) / (Ncount 0 T:ℂ) - _ /(Ncount 0 T:ℂ)‖ < ε
    rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast]
    apply (div_lt_iff₀ hN').mpr
    apply (_root_.norm_sum_le _ _).trans_lt
    apply (sum_le_sum (s := Finset.range J) fun j _ => hrow j).trans_lt
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    have hJ : (J:ℝ) ≤ (Ncount 0 T:ℝ) := by exact_mod_cast Nat.sub_le (Ncount 0 T) k
    have h₁ := mul_le_mul_of_nonneg_right hJ (half_pos hε).le
    have h₂ := mul_le_mul_of_nonneg_left hgap hC
    change C*((k:ℝ)*T/(Ncount 0 T:ℝ)) < ε/2 at ht
    rw [← mul_div_assoc,div_lt_iff₀ hN'] at ht
    linarith
  have hB : Tendsto B atTop (𝓝 (∫ z, F (fun _ => z) ∂primeHaar)) := by
    simpa only [Pi.add_apply,sub_add_cancel,zero_add,G,ContinuousMap.coe_mk] using hd.add hg
  have hv := validFraction_tendsto (fun _ => k) hk
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hv)
  have h := hB.div hc (by norm_num : ((1:ℝ):ℂ) ≠ 0)
  simp only [Complex.ofReal_one,div_one] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hN
  have hn : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [B,chronologicalBlockAverage,validFraction,div_div_div_cancel_right₀ hn]

def centeredProduct (f g : C(PrimeTorus,ℂ)) : C(PrimeTorus × PrimeTorus,ℂ) :=
  ⟨fun z => (f z.1 - ∫ u, f u ∂primeHaar) * conj (g z.2 - ∫ u, g u ∂primeHaar),
    by fun_prop⟩

/-- For the same observable the right side is its Haar variance. -/
theorem chronological_covariance (k : ℕ) (f g : C(PrimeTorus,ℂ)) :
    Tendsto (fun T => chronologicalPairAverage T k (centeredProduct f g)) atTop
      (𝓝 (∫ z, (f z - ∫ u, f u ∂primeHaar) * conj (g z - ∫ u, g u ∂primeHaar) ∂primeHaar)) := by
  have h := tendsto_chronologicalPairAverage (fun _ => k)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop) (centeredProduct f g)
  rwa [diagonalHaar_integral] at h

def primeTestMean (T : ℝ) (f : ℂ → ℝ) := gapMean T fun h => f (primeOnlyKernel T h)
def sineTestMean (T : ℝ) (f : ℂ → ℝ) := gapMean T fun h => f (Real.sinc (Real.pi*h))

theorem test_error_identity (T : ℝ) (f : ℂ → ℝ) :
    primeTestMean T f - sineTestMean T f =
    gapMean T (fun h => f (primeOnlyKernel T h) - f (Real.sinc (Real.pi*h))) := by
  simp [primeTestMean,sineTestMean,gapMean,sum_sub_distrib,sub_div]

theorem lipschitz_test_error {f : ℂ → ℝ} {K : NNReal} (hf : LipschitzWith K f) (T : ℝ) :
    |primeTestMean T f - sineTestMean T f| ≤ (K:ℝ)*meanKernelError T := by
  rw [test_error_identity]
  simp only [meanKernelError,gapMean,abs_div,Nat.abs_cast,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hf.dist_le_mul
    (primeOnlyKernel T (gap T j)) ((Real.sinc (Real.pi*(gap T j))) : ℂ)

/-- A fixed test has a limit on the prime side precisely when its sine
evaluation at the same sampled dyadic gap has that limit. -/
theorem lipschitz_test_limit_iff {f : ℂ → ℝ} {K : NNReal} (hf : LipschitzWith K f) (L : ℝ) :
    Tendsto (fun T => primeTestMean T f) atTop (𝓝 L) ↔
    Tendsto (fun T => sineTestMean T f) atTop (𝓝 L) := by
  have hz : Tendsto (fun T => primeTestMean T f - sineTestMean T f) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall (lipschitz_test_error hf))
    simpa only [mul_zero] using dyadic_primeOnly_mean_error_tendsto.const_mul (K:ℝ)
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel,sub_zero] using h.sub hz
  · intro h
    simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hz.add h

/-- info: 'RiemannResearch.Analysis.OrdinateSineObservables.count_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_partition
/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnlyKernel_det_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MontgomeryPrimeTrace.primeOnlyKernel_det_tendsto
/-- info: 'RiemannResearch.Analysis.DyadicPrimeSineGap.dyadic_primeOnly_mean_error_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DyadicPrimeSineGap.dyadic_primeOnly_mean_error_rate

/--
info: 'RiemannResearch.Analysis.OrdinateSineObservables.chronological_block_haar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chronological_block_haar

/--
info: 'RiemannResearch.Analysis.OrdinateSineObservables.lipschitz_test_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lipschitz_test_limit_iff

end RiemannResearch.Analysis.OrdinateSineObservables
