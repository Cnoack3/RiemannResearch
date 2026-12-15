import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.UnfoldedCompactTests
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# The centered Fejér inequality for tied occurrence labels

Source: the requested centered dyadic covariance continuation, Atlas sequence 222.
The normalization is in cycles per unfolded unit:
  W_B(ξ) = max (B - |ξ|) 0 / B²,
  k_B(d) = sinc(π B d)².
The exact mixed background terms are retained before their bounds are taken.

No critical-line, simplicity, or vanishing-tie hypothesis enters these finite
identities. Physical ties persist under any coordinate map.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate Topology

namespace RiemannResearch.Analysis.CenteredFejerTies

open TentSpectralPairing TentFourierIntegral TentFourierInversion MarkedFourierTail
open ExactDyadicUnfolding
open DyadicPrimeGapZeroMode (ranks)

def fejerWeight (B ξ : ℝ) : ℝ := tent B ξ / B^2

def fejerKernel (B d : ℝ) : ℝ := tentTransform B d / B^2

theorem kernel_eq_sinc {B : ℝ} (hB : 0 < B) (d : ℝ) :
    fejerKernel B d = Real.sinc (Real.pi * B * d)^2 := by
  rw [fejerKernel, transform_sinc]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hB.ne')

@[simp] theorem kernel_zero {B : ℝ} (hB : 0 < B) :
    fejerKernel B 0 = 1 := by
  rw [kernel_eq_sinc hB]
  simp

theorem kernel_nonneg (B d : ℝ) : 0 ≤ fejerKernel B d :=
  div_nonneg (tentTransform_nonneg _ _) (sq_nonneg _)

theorem kernel_even (B d : ℝ) : fejerKernel B (-d) = fejerKernel B d := by
  simp [fejerKernel, transform_sinc, mul_neg]

theorem kernel_continuous (B : ℝ) : Continuous (fejerKernel B) := by
  unfold fejerKernel
  simp_rw [transform_sinc]
  fun_prop

theorem kernel_integrable (B : ℝ) : Integrable (fejerKernel B) :=
  (transform_integrable B).div_const _

theorem integral_kernel {B : ℝ} (hB : 0 < B) :
    (∫ d, fejerKernel B d) = 1 / B := by
  unfold fejerKernel
  rw [integral_div, integral_transform hB.le]
  field_simp [hB.ne']

theorem weight_integrable_complex (B : ℝ) :
    Integrable (fun ξ => (fejerWeight B ξ : ℂ)) := by
  exact ((tent_integrable B).div_const (B^2)).ofReal

/-- Direct transform of the frequency tent, with the sign fixed by evenness. -/
theorem integral_weight_phase {B : ℝ} (hB : 0 < B) (d : ℝ) :
    (∫ ξ, (fejerWeight B ξ : ℂ) * wave ξ d) = (fejerKernel B d : ℂ) := by
  have ht := fourier_tent_eq_tentTransform B hB.le (-d)
  rw [Real.fourier_real_eq_integral_exp_smul] at ht
  have he : tentTransform B (-d) = tentTransform B d := by
    simp [transform_sinc, mul_neg]
  rw [he] at ht
  have hp : (∫ ξ, (tent B ξ : ℂ) * wave ξ d) = (tentTransform B d : ℂ) := by
    calc
      _ = ∫ ξ : ℝ,
          Complex.exp (((-2 * Real.pi * ξ * (-d) : ℝ) : ℂ) * Complex.I) *
            (tent B ξ : ℂ) := by
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        dsimp only
        rw [show -2 * Real.pi * ξ * (-d) = 2 * Real.pi * ξ * d by ring]
        simp only [wave]
        ring
      _ = _ := by simpa only [smul_eq_mul] using ht
  calc
    _ = (∫ ξ, (tent B ξ : ℂ) * wave ξ d) / ((B^2 : ℝ) : ℂ) := by
      rw [← integral_div]
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      simp only [fejerWeight, Complex.ofReal_div]
      ring
    _ = _ := by
      rw [hp]
      simp only [fejerKernel, Complex.ofReal_div]

/-- Fubini against a finite measure, using the unit modulus of the phase. -/
private theorem swap_phase {g : ℝ → ℂ} (hg : Integrable g)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ → ℝ)
    (hk : Continuous k) :
    Integrable (fun ξ => g ξ * ∫ x, wave ξ (k x) ∂μ) ∧
    (∫ ξ, g ξ * ∫ x, wave ξ (k x) ∂μ) =
      ∫ x, (∫ ξ, g ξ * wave ξ (k x)) ∂μ := by
  have hi : Integrable (fun z : ℝ × ℝ => g z.1 * wave z.1 (k z.2))
      (volume.prod μ) := by
    have hc : Continuous (fun z : ℝ × ℝ => wave z.1 (k z.2)) := by
      unfold wave
      fun_prop
    apply (hg.norm.comp_fst μ).mono' ((hg.comp_fst μ).aestronglyMeasurable.mul
      hc.aestronglyMeasurable)
    exact ae_of_all _ fun z => by simp [norm_mul, wave_norm]
  constructor
  · simpa only [integral_const_mul] using hi.integral_prod_left
  · simp only [← integral_const_mul]
    exact integral_integral_swap (f := fun ξ x => g ξ * wave ξ (k x)) hi

def crossSpectrum (μ ν : Measure ℝ) (B ξ : ℝ) : ℂ :=
  (fejerWeight B ξ : ℂ) * conj (amplitude ν ξ) * amplitude μ ξ

/-- Exact compact-frequency pairing for two finite positive measures. -/
theorem integral_crossSpectrum (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B : ℝ} (hB : 0 < B) :
    Integrable (crossSpectrum μ ν B) ∧
      (∫ ξ, crossSpectrum μ ν B ξ) = (cross μ ν (fejerKernel B) : ℂ) := by
  let g := fun ξ => (fejerWeight B ξ : ℂ)
  have hg : Integrable g := weight_integrable_complex B
  have hν := (swap_phase hg ν id continuous_id).1
  have hμ := swap_phase hν μ (fun x => -x) (by fun_prop)
  unfold crossSpectrum
  simp only [conj_amplitude]
  refine ⟨hμ.1, hμ.2.trans ?_⟩
  unfold cross
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hx : Integrable (fun ξ => g ξ * wave ξ (-x)) := by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul
      (show Continuous (fun ξ => wave ξ (-x)) by
        unfold wave
        fun_prop).aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul, wave_norm]
  dsimp only
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ ξ, g ξ * wave ξ (-x) * (∫ y, wave ξ (id y) ∂ν) := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => mul_right_comm _ _ _
    _ = _ := by
      rw [(swap_phase hx ν id continuous_id).2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [id_eq, mul_assoc, wave_add, neg_add_eq_sub]
      exact integral_weight_phase hB (y-x)

/-- The entire centered periodogram, including both mixed terms. -/
theorem fejer_centered_spectral (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B : ℝ} (hB : 0 < B) :
    Integrable (fun ξ => fejerWeight B ξ * power μ ν ξ) ∧
      (∫ ξ, fejerWeight B ξ * power μ ν ξ) = centered μ ν (fejerKernel B) := by
  obtain ⟨ha,ha'⟩ := integral_crossSpectrum μ μ hB
  obtain ⟨hb,hb'⟩ := integral_crossSpectrum μ ν hB
  obtain ⟨hc,hc'⟩ := integral_crossSpectrum ν μ hB
  obtain ⟨hd,hd'⟩ := integral_crossSpectrum ν ν hB
  have e : (fun ξ => ((fejerWeight B ξ * power μ ν ξ : ℝ) : ℂ)) =
      fun ξ => crossSpectrum μ μ B ξ - crossSpectrum μ ν B ξ -
        crossSpectrum ν μ B ξ + crossSpectrum ν ν B ξ := by
    funext ξ
    unfold power crossSpectrum
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  constructor
  · have hi := ((ha.sub hb).sub hc).add hd
    change Integrable (fun ξ => crossSpectrum μ μ B ξ - crossSpectrum μ ν B ξ -
      crossSpectrum ν μ B ξ + crossSpectrum ν ν B ξ) at hi
    rw [← e] at hi
    exact hi.re
  · apply Complex.ofReal_injective
    have hab : Integrable (fun ξ => crossSpectrum μ μ B ξ - crossSpectrum μ ν B ξ) :=
      ha.sub hb
    have habc : Integrable (fun ξ => crossSpectrum μ μ B ξ - crossSpectrum μ ν B ξ -
        crossSpectrum ν μ B ξ) := hab.sub hc
    rw [← integral_complex_ofReal, e, integral_add habc hd,
      integral_sub hab hc, integral_sub ha hb, ha', hb', hc', hd']
    simp [centered]

/-- Ordered ties between different occurrence labels. The diagonal is excluded. -/
def tiedPairs (s : Finset ℕ) (p : ℕ → ℝ) : ℝ := by
  classical
  exact pairs s p (fun d => if d = 0 then 1 else 0)

theorem tiedPairs_nonneg (s : Finset ℕ) (p : ℕ → ℝ) : 0 ≤ tiedPairs s p := by
  classical
  unfold tiedPairs pairs
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  dsimp only
  split_ifs <;> norm_num

theorem tiedPairs_le_pairs (s : Finset ℕ) (p : ℕ → ℝ)
    {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 1) :
    tiedPairs s p ≤ pairs s p f := by
  classical
  unfold tiedPairs pairs
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : p j = p i
  · simp [h, h0]
  · simpa only [sub_eq_zero, if_neg h] using hn (p j-p i)

/-- Applying a coordinate map never deletes an exact tie. No injectivity is needed. -/
theorem tiedPairs_le_comp (s : Finset ℕ) (p : ℕ → ℝ) (g : ℝ → ℝ) :
    tiedPairs s p ≤ tiedPairs s (fun i => g (p i)) := by
  classical
  unfold tiedPairs pairs
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : p j = p i
  · simp [h]
  · simp only [sub_eq_zero, if_neg h]
    split_ifs <;> norm_num

/-- The finite lower bound for any nonnegative, even, integrable unit kernel.
The only negative term is bounded by twice the number of labels times its mass. -/
theorem centered_kernel_lower (s : Finset ℕ) (p : ℕ → ℝ)
    {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : Continuous f) (hi : Integrable f) (he : ∀ x, f (-x) = f x)
    (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 1) (hm : (∫ x, f x) ≤ M) :
    (s.card : ℝ) + tiedPairs s p - 2 * (s.card : ℝ) * M ≤
      centered (atoms s p) (background a b) f := by
  have ht := tiedPairs_le_pairs s p hn h0
  have hrow (i : ℕ) : row a b f (p i) ≤ M := by
    rw [row_shift hab]
    exact (setIntegral_le_integral hi (ae_of_all _ hn)).trans hm
  have hs : (∑ i ∈ s, row a b f (p i)) ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp
  have hb : 0 ≤ ∫ u, tent (b-a) u * f u :=
    integral_nonneg fun u => mul_nonneg (le_max_right _ _) (hn u)
  rw [centered_exact s p hab hc hi he, h0, mul_one]
  nlinarith only [ht, hs, hb]

theorem normalized_centered_kernel_lower (s : Finset ℕ) (p : ℕ → ℝ)
    {a b M : ℝ} (hs : 0 < (s.card : ℝ)) (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : Continuous f) (hi : Integrable f) (he : ∀ x, f (-x) = f x)
    (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 1) (hm : (∫ x, f x) ≤ M) :
    1 + tiedPairs s p / (s.card : ℝ) - 2*M ≤
      centered (atoms s p) (background a b) f / (s.card : ℝ) := by
  have h := div_le_div_of_nonneg_right
    (centered_kernel_lower s p hab hc hi he hn h0 hm) hs.le
  calc
    _ = ((s.card : ℝ) + tiedPairs s p - 2*(s.card : ℝ)*M) / (s.card : ℝ) := by
      field_simp [hs.ne']
      <;> ring
    _ ≤ _ := h

theorem centered_fejer_lower (s : Finset ℕ) (p : ℕ → ℝ)
    {a b B : ℝ} (hs : 0 < (s.card : ℝ)) (hab : a ≤ b) (hB : 0 < B) :
    1 + tiedPairs s p / (s.card : ℝ) - 2/B ≤
      centered (atoms s p) (background a b) (fejerKernel B) / (s.card : ℝ) := by
  have h := normalized_centered_kernel_lower s p (M := 1/B) hs hab
    (kernel_continuous B) (kernel_integrable B) (kernel_even B)
    (kernel_nonneg B) (kernel_zero hB) (integral_kernel hB).le
  simpa only [show 2*(1/B) = 2/B by ring] using h

/-- Absolute convergence of the actual normalized finite-band periodogram. -/
theorem actual_fejer_integrable (T : ℝ) {B : ℝ} (hB : 0 < B) :
    Integrable (fun ξ => fejerWeight B ξ * (‖Z T ξ‖^2 / countD T)) := by
  have h := ((fejer_centered_spectral (observed T) (reference T) hB).1).div_const (countD T)
  simpa only [Z, power, mul_div_assoc] using h

/-- Exact frequency/physical identity in the actual zero normalization. -/
theorem actual_fejer_spectral (T : ℝ) {B : ℝ} (hB : 0 < B) :
    (∫ ξ, fejerWeight B ξ * (‖Z T ξ‖^2 / countD T)) =
      covariance T (fejerKernel B) := by
  simp_rw [← mul_div_assoc]
  rw [integral_div, covariance,
    ← (fejer_centered_spectral (observed T) (reference T) hB).2]
  rfl

/-- All self, distinct-label, mixed, and continuous terms remain exact. -/
theorem actual_fejer_exact {T B : ℝ} (hab : U T ≤ U (2*T)) (hB : 0 < B) :
    (∫ ξ, fejerWeight B ξ * (‖Z T ξ‖^2 / countD T)) =
      (countD T + pairs (ranks T) (position T) (fejerKernel B) -
        2 * (∑ i ∈ ranks T,
          row (U T) (U (2*T)) (fejerKernel B) (position T i)) +
        ∫ u, tent (lengthU T) u * fejerKernel B u) / countD T := by
  rw [actual_fejer_spectral T hB,
    covariance_exact hab (kernel_continuous B) (kernel_integrable B) (kernel_even B),
    kernel_zero hB, mul_one]

/-- Ordered distinct occurrence labels at one physical ordinate in (T,2T]. -/
def dyadicTies (T : ℝ) : ℝ := tiedPairs (ranks T) (height T)

theorem dyadicTies_eq (T : ℝ) :
    dyadicTies T =
      ∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
        if height T j = height T i then (1 : ℝ) else 0 := by
  classical
  simp only [dyadicTies, tiedPairs, pairs, sub_eq_zero]

theorem dyadicTies_nonneg (T : ℝ) : 0 ≤ dyadicTies T :=
  tiedPairs_nonneg _ _

/-- The finite centered Fejér tie inequality.
The label count is the actual dyadic count, not the smooth interval length.
Only positivity of that count and ordering of the unfolded endpoints are needed. -/
theorem actual_fejer_tie_lower {T B : ℝ}
    (hd : 0 < countD T) (hab : U T ≤ U (2*T)) (hB : 0 < B) :
    1 + dyadicTies T / countD T - 2/B ≤
      ∫ ξ, fejerWeight B ξ * (‖Z T ξ‖^2 / countD T) := by
  rw [actual_fejer_spectral T hB]
  have hh := centered_fejer_lower (ranks T) (position T) hd hab hB
  change 1 + tiedPairs (ranks T) (position T) / countD T - 2/B ≤
    covariance T (fejerKernel B) at hh
  have ht : dyadicTies T ≤ tiedPairs (ranks T) (position T) :=
    tiedPairs_le_comp (ranks T) (height T) U
  have htd := div_le_div_of_nonneg_right ht hd.le
  linarith only [hh, htd]


/-- The ordered-label convention agrees exactly with the existing dyadic tie mean. -/
theorem dyadicTies_div_eq_tieMean {T : ℝ} (hT : 1 < T) :
    dyadicTies T / countD T = DyadicAnchoredSinePairs.tieMean T := by
  classical
  have hL := (DyadicAnchoredSinePairs.scale_pos hT).ne'
  rw [DyadicAnchoredSinePairs.tieMean,
    ExactDyadicUnfolding.anchored_eq_ranks (zero_lt_one.trans hT).le]
  simp only [dyadicTies,tiedPairs,TentSpectralPairing.pairs,
    mul_eq_zero,hL,false_or]

/-- A centered upper comparison at any diverging bandwidth forces vanishing
dyadic ties. The upper comparison is the explicit remaining input. -/
theorem tieMean_tendsto_zero_of_fejer_upper {B : ℝ → ℝ}
    (hB : Tendsto B atTop atTop)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (∫ ξ, fejerWeight (B T) ξ * (‖Z T ξ‖^2/countD T)) ≤ 1+ε) :
    Tendsto DyadicAnchoredSinePairs.tieMean atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun T =>
      ha.trans_le (DyadicAnchoredSinePairs.tieMean_nonneg T)
  · intro ε he
    filter_upwards [hu (ε/2) (half_pos he),
      (hB.const_div_atTop 2).eventually_lt_const (half_pos he),
      hB.eventually (eventually_gt_atTop 0),
      countD_atTop.eventually (eventually_gt_atTop 0),
      lengthU_atTop.eventually (eventually_ge_atTop 0),
      eventually_gt_atTop (1:ℝ)] with T hupper htail hb hd hl ht
    have hab : U T ≤ U (2*T) := sub_nonneg.mp hl
    have h := actual_fejer_tie_lower hd hab hb
    rw [dyadicTies_div_eq_tieMean ht] at h
    linarith only [h,hupper,htail]

end RiemannResearch.Analysis.CenteredFejerTies
