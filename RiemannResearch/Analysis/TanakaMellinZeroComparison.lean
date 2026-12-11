/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ZeroPairTrace

/-!
# The density-matched Mellin projection and actual zeta occurrences

The kernel formula and density matching are from Shigenori Tanaka,
*Annals of Physics* 495 (2026), 170803, doi:10.1016/j.aop.2026.170803.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap PrimeCountingWindow ZeroOrdinate

/-- Tanaka's continuous kernel of Mellin bandwidth `bandwidth`. -/
def tanakaMellinKernel (bandwidth x y : ℝ) : ℝ :=
  (bandwidth / Real.pi) * Real.sinc (bandwidth * (y - x))

theorem tanakaMellinKernel_density_normalized {density : ℝ} (hd : 0 < density)
    (x y : ℝ) :
    tanakaMellinKernel (Real.pi * density) x y / density =
      Real.sinc (Real.pi * (density * (y - x))) := by
  have hscale : Real.pi * density / Real.pi = density := by
    field_simp [Real.pi_ne_zero]
  rw [tanakaMellinKernel, hscale, mul_assoc]
  field_simp [hd.ne']

theorem tanakaMellinKernel_unfolded {density : ℝ} (hd : 0 < density)
    (center x y : ℝ) :
    tanakaMellinKernel (Real.pi * density)
      (center + x / density) (center + y / density) / density =
        Real.sinc (Real.pi * (y - x)) := by
  rw [tanakaMellinKernel_density_normalized hd]
  congr 2
  field_simp [hd.ne']
  ring

/-- Forward pair mass per anchor in the density-matched continuous model. -/
def tanakaMellinPairMass (density q : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..q,
    1 - (tanakaMellinKernel (Real.pi * density) 0 (u / density) / density) ^ 2

theorem tanakaMellinPairMass_eq_sineGapMass {density : ℝ} (hd : 0 < density) (q : ℝ) :
    tanakaMellinPairMass density q = sineGapMass q := by
  unfold tanakaMellinPairMass sineGapMass
  apply intervalIntegral.integral_congr
  intro u _
  have hk := tanakaMellinKernel_unfolded hd 0 0 u
  simp only [zero_div, zero_add, sub_zero] at hk
  change 1 - (tanakaMellinKernel (Real.pi * density) 0 (u / density) / density) ^ 2 =
    1 - Real.sinc (Real.pi * u) ^ 2
  rw [hk]

private theorem tanaka_unfoldingScale_pos {T : ℝ} (hT : 1 < T) :
    0 < unfoldingScale T :=
  div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)

theorem sampledPrimeTrace_eq_tanakaMellinDiscrepancy {T q : ℝ}
    (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q + primeProbeEnergy T q =
      (positiveGapMass T q - tanakaMellinPairMass (unfoldingScale T) q) +
      (q - sampledHeightIncrement smoothCount T q) +
      (primeProbeEnergy T q - (q - tanakaMellinPairMass (unfoldingScale T) q)) := by
  rw [tanakaMellinPairMass_eq_sineGapMass (tanaka_unfoldingScale_pos hT)]
  exact sampledPrimeTrace_eq_zeroPairDiscrepancy hT hq

/-- The density-normalized Mellin kernel evaluated on actual occurrence labels. -/
def tanakaOccurrenceKernel (T : ℝ) (i j : Copies T) : ℝ :=
  Real.sinc (Real.pi * (unfoldingScale T * (copyOrdinate T j - copyOrdinate T i)))

theorem tanakaOccurrenceKernel_eq {T : ℝ} (hT : 1 < T) (i j : Copies T) :
    tanakaMellinKernel (Real.pi * unfoldingScale T) (copyOrdinate T i) (copyOrdinate T j) /
      unfoldingScale T = tanakaOccurrenceKernel T i j :=
  tanakaMellinKernel_density_normalized (tanaka_unfoldingScale_pos hT) _ _

@[simp] theorem tanakaOccurrenceKernel_self (T : ℝ) (i : Copies T) :
    tanakaOccurrenceKernel T i i = 1 := by
  simp [tanakaOccurrenceKernel]

theorem tanakaOccurrenceKernel_symm (T : ℝ) (i j : Copies T) :
    tanakaOccurrenceKernel T j i = tanakaOccurrenceKernel T i j := by
  unfold tanakaOccurrenceKernel
  rw [show Real.pi * (unfoldingScale T * (copyOrdinate T i - copyOrdinate T j)) =
    -(Real.pi * (unfoldingScale T * (copyOrdinate T j - copyOrdinate T i))) by ring,
    Real.sinc_neg]

/-- The two-label principal minor of `1 - K` for counting measure on occurrences. -/
def tanakaOccurrenceVoidMinor (T : ℝ) (i j : Copies T) : ℝ :=
  (1 - tanakaOccurrenceKernel T i i) * (1 - tanakaOccurrenceKernel T j j) -
    tanakaOccurrenceKernel T i j * tanakaOccurrenceKernel T j i

theorem tanakaOccurrenceVoidMinor_eq (T : ℝ) (i j : Copies T) :
    tanakaOccurrenceVoidMinor T i j = -(tanakaOccurrenceKernel T i j) ^ 2 := by
  rw [tanakaOccurrenceVoidMinor, tanakaOccurrenceKernel_self, tanakaOccurrenceKernel_self,
    tanakaOccurrenceKernel_symm T i j]
  ring

theorem tanakaOccurrenceVoidMinor_eq_neg_one_of_tie {T : ℝ} {i j : Copies T}
    (htie : copyOrdinate T i = copyOrdinate T j) :
    tanakaOccurrenceVoidMinor T i j = -1 := by
  simp [tanakaOccurrenceVoidMinor_eq, tanakaOccurrenceKernel, htie]

theorem tanakaOccurrenceVoidMinor_neg_of_short_gap {T : ℝ} {i j : Copies T}
    (hpos : 0 < unfoldingScale T * (copyOrdinate T j - copyOrdinate T i))
    (hlt : unfoldingScale T * (copyOrdinate T j - copyOrdinate T i) < 1) :
    tanakaOccurrenceVoidMinor T i j < 0 := by
  let u := Real.pi * (unfoldingScale T * (copyOrdinate T j - copyOrdinate T i))
  have hu : 0 < u := mul_pos Real.pi_pos hpos
  have hupi : u < Real.pi := by
    simpa [u] using mul_lt_mul_of_pos_left hlt Real.pi_pos
  have hs : 0 < tanakaOccurrenceKernel T i j := by
    change 0 < Real.sinc u
    rw [Real.sinc_of_ne_zero hu.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hu hupi) hu
  rw [tanakaOccurrenceVoidMinor_eq]
  exact neg_neg_of_pos (pow_pos hs 2)


/-- The logarithmic correction for the trace relative to the Mellin pair discrepancy. -/
theorem sampledPrimeTrace_sub_tanakaMellinDiscrepancy_log_tendsto {q : ℝ}
    (hq : 0 < q) :
    Tendsto (fun T : ℝ => Real.log T *
      ((sampledArgumentIncrement T q + primeProbeEnergy T q) -
        (positiveGapMass T q - tanakaMellinPairMass (unfoldingScale T) q)))
      atTop (𝓝 (signedTraceFirstCorrection q)) := by
  apply (signedTrace_sub_gap_first_correction hq).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [tanakaMellinPairMass_eq_sineGapMass (tanaka_unfoldingScale_pos hT)]

/-- For two fixed actual labels, a cutoff with all two-label void minors
nonnegative lies in a countable set. The same labels persist in every larger
cutoff and their phase difference is proportional to the logarithm of its height. -/
theorem tanakaOccurrence_nonnegativeVoidCutoffs_countable_of_pair {U : ℝ} (hU : 1 < U)
    {i j : Copies U} (hij : i ≠ j) :
    Set.Countable {T : ℝ | U ≤ T ∧
      ∀ a b : Copies T, a ≠ b → 0 ≤ tanakaOccurrenceVoidMinor T a b} := by
  let includeCopy (T : ℝ) (hle : U ≤ T) (a : Copies U) : Copies T :=
    ⟨⟨a.1.1, by
      obtain ⟨hz, hpos, hheight⟩ := mem_cutoff.mp a.1.2
      exact mem_cutoff.mpr ⟨hz, hpos, hheight.trans hle⟩⟩, a.2⟩
  have includeCopy_injective (T : ℝ) (hle : U ≤ T) :
      Function.Injective (includeCopy T hle) := by
    rintro ⟨a, m⟩ ⟨b, n⟩ hab
    have hab' : a = b := Subtype.ext (congrArg (fun k : Copies T => k.1.1) hab)
    subst b
    have hmn : m = n := Fin.ext (congrArg (fun k : Copies T => k.2.val) hab)
    subst n
    rfl
  let gap := copyOrdinate U j - copyOrdinate U i
  refine (Set.countable_range
    (fun n : ℤ => Real.exp (2 * (n : ℝ) * Real.pi / gap))).mono ?_
  intro T hT
  obtain ⟨hle, hvoid⟩ := hT
  have hne : includeCopy T hle i ≠ includeCopy T hle j :=
    fun he => hij (includeCopy_injective T hle he)
  have hminor := hvoid _ _ hne
  rw [tanakaOccurrenceVoidMinor_eq] at hminor
  have hk : tanakaOccurrenceKernel T (includeCopy T hle i) (includeCopy T hle j) = 0 := by
    by_contra h
    have hs := sq_pos_of_ne_zero h
    linarith
  change Real.sinc (Real.pi * (unfoldingScale T * gap)) = 0 at hk
  have hphase : Real.pi * (unfoldingScale T * gap) = Real.log T * gap / 2 := by
    unfold unfoldingScale
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hphase] at hk
  have hx : Real.log T * gap / 2 ≠ 0 := by
    intro he
    simp [he] at hk
  have hgap : gap ≠ 0 := by
    intro he
    exact hx (by simp [he])
  rw [Real.sinc_of_ne_zero hx] at hk
  have hsin := (div_eq_zero_iff.mp hk).resolve_right hx
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  refine ⟨n, ?_⟩
  have hlog : 2 * (n : ℝ) * Real.pi / gap = Real.log T := by
    apply (div_eq_iff hgap).mpr
    linarith only [hn]
  change Real.exp (2 * (n : ℝ) * Real.pi / gap) = T
  rw [hlog, Real.exp_log ((zero_lt_one.trans hU).trans_le hle)]

/-- Beyond a fixed cutoff, the density-matched matrix on actual occurrence
labels has a negative two-label void minor outside a countable set of heights. -/
theorem tanakaOccurrence_nonnegativeVoidCutoffs_countable :
    ∃ U : ℝ, 1 < U ∧ Set.Countable {T : ℝ | U ≤ T ∧
      ∀ a b : Copies T, a ≠ b → 0 ≤ tanakaOccurrenceVoidMinor T a b} := by
  have hratio : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have he : ∀ᶠ T : ℝ in atTop, (1 / 2 : ℝ) < (Ncount 0 T : ℝ) / unfoldedCutoff T ∧
      2 * Real.pi < Real.log T ∧ 4 < T :=
    (hratio.eventually_const_lt (by norm_num)).and
      ((Real.tendsto_log_atTop.eventually_gt_atTop _).and (eventually_gt_atTop _))
  obtain ⟨U, hr, hlog, hU⟩ := he.exists
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hcutoff : 4 < unfoldedCutoff U := by
    rw [unfoldedCutoff, lt_div_iff₀ hpi]
    exact (mul_lt_mul_of_pos_right hU hpi).trans
      (mul_lt_mul_of_pos_left hlog (by linarith))
  have hcount : (1 : ℝ) < (Ncount 0 U : ℝ) := by
    have h := (lt_div_iff₀ (by linarith : 0 < unfoldedCutoff U)).mp hr
    linarith
  have hcard : 1 < Fintype.card (Copies U) := by
    rw [card_copies]
    exact_mod_cast hcount
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hcard
  exact ⟨U, by linarith, tanakaOccurrence_nonnegativeVoidCutoffs_countable_of_pair
    (by linarith) hij⟩


/-- Dividing the prime amplitude by its value at zero leaves the limiting
energy unchanged at every fixed nonnegative width. -/
theorem peakNormalizedPrimeProbeEnergy_sub_primeProbeEnergy_tendsto {q : ℝ}
    (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => primeProbeEnergy T q / ‖primeFourierProbe T 0‖ ^ 2 -
      primeProbeEnergy T q) atTop (𝓝 0) := by
  have herror : Tendsto (fun T : ℝ => primeFourierProbe T 0 - primeContinuumProbe 0)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (Real.log 4 + 4))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    simpa using primeFourierProbe_error hT 0
  have hamp : Tendsto (fun T : ℝ => primeFourierProbe T 0) atTop
      (𝓝 (primeContinuumProbe 0)) := by
    simpa using herror.add_const (primeContinuumProbe 0)
  have hnorm : Tendsto (fun T : ℝ => ‖primeFourierProbe T 0‖) atTop (𝓝 (1 : ℝ)) := by
    simpa [norm_primeContinuumProbe_eq] using hamp.norm
  have hsq : Tendsto (fun T : ℝ => ‖primeFourierProbe T 0‖ ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using hnorm.pow 2
  have henergy := primeProbeEnergy_tendsto hq
  simpa using (henergy.div hsq one_ne_zero).sub henergy

#print axioms sampledPrimeTrace_eq_tanakaMellinDiscrepancy
#print axioms sampledPrimeTrace_sub_tanakaMellinDiscrepancy_log_tendsto
#print axioms tanakaOccurrence_nonnegativeVoidCutoffs_countable
#print axioms peakNormalizedPrimeProbeEnergy_sub_primeProbeEnergy_tendsto

end RiemannResearch.Analysis.MontgomeryPrimeTrace
