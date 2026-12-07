import RiemannResearch.Analysis.DyadicContourWindowExclusion
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.MeasureTheory.Function.Floor

/-!
# One sine determinantal coefficient for a dyadic contour exclusion

The factorial moment identity for a determinantal point process is recalled
in Hough, Krishnapur, Peres and Virág, *Determinantal Processes and
Independence*, Definitions 1 and 3, https://doi.org/10.1214/154957806000000078.
We keep the actual zeta multiplicities in the dyadic coefficient. An upper
comparison at one order and one width suffices for a probability bound at
that order. This comparison is an open arithmetic input.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode PrimeCountingWindow

/-- Number of unordered m-tuples of distinct occurrence labels at a start. -/
def choices (T h : ℝ) (m : ℕ) (v : ℝ) : ℝ := ((⌊count T h v⌋₊).choose m : ℝ)

theorem choices_at_start {T h v : ℝ} (hv : v ∈ Ioc 0 T) (m : ℕ) :
    choices T h m v = ((Ncount (2*T-v) (2*T-v+h)).choose m : ℝ) := by
  simp [choices, count, hv]

/-- The signed cutoff reads absence of a tuple pointwise, also at endpoint zeros. -/
theorem test_zero_iff_choices_zero {T h v : ℝ} (ht : 1 ≤ T)
    (hh : 0 ≤ h) (hv : v ∈ Ioc 0 T) (k : ℕ) :
    test k (2*T-v) (2*T-v+h) = 0 ↔ choices T h (k+1) v = 0 := by
  rw [choices_at_start hv, Nat.cast_eq_zero]
  exact test_zero_iff_choose_zero (by linarith [hv.2]) (by linarith) k

def dyadicCoefficient (T h : ℝ) (m : ℕ) : ℝ := (∫ v in Ioc 0 T, choices T h m v) / T

/-- Integrability of each finite dyadic factorial count. -/
theorem choices_integrable {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (m : ℕ) :
    IntegrableOn (choices T h m) (Ioc 0 T) := by
  have hm : Measurable (choices T h m) :=
    (measurable_of_countable (f := fun n : ℕ => (n.choose m : ℝ))).comp
      (measurable_dyadicCount ht hh).nat_floor
  apply (integrableOn_const (C := ((Ncount 0 (2*T+h)).choose m : ℝ))
    (by simp : volume (Ioc 0 T) ≠ ⊤)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv
  rw [choices_at_start hv, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h0 : 0 ≤ 2*T-v := by linarith [hv.2]
  have h1 := Ncount_add (a:=0) (b:=2*T-v) (c:=2*T-v+h) h0 (by linarith)
  have h2 := Ncount_add (a:=0) (b:=2*T-v+h) (c:=2*T+h) (by linarith) (by linarith [hv.1])
  exact Nat.cast_le.mpr (Nat.choose_le_choose m (by omega))

/-- Unconditional factorial-moment bound on the actual tuple exclusion fraction. -/
theorem excludedFraction_ge_factorial {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (k : ℕ) :
    1 - dyadicCoefficient T h (k+1) ≤ excludedFraction k T h := by
  classical
  let μ := volume.restrict (Ioc 0 T)
  let S := excludedStarts k T h
  have hs : MeasurableSet S :=
    measurableSet_Ioc.inter (measurableSet_lt (measurable_dyadicCount ht.le hh) measurable_const)
  let g : ℝ → ℝ := S.indicator (fun _ => (1:ℝ))
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) μ :=
    integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)
  have hg : Integrable g μ := h1.indicator hs
  have hc : Integrable (choices T h (k+1)) μ := choices_integrable ht.le hh _
  have hle : ∀ᵐ v ∂μ, (1:ℝ) ≤ g v + choices T h (k+1) v := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv
    by_cases hvS : v ∈ S
    · simp [g, hvS, choices_at_start hv]
    · have hge : (k:ℝ)+1 ≤ count T h v :=
        le_of_not_gt (fun he => hvS ⟨hv,he⟩)
      rw [count, indicator_of_mem hv] at hge
      have hn : k+1 ≤ Ncount (2*T-v) (2*T-v+h) := by exact_mod_cast hge
      simpa [g, hvS, choices_at_start hv] using
        (show (1:ℝ) ≤ ((Ncount (2*T-v) (2*T-v+h)).choose (k+1) : ℝ) by
          exact_mod_cast Nat.choose_pos hn)
  have hgval : (∫ v, g v ∂μ) = volume.real S := by
    rw [show g = S.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator_const _ hs,
      smul_eq_mul, mul_one]
    change (volume.restrict (Ioc 0 T) S).toReal = (volume S).toReal
    rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left (show S ⊆ Ioc 0 T from fun _ hv => hv.1)]
  have htval : (∫ _ : ℝ, (1:ℝ) ∂μ) = T := by
    change (∫ _ in Ioc 0 T, (1:ℝ)) = T
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero, max_eq_left ht.le]
  have hi := integral_mono_ae h1 (hg.add hc) hle
  change (∫ _ : ℝ, (1:ℝ) ∂μ) ≤ ∫ v, g v + choices T h (k+1) v ∂μ at hi
  rw [htval, integral_add hg hc, hgval] at hi
  change 1 - (∫ v, choices T h (k+1) v ∂μ)/T ≤ volume.real S/T
  field_simp [ht.ne'] <;> linarith only [hi]

/-- Only one order and one fixed width appear in this comparison. -/
def SineUpper (r : ℝ) (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    dyadicCoefficient T (r/scale T) m ≤ sineWindowCoefficient r m + δ

theorem exclusion_of_sine_upper {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) (k : ℕ)
    (hs : SineUpper r (k + 1)) :
    ∀ᶠ T : ℝ in atTop,
      1 - sineWindowCoefficient r (k+1) - ε ≤ excludedFraction k T (r/scale T) ∧
      1 - r^(k+1) / (k+1).factorial - ε ≤ excludedFraction k T (r/scale T) := by
  filter_upwards [hs ε he, eventually_gt_atTop (2*Real.pi)] with T hT ht
  have hb := excludedFraction_ge_factorial (by linarith [Real.pi_gt_three] : 0 < T)
    (div_nonneg hr (scale_pos ht).le) k
  have hn := (sineWindowCoefficient_bounds hr (k+1)).2
  constructor <;> linarith only [hb,hT,hn]

/-- A repeated coordinate makes two rows of the sine matrix equal.
Distinct labels at a common zeta height remain in `choices`. -/
theorem sine_det_zero_of_tie {m : ℕ} {x : Fin m → ℝ} {i j : Fin m}
    (hij : i ≠ j) (h : x i = x j) : (stationarySineGram x).det = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext b
  simp [stationarySineGram, h]

#print axioms excludedFraction_ge_factorial
#print axioms exclusion_of_sine_upper
end RiemannResearch.Analysis.ContourWindowExclusion
