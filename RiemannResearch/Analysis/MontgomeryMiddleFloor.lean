import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryGapIntegratedCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Simultaneous lower bounds for the middle intervals

The shifted mean supplies a finite lower bound including the boundary
term even for widths comparable to the whole unfolded height. The
exceptional widths can depend on the height. This is an unconditional
estimate for actual occurrences and does not claim fixed-width PCC.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate MicroscopicSelbergPrimeTrace

def unfoldedLength (T : ℝ) := T * Real.log T / (2*Real.pi)
def copyIntensity (T : ℝ) := (Ncount 0 T : ℝ) / unfoldedLength T

theorem unfoldedLength_pos {T : ℝ} (ht : 1 < T) : 0 < unfoldedLength T :=
  div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)

theorem windowRatio_floor {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    copyIntensity T ^ 2 / (1 + r / unfoldedLength T) ≤ windowRatio T r := by
  let L := Real.log T / (2*Real.pi)
  have hL : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have ht0 := zero_lt_one.trans ht
  have hh := div_pos hr hL
  have he := physicalTriangle_eq_shiftedMean_sq_add_windowVariance ht0 hh.le le_rfl
  have hu : ((Ncount 0 T : ℝ)*(r/L))^2/(T+r/L) ≤
      T*unfoldedWindowEnergy T r := by
    unfold unfoldedWindowEnergy
    rw [he]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  rw [windowRatio]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  apply (mul_le_mul_iff_right₀ ht0).mp
  refine le_trans (le_of_eq ?_) hu
  rw [copyIntensity,show unfoldedLength T=T*L by unfold unfoldedLength L; ring]
  field_simp

theorem windowRatio_floor_linear {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    copyIntensity T^2 - copyIntensity T^2 * r / unfoldedLength T ≤ windowRatio T r := by
  refine le_trans ?_ (windowRatio_floor ht hr)
  have hu := div_pos hr (unfoldedLength_pos ht)
  rw [mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (copyIntensity T * (r/unfoldedLength T))]

def middleShortage (T r : ℝ) := max (copyIntensity T^2 - middleMass T r / r) 0

theorem middleShortage_le {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    middleShortage T (gapWidth a n) ≤
      middleReserve T a n - middleReserve T a (n+1) +
      4*copyIntensity T^2*(gapWidth a (n+1) - gapWidth a n) / unfoldedLength T := by
  have h := middleMass_deviation ht ha n
  have hl := windowRatio_floor_linear ht (gapWidth_pos ha (n+2))
  have he : gapWidth a (n+2) = 4*(gapWidth a (n+1)-gapWidth a n) := by
    rw [gapWidth_succ a (n+1),gapWidth_succ]
    ring
  rw [show 4*copyIntensity T ^ 2 * (gapWidth a (n+1)-gapWidth a n) =
    copyIntensity T ^ 2 * gapWidth a (n+2) by rw [he]; ring]
  apply max_le
  · linarith only [hl,(abs_le.mp h).1]
  · exact add_nonneg ((abs_nonneg _).trans h)
      (div_nonneg (mul_nonneg (sq_nonneg _) (gapWidth_pos ha _).le) (unfoldedLength_pos ht).le)

theorem middleShortage_chain {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ Finset.range N, middleShortage T (gapWidth a n) ≤
      10*windowRatio T a + 4*copyIntensity T^2*(gapWidth a N-a)/unfoldedLength T := by
  refine (Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) =>
    middleShortage_le ht ha n).trans ?_
  rw [Finset.sum_add_distrib,sum_drops (middleReserve T a),
    ← Finset.sum_div,← Finset.mul_sum,Finset.sum_range_sub (gapWidth a),gapWidth_zero]
  exact add_le_add ((sub_le_self _ (middleReserve_nonneg ht ha N)).trans
    (middleReserve_initial ht ha)) le_rfl

theorem windowRatio_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → windowRatio T a ≤ C := by
  obtain ⟨C,hc,he⟩ := energy_envelope
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [he 1 zero_le_one,eventually_gt_atTop (1:ℝ)] with T hu ht
  have h (n : ℕ) : windowRatio T (gapWidth 1 n) ≤ 2*C := by
    induction n with
    | zero =>
      rw [gapWidth_zero,windowRatio,one_pow,div_one]
      linarith only [hu]
    | succ n ih =>
      rw [gapWidth_succ]
      exact (windowRatio_double ht (gapWidth_pos one_pos _)).trans ih
  intro a ha
  have h0 : 0 < a := one_pos.trans_le ha
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ) < 2)
  let b := gapWidth 1 (n+1)
  have hb : 0 < b := gapWidth_pos one_pos _
  have hab : a ≤ b := by simpa only [b,gapWidth,one_mul] using h2.le
  have hba : b ≤ 2*a := by
    unfold b
    rw [gapWidth_succ,gapWidth,one_mul]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have he' : unfoldedWindowEnergy T b ≤ 2*C*b^2 :=
    (div_le_iff₀ (sq_pos_of_pos hb)).mp (h _)
  refine (div_le_iff₀ (sq_pos_of_pos h0)).mpr ((unfoldedWindowEnergy_mono T ht hab).trans
    (he'.trans ?_))
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hba 2)
    (by positivity : 0 ≤ 2*C)
  linarith only [hh]

/-- The same constant works for *every* base and every finite chain
inside the unfolded height, with one threshold in T. -/
theorem middleShortage_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → ∀ N : ℕ,
      gapWidth a N ≤ unfoldedLength T →
      ∑ n ∈ Finset.range N, middleShortage T (gapWidth a n) ≤ C := by
  obtain ⟨C,hc,h⟩ := windowRatio_uniform
  have hh : Tendsto (fun T => copyIntensity T^2) atTop (𝓝 1) := by
    simpa only [copyIntensity,unfoldedLength,one_pow] using tendsto_count_div_mainTerm.pow 2
  refine ⟨10*C+8,by positivity,?_⟩
  filter_upwards [h,hh.eventually_le_const (by norm_num : (1:ℝ) < 2),
    eventually_gt_atTop (1:ℝ)] with T hu hm ht
  intro a ha N hn
  refine (middleShortage_chain ht (one_pos.trans_le ha) N).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hu a ha) (by norm_num)) ?_)
  apply (div_le_iff₀ (unfoldedLength_pos ht)).mpr
  have h1 := mul_le_mul_of_nonneg_left (show gapWidth a N-a ≤ unfoldedLength T by linarith)
    (show 0 ≤ 4*copyIntensity T^2 by positivity)
  linarith only [h1,mul_le_mul_of_nonneg_right hm (unfoldedLength_pos ht).le]

/-- Count dyadic widths whose relative shortage is at least η. -/
theorem middle_bad_card {T a η : ℝ} (ht : 1 < T) (ha : 0 < a) (hη : 0 < η) (N : ℕ) :
    (((Finset.range N).filter fun n => middleMass T (gapWidth a n) ≤
      (copyIntensity T^2-η)*gapWidth a n).card : ℝ) ≤
      (10*windowRatio T a + 4*copyIntensity T^2*(gapWidth a N-a)/unfoldedLength T)/η := by
  classical
  let bad := (Finset.range N).filter fun n =>
    middleMass T (gapWidth a n) ≤ (copyIntensity T^2-η)*gapWidth a n
  apply (le_div_iff₀ hη).mpr
  refine le_trans ?_ (middleShortage_chain ht ha N)
  have he : (bad.card:ℝ)*η = ∑ _n ∈ bad, η := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [he]
  apply le_trans (b := ∑ n ∈ bad, middleShortage T (gapWidth a n))
  · refine Finset.sum_le_sum fun n hn => ?_
    have hh := (div_le_iff₀ (gapWidth_pos ha n)).mpr (Finset.mem_filter.mp hn).2
    exact le_max_of_le_left (by linarith only [hh])
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => le_max_right _ _)

end RiemannResearch.Analysis.MontgomeryPositiveGap
