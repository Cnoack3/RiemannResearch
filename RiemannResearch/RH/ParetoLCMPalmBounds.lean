import RiemannResearch.RH.ParetoNaturalLCMTraceBudget
import RiemannResearch.RH.ParetoLegalCriticalPalmDiagonal
import RiemannResearch.RH.ParetoResiduePalmUniform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # One-sided estimates for the running-LCM reduced-Palm deficit

Source: To Be Proven, “The reduced-Palm trace deficit and RH”.
The pointwise upper estimate applies to every critical anchor and every
period satisfying the displayed numerical bounds. Only lower estimates
on centered integer intervals are needed for the full bounded-window limit.
The off-line detection implication remains open.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexOrder
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)

theorem legal_le_palm_diagonal {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (N : ℕ) (x : ℝ) :
    legalQuotientDiagonal N c x ≤ (palmAtOrigin (unfoldedResidueKernel N c) x x).re := by
  have h := (actualLegalSample_le_reducedPalm N c hz (fun _ : Unit => x)).diag_nonneg
    (i := ())
  have hr := (RCLike.nonneg_iff.mp h).1
  change 0 ≤ (palmAtOrigin (unfoldedResidueKernel N c) x x - legalClassKernel N c x x).re at hr
  rwa [Complex.sub_re, legalClassKernel_diag_eq_legalQuotientDiagonal, sub_nonneg] at hr

/-- A finite upper bound for the full legal diagonal, with multiplicity unrestricted. -/
theorem legal_diagonal_le_reduced_sine_add_error {N : ℕ} {c R x : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0) (hL : 1 ≤ Real.log ((N : ℝ) + 1))
    (hx : |x| ≤ R) (he : residueWindowError N c R ≤ 1 / 2) :
    legalQuotientDiagonal N c x ≤
      1 - Real.sinc (Real.pi * x) ^ 2 + 8 * residueWindowError N c R := by
  have h (u v : ℝ) :
      Tendsto (fun j : ℕ => unfoldedResidueKernel j 0 u v) atTop (𝓝 (residueSine u v)) :=
    unfoldedResidueKernel_tendsto id tendsto_id 0 u v
  have hp : Tendsto (fun j : ℕ => palmAtOrigin (unfoldedResidueKernel j 0) x x)
      atTop (𝓝 (palmAtOrigin residueSine x x)) :=
    (h x x).sub (((h x 0).mul (h 0 x)).div (h 0 0) (by simp))
  have hid := tendsto_nhds_unique hp
    (unfoldedResidueKernel_palm_diag_tendsto id tendsto_id 0 x)
  have hb := unfoldedPalm_window_error hL hx hx he
  rw [hid] at hb
  have hu := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hb)
  rw [Complex.sub_re, Complex.ofReal_re] at hu
  exact (legal_le_palm_diagonal hz N x).trans (by linarith only [hu])

/-- At a simple critical zero, the explicit inverse-Gram budget cannot exceed
the required limit by any fixed positive amount, even pointwise on a compact set. -/
theorem lcm_simple_zero_budget_upper {c : ℝ}
    (hord : analyticOrderAt riemannZeta (criticalPoint c) = 1)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, |x| ≤ R →
      simpleZeroCoefficient c * simpleZeroBudget j c x ≤
        1 - Real.sinc (Real.pi * x) ^ 2 + ε := by
  have hz : riemannZeta (criticalPoint c) = 0 := by
    by_contra hn
    have h0 : analyticOrderAt riemannZeta (criticalPoint c) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hn)
    rw [hord] at h0
    exact one_ne_zero h0
  have hlog : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
      (compositeIndex j : ℝ) + 1 by linarith)
      (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  have he := residueWindowError_tendsto compositeIndex_tendsto
    (c := fun _ => c) (fixedCenter_sublog compositeIndex_tendsto c) R
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    he.eventually (gt_mem_nhds (show 0 < ε / 16 by linarith)),
    lcm_simple_zero_remainder_uniform hord R hR (ε / 2) (half_pos hε)] with j hj hs he' hr
  intro x hx
  have hu := legal_diagonal_le_reduced_sine_add_error hz hj hx hs.le
  have hl := hr x hx
  rw [Real.norm_eq_abs, abs_le] at hl
  linarith only [hu, hl.1, he']

/-- The actual integrated deficit on the full-divisor tower with period lcm(1,…,j+4). -/
def lcmPalmDeficit (j : ℕ) (c : ℝ) (W : Set ℝ) : ℝ :=
  ∫ x in W, (palmAtOrigin (unfoldedResidueKernel (compositeIndex j) c) x x).re -
    legalQuotientDiagonal (compositeIndex j) c x

theorem lcmPalmDeficit_eq {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R)
    (j : ℕ) (c : ℝ) :
    lcmPalmDeficit j c W =
      (∫ x in W, (palmAtOrigin (unfoldedResidueKernel (compositeIndex j) c) x x).re) -
        ∫ x in W, legalQuotientDiagonal (compositeIndex j) c x :=
  integral_sub ((continuous_unfoldedPalm_diag _ _).continuousOn.integrableOn_Icc.mono_set hsub)
    ((integrableOn_legalQuotientDiagonal_Icc _ _ _ _).mono_set hsub)

/-- Positivity turns lower bounds on the centered integer intervals into
the entire bounded Borel family. No simplicity hypothesis is needed. -/
theorem lcmPalmDeficit_iff_integer_lower {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0) :
    (∀ (W : Set ℝ) (R : ℝ), MeasurableSet W → W ⊆ Icc (-R) R →
      Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 0)) ↔
    ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop,
      (∫ x in Icc (-(n : ℝ)) n, 1 - Real.sinc (Real.pi * x) ^ 2) - ε ≤
        ∫ x in Icc (-(n : ℝ)) n, legalQuotientDiagonal (compositeIndex j) c x := by
  have hpos (j : ℕ) : 0 < compositeIndex j := by
    have := compositePeriod_ge j
    dsimp [compositeIndex]
    omega
  have hPalm (n : ℕ) := unfoldedPalm_set_trace_tendsto compositeIndex
    compositeIndex_tendsto hpos c (Icc (-(n : ℝ)) n) measurableSet_Icc (Subset.refl _)
  constructor
  · intro ht n ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hPalm n)) (ε / 2) (half_pos hε),
      (ht _ n measurableSet_Icc (Subset.refl _)).eventually (gt_mem_nhds (half_pos hε))]
      with j hu hd
    rw [Real.dist_eq, abs_lt] at hu
    rw [lcmPalmDeficit_eq (Subset.refl (Icc (-(n : ℝ)) n))] at hd
    linarith only [hu.1, hd]
  · intro hl W R _ hsub
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hWn : W ⊆ Icc (-(n : ℝ)) n := hsub.trans (Icc_subset_Icc (neg_le_neg hn.le) hn.le)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hPalm n)) (ε / 2) (half_pos hε),
      hl n (ε / 2) (half_pos hε)] with j hu hlow
    have hnn (x : ℝ) := sub_nonneg.mpr (legal_le_palm_diagonal hz (compositeIndex j) x)
    have hmono : lcmPalmDeficit j c W ≤ lcmPalmDeficit j c (Icc (-(n : ℝ)) n) :=
      setIntegral_mono_set
        (((continuous_unfoldedPalm_diag _ _).sub
          (continuous_legalQuotientDiagonal _ _)).continuousOn.integrableOn_Icc)
        (Eventually.of_forall hnn) (Eventually.of_forall fun x => @hWn x)
    rw [lcmPalmDeficit_eq (Subset.refl (Icc (-(n : ℝ)) n))] at hmono
    rw [Real.dist_eq, abs_lt] at hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (show 0 ≤ lcmPalmDeficit j c W from integral_nonneg hnn)]
    linarith only [hu.2, hlow, hmono]

end RiemannResearch.RH.Pareto.SparseComposite
