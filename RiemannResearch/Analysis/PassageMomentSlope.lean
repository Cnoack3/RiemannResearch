import RiemannResearch.Analysis.PassageMomentWindows
import RiemannResearch.Analysis.ActualGuthMaynardFixedStrip
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity

/-!
# The full range above 30/13

Source: Chapter 04 moment estimate, Sections 2 and 3. Use the repository's
uniform consequence of the fixed-abscissa Guth–Maynard input beyond 7/10.
Ingham supplies the complementary range. Near one, the separate near-unity
hypothesis absorbs the power allowance. All inputs are explicit.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine
namespace PassageMoment

open MeasureTheory Set

theorem slope_of_counts (hG : GuthMaynardDensityHypothesis) (hU : NearEdge)
    {a : ℝ} (ha : 30 / 13 < a) : Slope a := by
  have ha0 : 0 < a := by linarith
  obtain ⟨σ,B,P,hσ,hB,hP,H,hH,hd⟩ := hU
  let u := min (1-σ) ((a/(B+1))^2)
  have hσu : u ≤ 1-σ := min_le_left _ _
  have hu : 0 < u := lt_min (by linarith) (by positivity)
  have hub : B * Real.sqrt u ≤ a := by
    have h : Real.sqrt u ≤ a/(B+1) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,min_le_right _ _⟩
    nlinarith [(le_div_iff₀ (by positivity : 0 < B+1)).mp h, Real.sqrt_nonneg u]
  let ε := (a-30/13)*u
  have hε : 0 < ε := mul_pos (sub_pos.mpr ha) hu
  obtain ⟨C,hC,hg⟩ := uniform_guthMaynard_count hG hε
  obtain ⟨D,hD,hi⟩ := exists_ingham_littlewood_density_all_heights
  have hll : Tendsto (fun T => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ⟨P+4, by positivity, ?_⟩
  filter_upwards [hd, hg, eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hll.eventually_ge_atTop (Real.log C), hll.eventually_ge_atTop (Real.log D),
    hll.eventually_ge_atTop (Real.log H)] with T hnear hgm hT hL hc hd' hh
  intro ρ hρ
  have hg₀ := gap_pos hρ
  have hg₁ : gap ρ ≤ 1/2 := sub_le_self _ (abs_nonneg _)
  have hs : 1 - gap ρ ∈ Icc (1/2:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hTp : 0 < T := by linarith
  have hLp : 0 < Real.log T := by linarith
  have hllp := Real.log_nonneg hL
  have main (K q r : ℝ) (hp : 0 < K) (hk : Real.log K ≤ Real.log (Real.log T))
      (hq : q ≤ a * gap ρ) (hr : r ≤ P + 3) :
      K * T ^ q * Real.log T ^ r ≤
        Real.exp ((P+4)*Real.log (Real.log T) + a * Real.log T * gap ρ) := by
    rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLp]
    calc
      _ = Real.exp (Real.log K + Real.log T * q + Real.log (Real.log T) * r) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hq hLp.le, mul_le_mul_of_nonneg_left hr hllp])
  by_cases hsmall : gap ρ ≤ u
  · refine (hnear _ (show 1 - gap ρ ∈ Icc σ 1 from ⟨by linarith,by linarith⟩)).trans ?_
    rw [sub_sub_cancel]
    exact main H _ P hH hh (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hB).trans hub) hg₀.le)
      (by linarith)
  by_cases hright : gap ρ ≤ 3/10
  · have hq : guthMaynardExponent (1-gap ρ) ≤ 30/13 * gap ρ := by
      unfold guthMaynardExponent
      apply (div_le_iff₀ (by linarith : 0 < 3+5*(1-gap ρ))).mpr
      nlinarith [mul_nonneg hg₀.le (sub_nonneg.mpr hright)]
    have hqa : guthMaynardExponent (1-gap ρ) + ε ≤ a * gap ρ := by
      unfold ε
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (sub_pos.mpr ha).le]
    refine (hgm _ hs).trans ?_
    simpa using main C _ 0 hC hc hqa (by linarith)
  · refine (hi T hT _ hs).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans ?_)
    let q := 3 * (1 - (1 - gap ρ)) / (2 - (1 - gap ρ))
    have hq : q ≤ 30/13 * gap ρ := by
      unfold q
      apply (div_le_iff₀ (by linarith : 0 < 2-(1-gap ρ))).mpr
      nlinarith [mul_nonneg hg₀.le (sub_nonneg.mpr (le_of_not_ge hright))]
    have hqa : q ≤ a * gap ρ := hq.trans (mul_le_mul_of_nonneg_right ha.le hg₀.le)
    have hq1 : q ≤ 1 := by
      unfold q
      apply (div_le_iff₀ (by linarith : 0 < 2-(1-gap ρ))).mpr
      linarith
    rw [← mul_assoc D]
    exact main D q (2+q) hD hd' hqa (by linarith)

theorem many_of_limit (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    (hG : GuthMaynardDensityHypothesis) (hU : NearEdge)
    (hv : BellottiKorobovVinogradovCount) (hw : BellottiBoundedEdgeCount)
    (hn : Tendsto n atTop atTop) {κ : ℝ} (hκ : 30 / 13 < κ)
    (hk : Tendsto (fun T => p T * top (n T) / Real.log T) atTop (𝓝 κ)) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ a : ℝ in atTop,
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc a (a + Real.log 2) ∧
        Real.log 2 / 2 ≤ volume.real E ∧
        ∀ t ∈ E, let T := height t
                 rate o (n T) T (p T) ≤
                   1/2 - Real.log T / (p T * top (n T)) - c * width T := by
  obtain ⟨a,ha,ha'⟩ := exists_between hκ
  obtain ⟨k,hk₀,hk'⟩ := exists_between ha'
  apply many_moment_bounds o n p (by linarith : 0 < a) hk₀ (by linarith)
    (slope_of_counts hG hU ha) hU hv hw hn
  filter_upwards [hk.eventually (le_mem_nhds hk'), eventually_gt_atTop (1:ℝ)] with T h hT
  exact (le_div_iff₀ (Real.log_pos hT)).mp h

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
