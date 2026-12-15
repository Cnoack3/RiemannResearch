import RiemannResearch.Analysis.MicroscopicRankDilation
import Mathlib.Tactic

/-! # The high-frequency GUE2 inequality on fixed neighbor ranks

The order of quantifiers is important. Each fixed rank cutoff may have
its own height threshold. There is no rate hypothesis in the cutoff.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap
open MicroscopicRankCover VerticalDisk DyadicGapVarianceDuality DyadicAnchoredSinePairs

/-- A quantitative bound for the actual signed high-frequency dilation.
The epsilon accounts only for the existing trace comparison. -/
theorem highDilation_rank_approximation {Q : ℝ} (hq : 0 < Q) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ Q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J →
        -ε ≤ highDilation T r - rankDilation T r J ∧
        highDilation T r - rankDilation T r J ≤ C*r/(J:ℝ)^p + ε := by
  obtain ⟨C,hC,h⟩ := dilation_rank_tail hq p
  refine ⟨C,hC,?_⟩
  intro r hr hrq ε he
  filter_upwards [h,(Metric.tendsto_nhds.mp (dilation_transfer hr)) ε he] with T h ht
  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  intro J hj
  obtain ⟨ha,hb⟩ := h r hr.le hrq J hj
  constructor <;> linarith only [ha,hb,ht.1,ht.2]

def FixedRankUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε

theorem highDilationUpper_iff_fixedRankUpper : HighDilationUpper ↔ FixedRankUpper := by
  constructor
  · intro h r hr J hj ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨C,_,hh⟩ := highDilation_rank_approximation hp 1
    filter_upwards [h r hr _ (half_pos he),hh r hp le_rfl _ (half_pos he)] with T hu ht
    change highDilation T r ≤ ε/2 at hu
    linarith only [hu,(ht J hj).1]
  · intro h r hr ε he
    have hp : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨C,hC,hh⟩ := highDilation_rank_approximation hp 1
    obtain ⟨J,hJ⟩ := exists_nat_gt (C*(r:ℝ)/(ε/3))
    have hj0 : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hJ
    have hj : 0 < J := by exact_mod_cast hj0
    have hj' : C*(r:ℝ)/(J:ℝ) ≤ ε/3 := by
      apply (div_le_iff₀ hj0).mpr
      linarith only [(div_lt_iff₀ (by positivity : 0 < ε/3)).mp hJ]
    filter_upwards [h r hr J hj (ε/3) (by positivity),
      hh r hp le_rfl (ε/3) (by positivity)] with T hu ht
    have hs := (ht J hj).2
    rw [pow_one] at hs
    change highDilation T r ≤ ε
    linarith only [hu,hs,hj']

theorem dyadicGUE2_iff_fixedRankUpper : DyadicGUE2 ↔ FixedRankUpper :=
  dyadicGUE2_iff_highDilationUpper.trans highDilationUpper_iff_fixedRankUpper

private theorem row_le {h : ℝ} (hh : 0 ≤ h) (x : ℕ → ℝ) (n i J : ℕ) :
    (∑ j ∈ Finset.range n, if j ≤ i+J ∧ i ≤ j+J then pairWeight h (x i) (x j) else 0) ≤
      (2*(J:ℝ)+1)*h := by
  let S := (Finset.range n).filter fun j => j ≤ i+J ∧ i ≤ j+J
  have hs : S ⊆ Finset.Icc (i-J) (i+J) := by
    intro j hj
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,h1⟩
  have hc : S.card ≤ 2*J+1 := by
    apply (Finset.card_le_card hs).trans
    rw [Nat.card_Icc]
    omega
  rw [← Finset.sum_filter]
  have hle : (S.card:ℝ) ≤ 2*(J:ℝ)+1 := by exact_mod_cast hc
  calc
    _ ≤ ∑ _j ∈ S, h := Finset.sum_le_sum fun j _ => (pairWeight_bounds hh _ _).2
    _ = (S.card:ℝ)*h := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hh

theorem rankDilation_le {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) :
    rankDilation T r J ≤ (2*(J:ℝ)+1)*unfoldedWindowMean T r - sineDilation r := by
  have hh := div_nonneg hr (div_nonneg (Real.log_pos ht).le (show 0 ≤ 2*Real.pi by positivity))
  unfold rankDilation unfoldedWindowMean
  refine sub_le_sub ?_ le_rfl
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply le_trans (Finset.sum_le_sum fun i _ => row_le hh (cutoffOrdinate T) (Ncount 0 T) i J)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
