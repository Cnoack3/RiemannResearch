import RiemannResearch.Analysis.FZResonanceCells
import RiemannResearch.Analysis.FZCappedSubunit
import RiemannResearch.Analysis.FZFejerSecants
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# A lower bound for the triangular spectral integral

Use the flat reference on the central interval and one small interval
per integer in the remaining band. The pointwise Landau error is
squared only after fixing a slack parameter. Multiplicities are retained.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MarkedFourierTail

private theorem pack_integrals {a b : ℝ} {l u f : ℕ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : Continuous g) (hg' : ∀ x ∈ Icc a b, 0 ≤ g x)
    (N : ℕ) (hr : ∀ n, 1 < n → n ≤ N → a ≤ l n ∧ l n ≤ u n ∧ u n ≤ b)
    (hd : ∀ m n, 1 < m → m < n → n ≤ N → u m ≤ l n)
    (hf : ∀ n, 1 < n → n ≤ N → f n ≤ ∫ x in l n..u n, g x) :
    ∑ n ∈ Finset.Ioc 1 N, f n ≤ ∫ x in a..b, g x := by
  have aux (m : ℕ) (hm : m ≤ N) (z : ℝ) (hz : a ≤ z) (hz' : z ≤ b)
      (hu : ∀ n, 1 < n → n ≤ m → u n ≤ z) :
      ∑ n ∈ Finset.Ioc 1 m, f n ≤ ∫ x in a..z, g x := by
    induction m generalizing z with
    | zero =>
      rw [Finset.Ioc_eq_empty_of_le (by decide : (0:ℕ) ≤ 1),Finset.sum_empty]
      exact intervalIntegral.integral_nonneg hz fun x hx => hg' x ⟨hx.1,hx.2.trans hz'⟩
    | succ m ih =>
      by_cases hm' : 1 ≤ m
      · have hn : 1 < m+1 := by omega
        obtain ⟨ha,hl,hb⟩ := hr _ hn hm
        have ih' := ih (by omega) _ ha (hl.trans hb)
          (fun n hn' hnm => hd n _ hn' (by omega) hm)
        have h₁ := add_le_add ih' (hf _ hn hm)
        rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)] at h₁
        rw [Finset.sum_Ioc_succ_top hm']
        have h₂ := intervalIntegral.integral_nonneg (μ:=volume) (f:=g) (hu _ hn le_rfl)
          (fun x hx => hg' x ⟨(ha.trans hl).trans hx.1,hx.2.trans hz'⟩)
        exact (le_add_of_le_of_nonneg h₁ h₂).trans_eq
          (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
            (hg.intervalIntegrable _ _))
      · rw [Finset.Ioc_eq_empty_of_le (by omega : m+1 ≤ 1),Finset.sum_empty]
        exact intervalIntegral.integral_nonneg hz fun x hx => hg' x ⟨hx.1,hx.2.trans hz'⟩
  exact aux N le_rfl b hab le_rfl (fun n hn he => (hr _ hn he).2.2)

theorem central_lower {T η : ℝ} (ht : 1 < T) (he : 0 < η) :
    captured (flatBandMass T * centerRadius T) ≤
      (1+η)*(∫ x in (0:ℝ)..centerRadius T, foldedZeroPower T x) +
      (1+1/η)*centralResidual T := by
  let B := centerRadius T
  let F := flatBandAmplitude T
  let A := fun x => ordinateSum T (x*Real.log T)
  have hB : 0 ≤ B := by unfold B centerRadius; positivity
  have hD := flatBandMass_pos ht
  have hf : Continuous F := continuous_flatBandAmplitude T
  have ha : Continuous A := flatProjected_continuous T
  have hi : IntervalIntegrable (fun x => ‖A x‖^2) volume (-B) B :=
    (ha.norm.pow 2).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun x => ‖A x - F x‖^2) volume (-B) B :=
    ((ha.sub hf).norm.pow 2).intervalIntegrable _ _
  have hu : (∫ x in (-B)..B, ‖F x‖^2) ≤
      ∫ x in (-B)..B, (1+η)*‖A x‖^2 + (1+1/η)*‖A x - F x‖^2 := by
    refine intervalIntegral.integral_mono_on (neg_le_self hB)
      ((hf.norm.pow 2).intervalIntegrable _ _) ((hi.const_mul _).add (hr.const_mul _)) ?_
    intro x _
    exact square_error he (norm_nonneg _) (by
      simpa only [sub_sub_cancel] using norm_sub_le (A x) (A x-F x)) le_rfl
  simp only [F,flatBandAmplitude_norm_sq ht] at hu
  rw [captured_rescale hD,intervalIntegral.integral_add (hi.const_mul _) (hr.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hu
  rw [central_identity,centralResidual,← mul_div_assoc (1+η),← mul_div_assoc (1+1/η),← add_div,
    le_div_iff₀ hD,mul_comm _ (flatBandMass T)]
  exact hu

theorem folded_positive {T : ℝ} (ht : 1 < T) (x : ℝ) : 0 ≤ foldedZeroPower T x := by
  rw [fold_power]
  exact div_nonneg (by positivity) (flatBandMass_pos ht).le

def tailCost (C T r η : ℝ) :=
  2*(1+1/η)*(landauCost C T r ^ 2 / flatBandMass T)

theorem packed_lower (hRH : RiemannHypothesis) {b r η : ℝ}
    (hb : 0 < b) (hbr : b < r) (hr : r < 1) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      2 * captured (flatBandMass T * cellWidth T r) * coeffTotal T b ≤
        (1+η)*(∫ x in (centerRadius T)..r, (r-x) * foldedZeroPower T x) +
        (r-centerRadius T)*tailCost C T r η := by
  obtain ⟨C,_,h⟩ := resonance_reverse hRH
  have hr' := hb.trans hbr
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 4,
    (cellWidth_zero hr').eventually_le_const (sub_pos.mpr hbr),
    centerRadius_zero.eventually_le_const hr'] with T ht hL hw hc
  have hD := flatBandMass_pos ht
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have hd : 0 < cellWidth T r := by unfold cellWidth; positivity
  have hc' : 0 < centerRadius T := by unfold centerRadius; positivity
  let g := fun x => (1+η)*((r-x)*foldedZeroPower T x) + tailCost C T r η
  have hg₀ : Continuous (fun x => (1+η)*((r-x)*foldedZeroPower T x)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul (folded_continuous T))
  have hg : Continuous g := hg₀.add continuous_const
  have hg' : ∀ x ∈ Icc (centerRadius T) r, 0 ≤ g x := by
    intro x hx
    unfold g tailCost
    have hfp := folded_positive ht x
    have hsp := sub_nonneg.mpr hx.2
    positivity
  have hj : (∫ x in (centerRadius T)..r, g x) =
      (1+η)*(∫ x in (centerRadius T)..r, (r-x) * foldedZeroPower T x) +
      (r-centerRadius T)*tailCost C T r η := by
    unfold g
    rw [intervalIntegral.integral_add (hg₀.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  rw [← hj,coeffTotal,Finset.mul_sum]
  refine pack_integrals (l:=fun n => cellCenter T n - cellWidth T r)
    (u:=fun n => cellCenter T n + cellWidth T r) hc hg hg' _ ?_ ?_ ?_
  · intro n hn hn'
    obtain ⟨h₁,_,h₂⟩ := cell_range ht hL hr' hw hn hn'
    exact ⟨h₁,by linarith,h₂⟩
  · intro m n hm hmn hn
    exact cell_order ht (Nat.zero_lt_of_lt hm) hmn
      ((cell_range ht hL hr' hw (hm.trans hmn) hn).2.1.trans hbr.le)
  intro n hn hn'
  obtain ⟨h₁,h₂,h₃⟩ := cell_range ht hL hr' hw hn hn'
  have hn₀ := Nat.zero_lt_of_lt hn
  have hy := h₂.trans hbr.le
  have hnr : Real.log n ≤ r * Real.log T := (div_le_iff₀ hl).mp hy
  have hi : Continuous (fun x => (b-cellCenter T n)*resonance T x n ^ 2) := by
    simp_rw [resonance_square ht _ hn₀,flatTent_eq_sinc]
    fun_prop
  have hcell : (∫ x in (cellCenter T n - cellWidth T r)..(cellCenter T n + cellWidth T r),
      2*((b-cellCenter T n)*resonance T x n ^ 2)/flatBandMass T) ≤
      ∫ x in (cellCenter T n - cellWidth T r)..(cellCenter T n + cellWidth T r), g x := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (((continuous_const.mul hi).div_const _).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) ?_
    intro x hx
    have hxr := hx.2.trans h₃
    have hnear := cell_near ht hn₀ hy hxr
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    have hrev := h ht (by linarith) ⟨h₁.trans hx.1,hxr⟩ hr.le hn hnr hnear
    have hnn : 0 ≤ resonance T x n := by
      unfold resonance
      exact mul_nonneg (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (by positivity)) (norm_nonneg _)) (Real.exp_pos _).le
    have hsq := square_error he hnn hrev le_rfl
    have hmain : b-cellCenter T n ≤ r-x := by linarith [hx.2]
    have herr : b-cellCenter T n ≤ 1 := by linarith
    have hi₁ := mul_le_mul_of_nonneg_right hmain
      (show 0 ≤ (1+η)*‖ordinateSum T (x*Real.log T)‖^2 by positivity)
    have hi₂ := mul_le_mul_of_nonneg_right herr
      (show 0 ≤ (1+1/η)*landauCost C T r ^ 2 by positivity)
    have htot := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr h₂)
    unfold g tailCost
    rw [fold_power]
    simp only [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hi₁,hi₂,htot]) hD.le
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    cell_integral ht b hn₀] at hcell
  refine le_trans (le_of_eq ?_) hcell
  field_simp

end RiemannResearch.Analysis.AnnularPairs
