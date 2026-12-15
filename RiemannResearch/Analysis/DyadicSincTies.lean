import RiemannResearch.Analysis.PalmDilation
import RiemannResearch.Analysis.CoarseDyadicAnchorLoss
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adjacent ties tested by a dilated squared sinc

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2, weaker target for density one. We keep the order of
the two limits explicit, including a separate moving-scale equivalence.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnchoredPrimeStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap
open DyadicFirstGapContour PalmDilation AriasRodgersHeight

def sincTotal (k : ℕ) (q : ℝ) :=
  ∑ j ∈ Finset.range (size k), PalmDilation.sample (gap (2^k) (start k+j)) q

theorem ties_le_sincTotal (k : ℕ) (q : ℝ) : (ties k : ℝ) ≤ sincTotal k q := by
  rw [ties,block,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mark_eq]
  split_ifs with h
  · unfold PalmDilation.sample
    simp [gap,zero_gap_of_skipped h]
  · rw [Nat.cast_zero]
    exact (sample_bounds _ _).1

theorem sincTotal_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (sincTotal k) atTop (𝓝 (ties k : ℝ)) := by
  rw [ties,block,Nat.cast_sum]
  apply tendsto_finsetSum
  intro j _
  rw [mark_eq]
  split_ifs with h
  · unfold PalmDilation.sample
    simp [gap,zero_gap_of_skipped h]
  · have hl : ordinate (start k+j) < ordinate (start k+j+1) := by
      exact lt_of_not_ge fun hh => h ((ordinate_le_iff_count _ _).mp hh)
    have hg : 0 < gap (2^k) (start k+j) :=
      mul_pos (DyadicAnchoredSinePairs.scale_pos (one_lt_pow₀ (by norm_num) hk.ne'))
        (sub_pos.mpr hl)
    have hf : Tendsto (fun q => Real.pi * (gap (2^k) (start k+j)*q)) atTop atTop :=
      (tendsto_id.const_mul_atTop hg).const_mul_atTop Real.pi_pos
    have hh : Tendsto (fun u => Real.sinc u) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_id.const_div_atTop 1)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      rw [Real.norm_eq_abs, Real.sinc_of_ne_zero hu.ne',abs_div,abs_of_pos hu]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu.le
    unfold PalmDilation.sample
    simpa only [Function.comp_apply,Nat.cast_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      using (hh.comp hf).pow 2

theorem density_iff_moving_sinc :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ q : ℝ, 1 ≤ q ∧ sincTotal k q ≤ ε * size k := by
  rw [← coarse_probe_iff_simple,coarse_probe_iff_ties]
  constructor
  · intro h ε he
    filter_upwards [h _ (half_pos he),eventually_gt_atTop 0] with k ht hk
    by_cases hs : size k = 0
    · exact ⟨1,le_rfl,by simp [sincTotal,hs]⟩
    have hpos : (0:ℝ) < size k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hlt : (ties k:ℝ) < ε * size k := ht.trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hpos)
    exact ((eventually_ge_atTop (1:ℝ)).and
      (((sincTotal_limit hk).eventually_lt_const hlt).mono fun _ h => h.le)).exists
  · intro h ε he
    filter_upwards [h _ he] with k ht
    obtain ⟨q,_,hq⟩ := ht
    exact (ties_le_sincTotal k q).trans hq

/-- An unbounded sequence of *fixed* dilations satisfying the comparison
in (8) is sufficient. -/
theorem density_of_fixed_sinc
    (h : ∀ R : ℝ, ∃ q ≥ R, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      sincTotal k q ≤ (1 / (6*q^2) + ε) * size k) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) := by
  apply density_iff_moving_sinc.mpr
  intro ε he
  obtain ⟨q,hq,hh⟩ := h (max 1 (2/ε))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  have hb : 1 / (6*q^2) ≤ ε/2 := by
    have hq' : 0 < q := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 6*q^2)]
    have h₃ := (div_le_iff₀ he).mp h₂
    nlinarith [mul_le_mul_of_nonneg_left (show q ≤ 6*q^2 by nlinarith) he.le]
  filter_upwards [hh _ (half_pos he)] with k hk
  exact ⟨q,h₁,hk.trans (mul_le_mul_of_nonneg_right
    (show 1/(6*q^2)+ε/2 ≤ ε by linarith) (Nat.cast_nonneg _))⟩

end RiemannResearch.Analysis.AnchoredPrimeStopLoss
