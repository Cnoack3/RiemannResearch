import RiemannResearch.Probability.WindowTraceDeterminantComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thinned void differences divided by their thinning parameter

The DPP Atlas uses one interior thinning to detect a spatial trace deficit.
Dividing by the thinning parameter also permits thinnings tending to zero.
The two estimates below hold at finite rank, including varying dimensions.
-/

noncomputable section
open Matrix RHLinalg Finset Filter
open scoped ComplexOrder BigOperators Topology
namespace RiemannResearch.WindowComparison

theorem normalized_thinning_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Mat ι} (hA : A.PosSemidef) (hQ : Q.PosSemidef)
    (hAQ : (Q-A).PosSemidef) (hI : (1-Q).PosSemidef)
    {q b C : ℝ} (hq : 0 < q) (hqb : q ≤ b) (hb : b < 1) (hC : rtrace Q ≤ C) :
    (1-b)^C * rtrace (Q-A) ≤ (thinnedVoidDet A q - thinnedVoidDet Q q) / q ∧
    (thinnedVoidDet A q - thinnedVoidDet Q q) / q ≤ rtrace (Q-A) := by
  have hq1 : q < 1 := hqb.trans_lt hb
  have hQ0 : 0 ≤ rtrace Q := by
    rw [rtrace_eq_sum_eigenvalues hQ.isHermitian]
    exact sum_nonneg fun i _ => hQ.eigenvalues_nonneg i
  have hg : 0 ≤ rtrace (Q-A) := by
    rw [rtrace_eq_sum_eigenvalues hAQ.isHermitian]
    exact sum_nonneg fun i _ => hAQ.eigenvalues_nonneg i
  have hlo : (1-b)^C ≤ thinnedVoidDet Q q :=
    ((Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hb)
      (sub_le_self _ (hq.le.trans hqb)) hC).trans
      (Real.rpow_le_rpow (sub_nonneg.mpr hb.le) (sub_le_sub_left hqb 1) hQ0)).trans
      (one_sub_rpow_rtrace_le_thinnedVoidDet hQ hI hq.le hq1)
  have h := thinnedVoidDet_trace_gap_bounds hA hQ hAQ hI (q := q) ⟨hq.le, hq1.le⟩
  constructor
  · apply (le_div_iff₀ hq).mpr
    calc
      (1-b)^C * rtrace (Q-A) * q ≤ thinnedVoidDet Q q * rtrace (Q-A) * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hg) hq.le
      _ = q * thinnedVoidDet Q q * rtrace (Q-A) := by ring
      _ ≤ _ := h.1
  · exact (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using h.2)

/-- First-order trace recovery with a uniform finite-rank remainder. For
q tending to zero this detects every bounded trace gap, including positive limits. -/
theorem thinning_slope_error {ι : Type*} [Fintype ι] [DecidableEq ι] {A Q : Mat ι}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef) (hAQ : (Q-A).PosSemidef)
    (hI : (1-Q).PosSemidef) {q : ℝ} (hp : 0 < q) (hq : q ≤ 1) :
    0 ≤ rtrace (Q-A) - (thinnedVoidDet A q - thinnedVoidDet Q q)/q ∧
    rtrace (Q-A) - (thinnedVoidDet A q - thinnedVoidDet Q q)/q ≤ q*rtrace Q*rtrace (Q-A) := by
  have hg : 0 ≤ rtrace (Q-A) := by
    rw [rtrace_eq_sum_eigenvalues hAQ.isHermitian]
    exact sum_nonneg fun i _ => hAQ.eigenvalues_nonneg i
  have h := thinnedVoidDet_trace_gap_bounds hA hQ hAQ hI (q := q) ⟨hp.le,hq⟩
  have h0 := thinnedVoidDet_trace_gap_bounds (A := (0 : Mat ι)) Matrix.PosSemidef.zero hQ
    (by simpa using hQ) hI (q := q) ⟨hp.le,hq⟩
  have h1 : 1-thinnedVoidDet Q q ≤ q*rtrace Q := by
    simpa [thinnedVoidDet] using h0.2
  have lo : thinnedVoidDet Q q*rtrace (Q-A) ≤ (thinnedVoidDet A q-thinnedVoidDet Q q)/q :=
    (le_div_iff₀ hp).mpr (by linarith only [h.1])
  have hi := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h.2)
  exact ⟨sub_nonneg.mpr hi, by nlinarith only [lo, mul_le_mul_of_nonneg_right h1 hg]⟩

/-- No positive lower bound is imposed on the sequence of thinnings. -/
theorem normalized_thinning_tendsto_iff {n : ℕ → ℕ}
    {A Q : (j : ℕ) → Mat (Fin (n j))} {q : ℕ → ℝ} {b C : ℝ}
    (hb : b < 1) (hdata : ∀ᶠ j in atTop, (A j).PosSemidef ∧ (Q j).PosSemidef ∧
      (Q j - A j).PosSemidef ∧ (1 - Q j).PosSemidef ∧
      0 < q j ∧ q j ≤ b ∧ rtrace (Q j) ≤ C) :
    Tendsto (fun j => (thinnedVoidDet (A j) (q j) - thinnedVoidDet (Q j) (q j)) / q j)
        atTop (𝓝 0) ↔ Tendsto (fun j => rtrace (Q j - A j)) atTop (𝓝 0) := by
  let k := (1-b)^C
  have hk : 0 < k := Real.rpow_pos_of_pos (sub_pos.mpr hb) C
  have hbounds := hdata.mono fun j h =>
    normalized_thinning_bounds h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hb h.2.2.2.2.2.2
  have hg : ∀ᶠ j in atTop, 0 ≤ rtrace (Q j-A j) := hdata.mono fun j h => by
    rw [rtrace_eq_sum_eigenvalues h.2.2.1.isHermitian]
    exact sum_nonneg fun i _ => h.2.2.1.eigenvalues_nonneg i
  constructor
  · intro hd
    have hu := hd.div_const k
    simp only [zero_div] at hu
    apply squeeze_zero' hg _ hu
    filter_upwards [hbounds] with j hj
    exact (le_div_iff₀ hk).mpr ((mul_comm _ _).le.trans hj.1)
  · intro ht
    apply squeeze_zero' _ (hbounds.mono fun j h => h.2) ht
    filter_upwards [hg, hbounds] with j hj h
    exact (mul_nonneg hk.le hj).trans h.1

end RiemannResearch.WindowComparison
