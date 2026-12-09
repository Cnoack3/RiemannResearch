import RiemannResearch.Analysis.PrimeGramSharp

/-! # Joint and normalized prime frequency CDFs with explicit discrepancy -/
noncomputable section
open Set Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

private theorem cdf_nonneg_of_cutoff {T : ℝ} (ht : 1 < T) (x : ℝ) : 0 ≤ cdf T x :=
  Finset.sum_nonneg fun n _ ↦ by split <;> first | exact row_weight_nonneg ht n | exact le_rfl

/-- Normalizing the frequency measure preserves the same Kolmogorov bound,
even when the total mass is small. -/
theorem normalized_frequency_cdf {T v : ℝ} (ht : 1 < T) (hv : v ∈ Icc (0:ℝ) 1)
    (hm : 0 < moment T 0) : |cdf T v / moment T 0 - v| ≤ 2/Real.log T := by
  let M := moment T 0
  let f := cdf T v
  have h₁ := prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at h₁
  have hf := prime_cdf_one_sided ht v hv
  have hp := cdf_nonneg_of_cutoff ht v
  have hfM : f ≤ M := (monotone_cdf ht hv.2).trans_eq (cdf_one ht)
  have hM : M ≤ 1 := sub_nonneg.mp h₁.1
  have hh : f / M ≤ 1 := (div_le_one hm).mpr hfM
  have hd : f / M * M = f := div_mul_cancel₀ _ hm.ne'
  have hl := mul_le_mul_of_nonneg_left hM (div_nonneg hp hm.le)
  have hu := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hM)
  change |f/M-v| ≤ _
  change 0 ≤ v-f ∧ v-f ≤ _ at hf
  have hE : 1-M ≤ 2/Real.log T := h₁.2
  exact abs_le.mpr ⟨by nlinarith only [hl,hd,hf.2],by nlinarith only [hu,hd,hf.1,hE]⟩

theorem joint_frequency_cdf {T u v : ℝ} (ht : 1 < T) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ u*v-cdf T u*cdf T v ∧
    u*v-cdf T u*cdf T v ≤ (2/Real.log T)*(u+v) := by
  have ha := prime_cdf_one_sided ht u hu
  have hb := prime_cdf_one_sided ht v hv
  have hf := cdf_nonneg_of_cutoff ht v
  have hE := div_nonneg (by norm_num : 0 ≤ (2:ℝ)) (Real.log_pos ht).le
  constructor
  · exact sub_nonneg.mpr (mul_le_mul (sub_nonneg.mp ha.1) (sub_nonneg.mp hb.1) hf hu.1)
  · have h₀ := mul_le_mul_of_nonneg_left hb.2 hu.1
    have h₁ := mul_le_mul_of_nonneg_right ha.2 hf
    have h₂ := mul_le_mul_of_nonneg_left (sub_nonneg.mp hb.1) hE
    nlinarith only [h₀,h₁,h₂]

theorem prime_opposite_cell {T u v : ℝ} (ht : 1 < T) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    -(2/Real.log T*(u+1-v)) ≤ cdf T u*(moment T 0-cdf T v)-u*(1-v) ∧
    cdf T u*(moment T 0-cdf T v)-u*(1-v) ≤ 2/Real.log T*u := by
  have hm := prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at hm
  have ha := prime_cdf_one_sided ht u hu
  have hb := prime_cdf_one_sided ht v hv
  exact cdf_cell (div_nonneg (by norm_num) (Real.log_pos ht).le) (cdf_nonneg_of_cutoff ht u)
    (by linarith) (by linarith) hv.2 (by linarith) (by linarith) (by linarith) (by linarith)

end RiemannResearch.Analysis.PrimeGramCurvature
