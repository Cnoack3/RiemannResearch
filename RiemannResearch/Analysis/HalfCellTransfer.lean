import RiemannResearch.Analysis.HalfCellHighMode
import RiemannResearch.Analysis.HalfCellSpectrum
import RiemannResearch.Analysis.PrescribedHardyDescendants
import RiemannResearch.Analysis.UnitSixMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first separated half-cell score

The paper certificate bounds the score for two prescribed cells of width
one half and separation one. Here we prove the numerical threshold in
the fixed-cell criterion, the alias correction inequality, and the transfer
to the expected score. See THEOREM_CATALOG_SIX_MOMENT_20261226.md for
the scope of the Fourier estimates.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy

open RiemannResearch.Analysis.HalfCellSpectrum

theorem half_cost :
    5921 / 250000 < (spectralNumerator : ℝ) / (264 * 10^12) -
      (502 / 1000) * (987 / 100) / 6 * (1 / 88^2 + 4 / 173^2) := by
  rw [cost_exact]
  norm_num

theorem half_target : 1 / 8 - 1 / Real.pi^2 < 5921 / 250000 := by
  have hpi := Real.pi_lt_d4
  have hp := Real.pi_pos
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  nlinarith

theorem half_alias {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ 1 / 2) :
    (1 + v) ^ 2 * (1 / 4 - v / 2) ≤ 251 / 1000 * Real.sinc (Real.pi * v) ^ 2 := by
  have hπ := Real.pi_lt_d2
  have hp := Real.pi_pos
  have he : (Real.pi * v) ^ 2 ≤ 10 * v ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg v)
  have hs : 1 - 10 * v ^ 2 / 6 ≤ Real.sinc (Real.pi * v) := by
    rcases hv.eq_or_lt with h|h
    · subst v
      norm_num
    rw [Real.sinc_of_ne_zero (by positivity), le_div_iff₀ (by positivity)]
    refine le_trans ?_ (Real.sin_ge_sub_cube (by positivity))
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ Real.pi * v by positivity)]
  have hsq : 1 - 10 * v ^ 2 / 3 ≤ Real.sinc (Real.pi * v) ^ 2 := by
    nlinarith [sq_nonneg (Real.sinc (Real.pi * v) - 1)]
  have hx : 0 ≤ (v - 26 / 225) ^ 2 * (v / 2 + 13 / 450) := by positivity
  linarith

theorem fixed_half_threshold (j : Fin 2 → ℤ) (hj : j 1 = j 0 + 2)
    (a : ℝ) (ha : ∀ y ∈ box 1 j, a + 2 * width 1 ^ 2 < sineDet y) :
    a * width 1 ^ 2 ≤ 1 / 8 - 1 / Real.pi ^ 2 := by
  let y := fun (u : ℝ) (i : Fin 2) =>
    if i = 0 then (j 0 : ℝ) / 2 else ((j 0 : ℝ) + 1) / 2 + u
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [y, hi, if_true]
      exact continuous_const
    · simp only [y, hi, if_false]
      exact continuous_const.add continuous_id
  have ht : Tendsto (fun u => sineDet (y u)) (𝓝[>] 0) (𝓝 (sineDet (y 0))) :=
    (sineDet_continuous.comp hy).continuousAt.mono_left nhdsWithin_le_nhds
  have hlim : a + 2 * width 1 ^ 2 ≤ sineDet (y 0) := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu hu'
    change 0 < u at hu
    change u < 1 / 2 at hu'
    apply le_of_lt (ha _ ?_)
    intro i _
    fin_cases i <;> norm_num [y,width,hj,mem_Ioc] <;> constructor <;> linarith
  have he : sineDet (y 0) = 1 - (2 / Real.pi) ^ 2 := by
    refine (Matrix.det_fin_two (R := ℝ) (fun i j => Real.sinc (Real.pi * (y 0 i - y 0 j)))).trans ?_
    have h0 : Real.pi * (y 0 0 - y 0 1) = -(Real.pi / 2) := by
      norm_num [y]
      <;> ring
    have h1 : Real.pi * (y 0 1 - y 0 0) = Real.pi / 2 := by
      norm_num [y]
      <;> ring
    simp only [sub_self,mul_zero,Real.sinc_zero,one_mul,h0,h1,Real.sinc_neg]
    rw [Real.sinc_of_ne_zero (by positivity),Real.sin_pi_div_two]
    ring
  rw [he,div_pow] at hlim
  norm_num [width] at hlim ⊢
  rw [div_eq_mul_inv (4 : ℝ)] at hlim
  linarith

theorem score_half_eq (j : Fin 2 → ℤ) (hj : j 1 = j 0 + 2) :
    ∀ᶠ T : ℝ in atTop, expectedScore 1 j T =
      six T (left 1 (j 0)) (left 1 (j 0) + 1) (1 / 2) := by
  let a := left 1 (j 0)
  have hl : left 1 (j 1) = a + 1 := by simp [a,left,width,hj]; ring
  have hr (i : ℤ) : right 1 i = left 1 i + 1 / 2 := by simp [right,left,width]; ring
  filter_upwards [pair_mean a (a + 1 / 2) (a + 1) (a + 1 + 1 / 2)
    (by linarith) (by linarith) (by linarith)] with T he
  refine Eq.trans ?_ he
  unfold expectedScore
  apply integral_congr_ae
  filter_upwards with t
  rw [score_pair]
  unfold counts
  rw [hr,hr,hl]

/-- The spectral estimate includes the high-mode diagonal cost.
The subtracted constant bounds the cost of translated copies. -/
def HalfComparison (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    (spectralNumerator : ℝ) / (264 * 10^12) -
      (502 / 1000) * (987 / 100) / 6 * (1 / 88^2 + 4 / 173^2) - ε ≤
        six T a (a + 1) (1 / 2)

/-- The analytic inputs are the one-point count, the restricted limits
and the physical-space comparison with the minorant including the alias cost.
No high-frequency limit occurs in the hypotheses. -/
theorem half_from_modes {ι : Type*} [DecidableEq ι] (a : ℝ)
    (s : ℝ → Finset ι) (x : ℝ → ι → ℝ) (d : ℝ → ℝ)
    (hd : ∀ᶠ T in atTop, 0 < d T)
    (hn : Tendsto (fun T => ((s T).card : ℝ) / d T) atTop (𝓝 1))
    (hlo : ∀ j : ℕ, j < 88 →
      Tendsto (fun T => modeMean (s T) (x T) (d T) j) atTop (𝓝 ((price j : ℝ) / 264)))
    (hphy : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      spectralMean modes (s T) (x T) (d T) / 10^12 -
        (502 / 1000) * (987 / 100) / 6 * (1 / 88^2 + 4 / 173^2) - ε ≤
          six T a (a + 1) (1 / 2)) :
    HalfComparison a := by
  intro ε he
  filter_upwards [hphy _ (half_pos he),
    spectral_lower s x d hd hn hlo modes restrictions (ε / 2) (half_pos he)] with T ht hs
  change (spectralNumerator : ℝ) / 264 - ε / 2 ≤ spectralMean modes (s T) (x T) (d T) at hs
  linarith only [hs,ht,he]

theorem prescribed_half (j : Fin 2 → ℤ) (hj : j 1 = j 0 + 2)
    (h : HalfComparison (left 1 (j 0)))
    (a : ℝ) (ha : ∀ y ∈ box 1 j, a + 2 * width 1 ^ 2 < sineDet y) :
    ∀ᶠ T : ℝ in atTop, a * width 1 ^ 2 ≤ expectedScore 1 j T ∧
      a * width 1 ^ 2 ≤ (heightMeasure T).real (flips T 1 j) := by
  filter_upwards [h _ (sub_pos.mpr half_cost), score_half_eq j hj,
    expectedScore_le_flips (k := 1) (by decide) 1 j]
    with T hT he hf
  rw [sub_sub_cancel] at hT
  have hw := ((fixed_half_threshold j hj a ha).trans half_target.le).trans (hT.trans_eq he.symm)
  exact ⟨hw,hw.trans hf⟩

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
