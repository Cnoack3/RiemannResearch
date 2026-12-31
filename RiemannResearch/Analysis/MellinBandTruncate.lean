import RiemannResearch.Analysis.MellinBandDefs
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # Truncation before averaging the explicit formula -/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

private def major (n : ℕ) := Λ n / (n:ℝ) ^ (7/6 : ℝ)

private theorem sum_major : Summable major := by
  let s : ℂ := ((7/6:ℝ):ℂ)
  have hs : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by dsimp [s]; norm_num)
  refine (summable_norm_iff.mpr hs).congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hz : n = 0
  · subst n
    simp [major]
  · simp [hz, s, major, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem major_pos (n : ℕ) : 0 ≤ major n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)

private theorem ray_bound {u L : ℝ} {m : ℕ} (hu : 0 ≤ u) (hl : u ≤ L)
    (hm : cutoff L < m) : ray u (Real.log m) ≤ 2 * (m:ℝ)^(-(2/3):ℝ) := by
  have h : Real.exp (3*L) < (m:ℝ) := Nat.floor_lt (Real.exp_pos _).le |>.mp hm
  have hm' := (Real.exp_pos _).trans h
  have ha := (Real.lt_log_iff_exp_lt hm').mpr h
  rw [ray, Real.rpow_def_of_pos hm', two_mul]
  apply add_le_add <;> rw [Real.exp_le_exp] <;> linarith [le_abs_self (Real.log m-u),
    le_abs_self (Real.log m+u)]

private theorem prime_bound {u L : ℝ} {m : ℕ} (hu : 0 ≤ u) (hl : u ≤ L)
    (hm : cutoff L < m) (t : ℝ) : |primeAt u t m| ≤ 2 * major m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hv : 0 ≤ Λ m / Real.sqrt m := div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.sqrt_nonneg _)
  have hr : 0 ≤ ray u (Real.log m) := by unfold ray; positivity
  rw [primeAt, abs_mul, abs_of_nonneg (mul_nonneg hv hr)]
  apply (mul_le_of_le_one_right (mul_nonneg hv hr) (Real.abs_cos_le_one _)).trans
  apply (mul_le_mul_of_nonneg_left (ray_bound hu hl hm) hv).trans_eq
  rw [major, Real.sqrt_eq_rpow, div_eq_mul_inv (Λ m), div_eq_mul_inv (Λ m), ← Real.rpow_neg hm'.le,
    ← Real.rpow_neg hm'.le, mul_assoc, mul_left_comm ((m:ℝ)^(-(1/2):ℝ)) 2,
    ← Real.rpow_add hm', show -(1/2:ℝ) + -(2/3) = -(7/6) by norm_num]
  ring

theorem short_formula (h : BandFormula) : ShortFormula := by
  obtain ⟨C,hC,h⟩ := h
  have hpos : 0 ≤ ∑' n, major n := tsum_nonneg major_pos
  refine ⟨C + 2 * ∑' n, major n, by positivity, ?_⟩
  intro L u t hL hu hl ht
  obtain ⟨hs,he⟩ := h u t hu ((Real.one_le_exp_iff.mpr (by linarith : 0 ≤ L)).trans ht)
    ((Real.exp_le_exp.mpr hl).trans ht)
  let S := Finset.range (cutoff L + 1)
  let f := primeAt u t
  let g := fun n => if n ∈ S then f n else 0
  have hg : HasSum g (∑ n ∈ S, f n) := by
    have hz : ∀ n ∉ S, g n = 0 := fun n hn => if_neg hn
    rw [← show ∑ n ∈ S, g n = ∑ n ∈ S, f n from
      Finset.sum_congr rfl (fun n hn => if_pos hn)]
    exact hasSum_sum_of_ne_finset_zero hz
  have hd := hs.hasSum.sub hg
  have hh : |(∑' n, f n) - ∑ n ∈ S, f n| ≤ 2 * ∑' n, major n := by
    rw [← hd.tsum_eq, ← tsum_mul_left]
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hd.summable.norm).trans
      (hd.summable.norm.tsum_le_tsum ?_ (sum_major.mul_left 2))
    intro n
    rw [Real.norm_eq_abs]
    by_cases hn : n ∈ S
    · simp [g, f, hn, mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (major_pos n), major_pos]
    · have hmn : cutoff L < n := by simp [S] at hn; omega
      simpa [g, hn, f] using prime_bound hu hl hmn t
  change |traceAt u t - (Real.exp (-u) * Real.log t - ∑ n ∈ S, f n)| ≤ _
  change |traceAt u t - (Real.exp (-u) * Real.log t - ∑' n, f n)| ≤ C at he
  rw [abs_le] at he hh ⊢
  constructor <;> linarith

end RiemannResearch.Analysis.UnitProbe.MellinSampling
