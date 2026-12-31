import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Recovering the count at one prescribed polynomial height

The error estimate here is simultaneous in the block and the height.
We use the unconditional uniform rational Landau bound followed by the
horizontal displacement estimate with all zero occurrences retained.
The sparsity of the residue class 5 modulo 6 makes an absolute error below
one enough to recover the even integer twice the count.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SilentPrimeTrace
open ActualZeroOrdinate CalibratedTwins

def height (X : ℕ) : ℝ := (X : ℝ) ^ 5

theorem height_top : Tendsto height atTop atTop :=
  (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem log_height_small :
    ∀ᶠ X : ℕ in atTop, Real.log (height X + 3) ≤ X := by
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv, pow_one]
  filter_upwards [(hl.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 6), eventually_ge_atTop (4 : ℕ)] with X hlx hx
  have h4 : (4 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X : ℝ) := by linarith
  have hh : 1 ≤ (X : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have hle : height X + 3 ≤ (X : ℝ) ^ 6 := by
    unfold height
    rw [pow_succ]
    nlinarith
  have h := Real.log_le_log (by unfold height; positivity) hle
  rw [Real.log_pow] at h
  change Real.log (X : ℝ) / X ≤ 1 / 6 at hlx
  have hc := (div_le_iff₀ hp).mp hlx
  norm_num at h
  linarith

private theorem small_freq {X n : ℕ} (hx : 6 ≤ X) (hn : X < n) :
    0 < freq n ∧ freq n ≤ 2 / (X : ℝ) := by
  have hp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hnx : (X : ℝ) < n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := hp.trans hnx
  unfold freq
  refine ⟨Real.log_pos ((lt_div_iff₀ hn').mpr (by linarith)), ?_⟩
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_div, div_self hn'.ne']
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp hnx.le]

private theorem budget {x L a u C : ℝ}
    (hx : 1 ≤ x) (hL : 0 ≤ L) (hl : L ≤ x) (ha : 0 ≤ a) (han : a ≤ 6 * x ^ 2)
    (hu : 0 < u) (hi : 1 / u ≤ 12 * x ^ 2) (he : Real.exp u ≤ 2) (hc : 0 ≤ C) :
    C * (Real.exp (3 * u / 2) * (a + L ^ 2) + (1 + 1 / u) * L) ≤
      41 * C * x ^ 3 := by
  have h1 : Real.exp (3 * u / 2) ≤ 4 := by
    calc
      _ ≤ Real.exp (u + u) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp u * Real.exp u := Real.exp_add _ _
      _ ≤ 4 := by nlinarith [Real.exp_pos u]
  have h2 : a + L ^ 2 ≤ 7 * x ^ 2 := by nlinarith
  have h3 : 1 + 1 / u ≤ 13 * x ^ 2 := by nlinarith
  have hs := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have ht := mul_le_mul h3 hl hL (by positivity)
  have h4 : x ^ 2 ≤ x ^ 3 := by
    rw [pow_succ x 2]
    exact le_mul_of_one_le_right (sq_nonneg x) hx
  rw [show 41 * C * x ^ 3 = C * (41 * x ^ 3) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

private theorem cross_bound {C : ℝ} (hc : 0 < C)
    (hL : ∀ (T : ℝ) (n m : ℕ), 9 ≤ T → 1 ≤ m → m < n →
      ‖landauSum T (Real.log ((n : ℝ) / (m : ℝ))) +
          ((T * rationalLandauMain n m : ℝ) : ℂ)‖ ≤
        C * (Real.exp (3 * Real.log ((n : ℝ) / (m : ℝ)) / 2) *
          ((n : ℝ) + (Real.log (T + 3)) ^ 2) +
          (1 + 1 / Real.log ((n : ℝ) / (m : ℝ))) * Real.log (T + 3)))
    {X : ℕ} {T : ℝ} (hx : 6 ≤ X) (ht : 9 ≤ T) (hlog : Real.log (T + 3) ≤ X)
    {n m : ℕ} (hn : n ∈ sites X) (hm : m ∈ sites X) (hnm : n < m) :
    |cross T n m| ≤ 41 * C * (X : ℝ) ^ 3 + 2 * (Ncount 0 T : ℝ) / (X : ℝ) ^ 2 := by
  obtain ⟨hn₁,hn₂,_⟩ := sites_mem hn
  obtain ⟨hm₁,hm₂,_⟩ := sites_mem hm
  have hn' : 2 < n := by omega
  obtain ⟨hp,hl,hu,hd⟩ := ratio_data hn' hnm
  let a := (n + 2) * m
  let b := n * (m + 2)
  let u := Real.log ((a : ℝ) / b)
  have hx' : (6 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := by linarith
  have ha : (a : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by
    have h : a ≤ 3 * X * (2 * X) := Nat.mul_le_mul (by omega : n + 2 ≤ 3 * X) hm₂
    have h' : (a : ℝ) ≤ 3 * (X : ℝ) * (2 * X) := by exact_mod_cast h
    linarith
  obtain ⟨hu₀,_,hi,_⟩ := rational_frequency_bounds hp hl ha
  change 0 < u at hu₀
  change 1 / u ≤ 2 * (6 * (X : ℝ) ^ 2) at hi
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by unfold a; omega)
  have hu₂ : Real.exp u ≤ 2 := by
    have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hp)
    unfold u
    rw [Real.exp_log (by positivity), div_le_iff₀ hb]
    exact_mod_cast hu.le
  have haL := hL T a b ht hp hl
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt hp hl, if_neg hd, mul_zero,
    Complex.ofReal_zero, add_zero] at haL
  have hmain : ‖landauSum T u‖ ≤ 41 * C * (X : ℝ) ^ 3 :=
    haL.trans (budget (by linarith) (Real.log_nonneg (by linarith)) hlog
      (Nat.cast_nonneg _) ha hu₀ (by linarith) hu₂ hc.le)
  have heq : freq n - freq m = u := ratio_log hn' (by omega)
  have hf : u ≤ 2 / (X : ℝ) := by
    linarith [(small_freq hx hn₁).2, (small_freq hx hm₁).1]
  have he : Real.exp (|u| / 2) ≤ 2 := by
    rw [abs_of_pos hu₀]
    exact (Real.exp_le_exp.mpr (by linarith : u / 2 ≤ u)).trans hu₂
  have hh : ‖ordinateSum T u - landauSum T u‖ ≤
      2 * (Ncount 0 T : ℝ) / (X : ℝ) ^ 2 := by
    refine (ordinate_landau_error T u).trans ?_
    calc
      _ ≤ ((2 / (X : ℝ)) ^ 2 * 2) * ((Ncount 0 T : ℝ) / 4) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu₀.le hf 2)
          he (Real.exp_pos _).le (sq_nonneg _))
          (horizontalEnergy_le_count T) (horizontalEnergy_nonneg T) (by positivity)
      _ = _ := by field_simp <;> ring
  rw [cross, heq, if_neg hnm.ne, sub_zero]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_norm_sub_add (ordinateSum T u)
    (landauSum T u)).trans (by linarith))

/-- A simultaneous bound for all off-diagonal entries. -/
theorem eventually_cross_small :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ sites X, ∀ m ∈ sites X,
      |cross (height X) n m| ≤ 3 * (Ncount 0 (height X) : ℝ) / (X : ℝ) ^ 2 := by
  obtain ⟨C,hc,hL⟩ := exists_uniform_rational_landau_bound
  filter_upwards [eventually_ge_atTop 6, height_top.eventually_ge_atTop 9,
    log_height_small, height_top.eventually eventually_count_ge_log,
    (Real.tendsto_log_atTop.comp height_top).eventually_ge_atTop
      (41 * C * (16 * Real.pi))] with X hx ht hlog hN hG
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hnt : 41 * C * (X : ℝ) ^ 3 ≤ (Ncount 0 (height X) : ℝ) / (X : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hN
    calc
      _ = 1 / (16 * Real.pi) * height X * (41 * C * (16 * Real.pi)) := by
        unfold height
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by unfold height; positivity)
  have haux (n m : ℕ) (hn : n ∈ sites X) (hm : m ∈ sites X) (h : n < m) :
      |cross (height X) n m| ≤ 3 * (Ncount 0 (height X) : ℝ) / (X : ℝ) ^ 2 := by
    have hl := cross_bound hc hL hx ht hlog hn hm h
    rw [mul_div_assoc (2 : ℝ)] at hl
    rw [mul_div_assoc (3 : ℝ)]
    linarith
  intro n hn m hm
  rcases lt_trichotomy n m with h | rfl | h
  · exact haux n m hn hm h
  · simp only [cross, sub_self, ordinateSum_zero, Complex.natCast_re, if_true, abs_zero]
    positivity
  · rw [cross_symm]
    exact haux m n hm hn h

theorem eventually_recover :
    ∀ᶠ X : ℕ in atTop, |deficit X (height X) -
      2 * (TwinJointGram.twinSites X).card| ≤ 3 / 16 := by
  filter_upwards [eventually_ge_atTop 24, eventually_cross_small,
    height_top.eventually eventually_count_pos] with X hx hcross hn
  let N : ℝ := Ncount 0 (height X)
  have hN : 0 < N := by unfold N; positivity
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hc : (sites X).card ≤ (X : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast sites_card hx
  have hw (n : ℕ) : |imbalance n| ≤ 1 := by
    by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;>
      norm_num [imbalance, indicator, hp, hq]
  rw [deficit_exact (by omega : 6 ≤ X) hn, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_div, abs_of_pos hN, div_le_iff₀ hN]
  unfold residual
  calc
    _ ≤ ∑ _n ∈ sites X, ∑ _m ∈ sites X, 3 * N / (X : ℝ) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn' =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_))
      rw [abs_mul, abs_mul]
      have h1 : |imbalance n| * |imbalance m| ≤ 1 :=
        (mul_le_mul (hw n) (hw m) (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hcross n hn' m hm)
    _ = (sites X).card * ((sites X).card * (3 * N / (X : ℝ) ^ 2)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((X : ℝ) / 4) * ((X : ℝ) / 4 * (3 * N / (X : ℝ) ^ 2)) := by gcongr
    _ = _ := by field_simp <;> ring

end RiemannResearch.Analysis.SilentPrimeTrace
