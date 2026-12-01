import RiemannResearch.Analysis.GrowingPrimeCosineMoments
import RiemannResearch.Analysis.ActualPrimeTorusFMZ
import RiemannResearch.Analysis.ActualPrimeTorusFMZSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension budgets for directed passage through prime coordinates

We evaluate the bounds in equations (2)–(6) of RH/PrimePhasePassageAirySheet.md.
The four rates concern the first primes, the Fourier box, product Fejér smoothing
and the edge-scaled row coupling. The actual character estimate uses the checked
Ford–Zaharescu rational-character bound in GrowingPrimeCosineMoments.lean.
The KMT coupling and the Airy-sheet theorem enter at the level of laws.
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage
open PrimeOrbitCosine ActualZeroOrdinate ActualPrimeTorusFMZ PrimeTorusHaar

def rowCount (α T : ℝ) : ℕ := ⌊(Real.log (Real.log T)) ^ α⌋₊

/-- Rounding only the last factor gives the exact square-times-ceiling mesh at β=5/2. -/
def powerMesh (β : ℝ) (n : ℕ) : ℕ := n ^ 2 * ⌈(n : ℝ) ^ (β - 2)⌉₊

def dimension (n m : ℕ) : ℕ := 3 * n * m

def cutoff (n : ℕ) : ℕ := n ^ 4

def characterBudget (n m : ℕ) : ℝ :=
  cutoff n * ∑ p ∈ firstPrimes (dimension n m), Real.log p

def modeExponent (n m : ℕ) : ℝ :=
  (dimension n m : ℝ) * Real.log (2 * (cutoff n : ℝ) + 1)

def modeError (n m : ℕ) (T : ℝ) : ℝ :=
  (2 * (cutoff n : ℝ) + 1) ^ (dimension n m) / Real.log T

/-- The coordinate Lipschitz and product Fejér budget, up to the fixed factor √2. -/
def fejerError (n m : ℕ) : ℝ :=
  (dimension n m : ℝ) * (1 / Real.sqrt (dimension n m) + (n : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt m) *
    Real.log (2 + (cutoff n : ℝ)) / cutoff n

/-- The edge-scaled sum of the row error majorants from KMT and bridge interpolation. -/
def brownianError (n m : ℕ) : ℝ :=
  (n : ℝ) ^ (7 / 6 : ℝ) * Real.log (2 + (m : ℝ)) / Real.sqrt m

theorem rowCount_tendsto {α : ℝ} (hα : 0 < α) : Tendsto (rowCount α) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hα).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

theorem powerMesh_three (n : ℕ) : powerMesh 3 n = n ^ 3 := by
  simp [powerMesh, show (3 : ℝ) - 2 = 1 by norm_num, pow_succ]

theorem powerMesh_five_halves (n : ℕ) :
    powerMesh (5 / 2) n = n ^ 2 * ⌈Real.sqrt n⌉₊ := by
  simp [powerMesh, Real.sqrt_eq_rpow, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]

private theorem one_le_power {x p : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) : 1 ≤ x ^ p := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx hp

/-- The rounding error is at most n², uniformly in the real exponent. -/
theorem powerMesh_rounding {β : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ β ≤ (powerMesh β n : ℝ) ∧ (powerMesh β n : ℝ) ≤ (n : ℝ) ^ β + (n : ℝ) ^ 2 := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) ^ β = (n : ℝ) ^ 2 * (n : ℝ) ^ (β - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
  simp only [powerMesh, Nat.cast_mul, Nat.cast_pow, he]
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _)
  · have h := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le (β - 2))).le
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]

theorem powerMesh_asymptotic {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun n : ℕ => (powerMesh β n : ℝ) / (n : ℝ) ^ β) atTop (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr hβ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add hlim)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (one_le_div (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).2 (powerMesh_rounding hn).1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx _), add_mul, one_mul]
  have he : 1 / (n : ℝ) ^ (β - 2) * (n : ℝ) ^ β = (n : ℝ) ^ 2 := by
    rw [one_div, inv_mul_eq_div, ← Real.rpow_sub hx]; norm_num
  rw [one_div] at he
  rw [he]
  exact (powerMesh_rounding hn).2

private theorem powerMesh_bounds {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ β ≤ (powerMesh β n : ℝ) ∧ (powerMesh β n : ℝ) ≤ 2 * (n : ℝ) ^ β := by
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h := powerMesh_rounding (β := β) (Nat.zero_lt_of_lt hn)
  have hh := Real.rpow_le_rpow_of_exponent_le hx hβ
  rw [Real.rpow_two] at hh
  exact ⟨h.1, by linarith [h.2]⟩

private theorem dimension_bound {β : ℝ} {n m : ℕ} (hn : 0 < n)
    (hm : (m : ℝ) ≤ 2 * (n : ℝ) ^ β) :
    (dimension n m : ℝ) ≤ 6 * (n : ℝ) ^ (1 + β) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [dimension, Nat.cast_mul, Nat.cast_ofNat, Real.rpow_add hx, Real.rpow_one]
  nlinarith only [mul_le_mul_of_nonneg_left hm hx.le]

theorem characterBudget_nonneg (n m : ℕ) : 0 ≤ characterBudget n m := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast ((firstPrimes_spec _).2 p hp).1.one_le)

theorem characterBudget_le (n m : ℕ) :
    characterBudget n m ≤ (cutoff n : ℝ) * (dimension n m : ℝ) ^ 2 := by
  obtain ⟨hc, hp⟩ := firstPrimes_spec (dimension n m)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _p ∈ firstPrimes (dimension n m), (dimension n m : ℝ) :=
      Finset.sum_le_sum fun p h => (hp p h).2
    _ = _ := by simp [hc, sq]

theorem characterBudget_power_bound {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    characterBudget n (powerMesh β n) ≤ 36 * (n : ℝ) ^ (6 + 2 * β) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hd := dimension_bound (by omega : 0 < n) (powerMesh_bounds hβ hn).2
  apply (characterBudget_le _ _).trans
  calc
    _ ≤ (cutoff n : ℝ) * (6 * (n : ℝ) ^ (1 + β)) ^ 2 := by gcongr
    _ = _ := by
      simp only [cutoff, Nat.cast_pow, mul_pow]
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_natCast ((n : ℝ) ^ (1 + β)) 2,
        ← Real.rpow_mul hx.le]
      rw [show (6 + 2 * β) = (4 : ℝ) + (1 + β) * 2 by ring, Real.rpow_add hx]
      norm_num; ring

private theorem cutoff_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (2 * (cutoff n : ℝ) + 1) ≤ 6 * Real.log n ∧
    Real.log (2 + (cutoff n : ℝ)) ≤ 6 * Real.log n := by
  have hx : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : 1 ≤ (n : ℝ) := by linarith
  have hpow := one_le_pow₀ hx1 (n := 4)
  have hs : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n : ℝ) ^ 4 by positivity)
  simp only [cutoff, Nat.cast_pow]
  have he : Real.log ((n : ℝ) ^ 6) = 6 * Real.log n := by simp [Real.log_pow]
  rw [← he]
  constructor <;> apply Real.log_le_log (by positivity) <;> nlinarith

private theorem mesh_log_bound {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (2 + (powerMesh β n : ℝ)) ≤ (2 + β) * Real.log n := by
  have hx : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  have hs : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hp := one_le_power (p := β) (by linarith : 1 ≤ (n : ℝ)) (by linarith)
  have hm := (powerMesh_bounds hβ (by omega : 1 ≤ n)).2
  rw [← Real.log_rpow hx0, Real.rpow_add hx0, Real.rpow_two]
  apply Real.log_le_log (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx0.le β), hp, hm]

theorem modeExponent_power_bound {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    modeExponent n (powerMesh β n) ≤ 36 * ((n : ℝ) ^ (1 + β) * Real.log n) := by
  have hd := dimension_bound (by omega : 0 < n) (powerMesh_bounds hβ (by omega : 1 ≤ n)).2
  have hl := (cutoff_log_bounds hn).1
  unfold modeExponent
  calc
    _ ≤ (6 * (n : ℝ) ^ (1 + β)) * (6 * Real.log n) := mul_le_mul hd hl
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cutoff n)])) (by positivity)
    _ = _ := by ring

private theorem sqrt_mesh_lower {β : ℝ} {n m : ℕ}
    (hm : (n : ℝ) ^ β ≤ (m : ℝ)) : (n : ℝ) ^ (β / 2) ≤ Real.sqrt m := by
  have h := Real.sqrt_le_sqrt hm
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n),
    show β * (1 / 2 : ℝ) = β / 2 by ring] at h

theorem brownianError_power_bound {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    brownianError n (powerMesh β n) ≤ (2 + β) * ((n : ℝ) ^ (7 / 6 - β / 2 : ℝ) * Real.log n) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hroot := sqrt_mesh_lower (powerMesh_bounds hβ (by omega : 1 ≤ n)).1
  have hroot0 := (Real.rpow_pos_of_pos hx (β / 2)).trans_le hroot
  have hlog := mesh_log_bound hβ hn
  unfold brownianError
  calc
    _ ≤ (n : ℝ) ^ (7 / 6 : ℝ) * ((2 + β) * Real.log n) / (n : ℝ) ^ (β / 2) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog (by positivity))
        (Real.rpow_pos_of_pos hx _) hroot
    _ = _ := by rw [Real.rpow_sub hx]; ring

theorem fejerError_power_bound {β : ℝ} (hβ : 2 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    fejerError n (powerMesh β n) ≤ 72 * ((n : ℝ) ^ (β / 2 - 17 / 6 : ℝ) * Real.log n) := by
  let m := powerMesh β n
  have hx1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hx := zero_lt_one.trans_le hx1
  have hroot := sqrt_mesh_lower (powerMesh_bounds hβ (by omega : 1 ≤ n)).1
  have hroot0 : 0 < Real.sqrt m := (Real.rpow_pos_of_pos hx (β / 2)).trans_le hroot
  have hd := dimension_bound (by omega : 0 < n) (powerMesh_bounds hβ (by omega : 1 ≤ n)).2
  have hmD : m ≤ dimension n m := by
    unfold dimension
    simpa using Nat.mul_le_mul_right m (show 1 ≤ 3 * n by omega)
  have hsD := Real.sqrt_le_sqrt (Nat.cast_le.mpr hmD)
  have hH : 1 / Real.sqrt (dimension n m) + (n : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt m ≤
      2 * ((n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (β / 2)) := by
    have h₁ : 1 / Real.sqrt (dimension n m) ≤ (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (β / 2) :=
      div_le_div₀ (by positivity) (one_le_power hx1 (by norm_num))
        (Real.rpow_pos_of_pos hx _) (hroot.trans hsD)
    have h₂ : (n : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt m ≤ (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (β / 2) :=
      div_le_div₀ (by positivity) le_rfl (Real.rpow_pos_of_pos hx _) hroot
    linarith
  unfold fejerError
  change (dimension n m : ℝ) * _ * _ / _ ≤ _
  have hlog := (cutoff_log_bounds hn).2
  calc
    _ ≤ ((6 * (n : ℝ) ^ (1 + β)) * (2 * ((n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (β / 2)))) *
        (6 * Real.log n) / (cutoff n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul (mul_le_mul hd hH (by positivity) (by positivity)) hlog
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cutoff n)])) (by positivity)
    _ = _ := by
      have e : (n : ℝ) ^ (1 + β) * (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) ^ (β / 2) / (n : ℝ) ^ 4 =
          (n : ℝ) ^ (β / 2 - 17 / 6 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hx,
          ← Real.rpow_sub hx, ← Real.rpow_sub hx]
        congr 1; push_cast; ring
      simp only [cutoff, Nat.cast_pow]
      rw [← e]; ring

private theorem rpow_mul_log_tendsto_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ => x ^ p * Real.log x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (neg_pos.mpr hp)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Real.rpow_one, Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]

private theorem rowCount_power_le {α q T : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ Real.log (Real.log T)) :
    (rowCount α T : ℝ) ^ q ≤ (Real.log (Real.log T)) ^ (α * q) := by
  rw [Real.rpow_mul hx]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hx α)) hq

theorem modeError_eq_exp {T : ℝ} (hT : 0 < Real.log T) (n m : ℕ) :
    modeError n m T = Real.exp (modeExponent n m - Real.log (Real.log T)) := by
  rw [Real.exp_sub, Real.exp_log hT]
  unfold modeError modeExponent
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _) ]

/-- The exact box cardinality divided by log T vanishes when α(1+β)<1. -/
theorem fejer_mode_count_tendsto_zero {α β : ℝ}
    (hα : 0 < α) (hβ : 2 ≤ β) (hroom : α * (1 + β) < 1) :
    Tendsto (fun T => modeError (rowCount α T) (powerMesh β (rowCount α T)) T)
      atTop (𝓝 0) := by
  let X := fun T : ℝ => Real.log (Real.log T)
  have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hg := ((rpow_mul_log_tendsto_zero (sub_neg.mpr hroom)).comp hX).const_mul (36 * α)
  have hsmall := hg.eventually_le_const (show (36 * α) * 0 < 1 / 2 by norm_num)
  have he := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (hX.const_mul_atTop (by norm_num : 0 < (1 / 2 : ℝ))))
  apply squeeze_zero' _ _ he
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
    unfold modeError
    positivity
  filter_upwards [hsmall, hX.eventually_ge_atTop 1, (rowCount_tendsto hα).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hs hx hn hl
  have hx0 : 0 < X T := zero_lt_one.trans_le hx
  have hn0 : 0 < (rowCount α T : ℝ) := by exact_mod_cast (by omega : 0 < rowCount α T)
  have hlog := Real.log_le_log hn0 (Nat.floor_le (Real.rpow_nonneg hx0.le α) :
    (rowCount α T : ℝ) ≤ (X T) ^ α)
  rw [Real.log_rpow hx0] at hlog
  have hpow := rowCount_power_le (α := α) (by linarith : 0 ≤ 1 + β) hx0.le
  have hb := modeExponent_power_bound hβ hn
  have hprod := mul_le_mul hpow hlog (Real.log_natCast_nonneg _) (Real.rpow_nonneg hx0.le _)
  change 36 * α * ((X T) ^ (α * (1 + β) - 1) * Real.log (X T)) ≤ 1 / 2 at hs
  rw [Real.rpow_sub hx0, Real.rpow_one] at hs
  have hs' : 36 * α * ((X T) ^ (α * (1 + β)) * Real.log (X T)) ≤ X T / 2 := by
    calc
      _ = (36 * α * ((X T) ^ (α * (1 + β)) / X T * Real.log (X T))) * X T := by field_simp
      _ ≤ (1 / 2) * X T := mul_le_mul_of_nonneg_right hs hx0.le
      _ = _ := by ring
  rw [modeError_eq_exp hl]
  apply Real.exp_le_exp.mpr
  change modeExponent _ _ - X T ≤ -(1 / 2 * X T)
  nlinarith only [hb, hprod, hs']

/-- The extra log log T factor pays for the repository's horizontal FMZ rate. -/
theorem weighted_characterBudget_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    Tendsto (fun T => (1 + characterBudget (rowCount α T) (powerMesh β (rowCount α T))) *
      Real.log (Real.log T) / Real.sqrt (Real.log T)) atTop (𝓝 0) := by
  let q := α * (6 + 2 * β)
  have hq : 0 ≤ q := mul_nonneg hα.le (by linarith)
  have hlim := (isLittleO_log_rpow_rpow_atTop (q + 1) (by norm_num : (0 : ℝ) < 1 / 2))
    |>.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop |>.const_mul 37
  have hz : Tendsto (fun T : ℝ => 37 * (Real.log (Real.log T) ^ (q + 1) / Real.sqrt (Real.log T)))
      atTop (𝓝 0) := by simpa only [Real.sqrt_eq_rpow, Function.comp_def, mul_zero] using hlim
  apply squeeze_zero' _ _ hz
  · filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
      with T hx
    change 1 ≤ Real.log (Real.log T) at hx
    have hA := characterBudget_nonneg (rowCount α T) (powerMesh β (rowCount α T))
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
  filter_upwards [(rowCount_tendsto hα).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T hn hx
  let x := Real.log (Real.log T)
  change 1 ≤ x at hx
  have hx0 := zero_lt_one.trans_le hx
  have hb := characterBudget_power_bound hβ hn
  have hpow : (rowCount α T : ℝ) ^ (6 + 2 * β) ≤ x ^ q := rowCount_power_le (by linarith) hx0.le
  have hmajor : 1 + characterBudget (rowCount α T) (powerMesh β (rowCount α T)) ≤ 37 * x ^ q := by
    linarith [one_le_power hx hq]
  change _ ≤ 37 * (x ^ (q + 1) / Real.sqrt (Real.log T))
  rw [Real.rpow_add hx0, Real.rpow_one, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right hmajor hx0.le]

theorem characterBudget_littleO {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    (fun T => characterBudget (rowCount α T) (powerMesh β (rowCount α T))) =o[atTop]
      (fun T => Real.sqrt (Real.log T)) := by
  apply (isLittleO_iff_tendsto' _).mpr
  · apply squeeze_zero' _ _ (weighted_characterBudget_tendsto hα hβ)
    · exact Eventually.of_forall fun _ =>
        div_nonneg (characterBudget_nonneg _ _) (Real.sqrt_nonneg _)
    filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
      with T hx
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    change 1 ≤ Real.log (Real.log T) at hx
    have h := characterBudget_nonneg (rowCount α T) (powerMesh β (rowCount α T))
    nlinarith only [mul_nonneg h (sub_nonneg.mpr hx), hx]
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
    simp [(Real.sqrt_pos.mpr hT).ne']

/-- Uniform arithmetic comparison on the entire signed box, including Haar centering. -/
theorem eventually_fourier_box_character_bound {α β : ℝ} (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let P := firstPrimes (dimension n (powerMesh β n))
      ∀ k : ℕ → ℤ, (∀ p ∈ P, |(k p : ℝ)| ≤ cutoff n) →
        ‖((Zeta23.Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
          (character (fun p : P => k p))‖ ≤ C / Real.log T := by
  obtain ⟨C, hC, hchar⟩ := eventually_normalized_rational_character_bound
  refine ⟨C, hC, ?_⟩
  have hsmall := (weighted_characterBudget_tendsto hα hβ).eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hchar, hsmall, eventually_count_ge_log, eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0]
    with T hcharT hweight hcount hT hx
  dsimp only
  let n := rowCount α T
  let m := powerMesh β n
  let P := firstPrimes (dimension n m)
  intro k hk
  have hP : ∀ p ∈ P, p.Prime := fun p hp => ((firstPrimes_spec _).2 p hp).1
  have hl := Real.log_pos hT
  have hN : (Zeta23.Ncount 0 T : ℂ) ≠ 0 := by
    have ht : 0 < T := by linarith
    have hN' : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
    exact_mod_cast hN'.ne'
  have hmode : primeModeWeight P k ≤ 1 + characterBudget n m := by
    rw [primeModeWeight_eq P k hP]
    apply add_le_add_right
    unfold characterBudget
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hk p hp)
      (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
  have hsqrt := Real.sqrt_pos.mpr hl
  have hb : horizontalLogRate T * (1 + characterBudget n m) ^ 2 ≤ 1 := by
    change (1 + characterBudget n m) * Real.log (Real.log T) / Real.sqrt (Real.log T) ≤ 1 at hweight
    unfold horizontalLogRate
    rw [div_mul_eq_mul_div, div_le_one hl]
    have hh := (div_le_one hsqrt).mp hweight
    change 0 ≤ Real.log (Real.log T) at hx
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [characterBudget_nonneg n m]) hx) hh 2
    rw [mul_pow, Real.sq_sqrt hl.le] at hsq
    linarith
  have hsqmode := pow_le_pow_left₀ (by linarith [one_le_primeModeWeight P k]) hmode 2
  have hrat := hcharT (PrimePhaseTorus.primeNumerator P k) (PrimePhaseTorus.primeDenominator P k)
    (PrimePhaseTorus.primeProduct_pos _ _ hP) (PrimePhaseTorus.primeProduct_pos _ _ hP)
    ((mul_le_mul_of_nonneg_left hsqmode (div_nonneg (sq_nonneg _) hl.le)).trans hb)
  rw [← centered_character_eq_rational P k hP T, sub_div, mul_div_cancel_left₀ _ hN] at hrat
  simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using hrat

/-- Summing the checked character estimate controls any Fourier polynomial in
the growing box with coefficients of modulus at most one. -/
theorem eventually_fourier_box_polynomial_bound {ι : Type*} {α β : ℝ}
    (hα : 0 < α) (hβ : 2 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh β n
      let P := firstPrimes (dimension n m)
      ∀ (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ → ℤ),
        s.card ≤ (2 * cutoff n + 1) ^ dimension n m →
        (∀ i ∈ s, ‖a i‖ ≤ 1) →
        (∀ i ∈ s, ∀ p ∈ P, |(k i p : ℝ)| ≤ cutoff n) →
        ‖((Zeta23.Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
          (polynomial P s a k)‖ ≤ C * modeError n m T := by
  classical
  obtain ⟨C, hC, hbox⟩ := eventually_fourier_box_character_bound hα hβ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbox, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hL
  let n := rowCount α T
  let m := powerMesh β n
  let P := firstPrimes (dimension n m)
  let Δ := (Zeta23.Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)
  dsimp only
  intro s a k hc ha hk
  change ‖Δ (polynomial P s a k)‖ ≤ _
  calc
    _ = ‖∑ i ∈ s, a i • Δ (character (fun p : P => k i p))‖ := by
      simp only [polynomial, map_sum, map_smul]
    _ ≤ ∑ i ∈ s, ‖a i • Δ (character (fun p : P => k i p))‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, C / Real.log T := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      have he : ‖Δ (character (fun p : P => k i p))‖ ≤ C / Real.log T := hT (k i) (hk i hi)
      simpa only [one_mul] using mul_le_mul (ha i hi) he (norm_nonneg _) zero_le_one
    _ = (s.card : ℝ) * (C / Real.log T) := by simp
    _ ≤ (2 * (cutoff n : ℝ) + 1) ^ dimension n m * (C / Real.log T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (div_nonneg hC.le hL.le)
    _ = _ := by unfold modeError; ring

/-- The scalar KMT budget is bounded by the edge-field budget for n ≥ 1. -/
theorem scalar_coupling_le_brownianError {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.sqrt n * Real.log (2 + (m : ℝ)) / Real.sqrt m ≤ brownianError n m := by
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold brownianError
  rw [Real.sqrt_eq_rpow]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))

/-- All rate inputs used in the law comparisons, for independent dimensions at height T. -/
structure ScheduleLimits (rows mesh : ℝ → ℕ) : Prop where
  rows_atTop : Tendsto rows atTop atTop
  prime_height : (fun T => characterBudget (rows T) (mesh T)) =o[atTop]
    (fun T => Real.sqrt (Real.log T))
  modes : Tendsto (fun T => modeError (rows T) (mesh T) T) atTop (𝓝 0)
  smoothing : Tendsto (fun T => fejerError (rows T) (mesh T)) atTop (𝓝 0)
  coupling : Tendsto (fun T => brownianError (rows T) (mesh T)) atTop (𝓝 0)

theorem power_schedule {α β : ℝ} (hα : 0 < α) (hβ : 7 / 3 < β)
    (hfejer : β < 17 / 3) (hmodes : α * (1 + β) < 1) :
    ScheduleLimits (rowCount α) (fun T => powerMesh β (rowCount α T)) := by
  have hb : 2 ≤ β := by linarith
  have hn := rowCount_tendsto hα
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  refine ⟨hn, characterBudget_littleO hα hb, fejer_mode_count_tendsto_zero hα hb hmodes, ?_, ?_⟩
  · have h := ((rpow_mul_log_tendsto_zero (by linarith : β / 2 - 17 / 6 < 0)).comp hx).const_mul 72
    apply squeeze_zero' _ _ (by simpa [Function.comp_def] using h)
    · apply Eventually.of_forall
      intro T
      unfold fejerError
      have hl : 0 ≤ Real.log (2 + (cutoff (rowCount α T) : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cutoff (rowCount α T))])
      positivity
    filter_upwards [hn.eventually_ge_atTop 2] with T hT
    exact fejerError_power_bound hb hT
  · have h := (rpow_mul_log_tendsto_zero (by linarith : 7 / 6 - β / 2 < 0)).comp hx
      |>.const_mul (2 + β)
    apply squeeze_zero' _ _ (by simpa [Function.comp_def] using h)
    · apply Eventually.of_forall
      intro T
      unfold brownianError
      have hl : 0 ≤ Real.log (2 + (powerMesh β (rowCount α T) : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (powerMesh β (rowCount α T))])
      positivity
    filter_upwards [hn.eventually_ge_atTop 2] with T hT
    exact brownianError_power_bound hb hT

theorem quarter_schedule :
    ScheduleLimits (rowCount (1 / 4)) (fun T =>
      (rowCount (1 / 4) T) ^ 2 * ⌈Real.sqrt (rowCount (1 / 4) T)⌉₊) := by
  simpa only [powerMesh_five_halves] using
    (power_schedule (α := 1 / 4) (β := 5 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

/-- Explicit bounds in the quarter schedule. The first two are the prime height
and the logarithm of the Fourier box cardinality. -/
theorem quarter_mesh_rates {n : ℕ} (hn : 2 ≤ n) :
    let m := n ^ 2 * ⌈Real.sqrt n⌉₊
    characterBudget n m ≤ 36 * (n : ℝ) ^ 11 ∧
    modeExponent n m ≤ 36 * ((n : ℝ) ^ (7 / 2 : ℝ) * Real.log n) ∧
    fejerError n m ≤ 72 * ((n : ℝ) ^ (-19 / 12 : ℝ) * Real.log n) ∧
    brownianError n m ≤ (9 / 2) * ((n : ℝ) ^ (-1 / 12 : ℝ) * Real.log n) := by
  dsimp only
  rw [← powerMesh_five_halves]
  constructor
  · simpa only [show 6 + 2 * (5 / 2 : ℝ) = 11 by norm_num, Real.rpow_ofNat] using
      (characterBudget_power_bound (by norm_num : (2 : ℝ) ≤ 5 / 2) (by omega : 1 ≤ n))
  constructor
  · simpa only [show 1 + (5 / 2 : ℝ) = 7 / 2 by norm_num] using
      (modeExponent_power_bound (by norm_num : (2 : ℝ) ≤ 5 / 2) hn)
  constructor
  · simpa only [show (5 / 2 : ℝ) / 2 - 17 / 6 = -19 / 12 by norm_num] using
      (fejerError_power_bound (by norm_num : (2 : ℝ) ≤ 5 / 2) hn)
  · simpa only [show 2 + (5 / 2 : ℝ) = 9 / 2 by norm_num,
      show 7 / 6 - (5 / 2 : ℝ) / 2 = -1 / 12 by norm_num] using
      (brownianError_power_bound (by norm_num : (2 : ℝ) ≤ 5 / 2) hn)

/-- Any positive row exponent below three tenths admits a rounded power mesh. -/
theorem sub_three_tenths_schedule {α : ℝ} (hα : 0 < α) (hroom : α < 3 / 10) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 6 ∧ α * (10 / 3 + ε) < 1 ∧
      ScheduleLimits (rowCount α) (fun T => powerMesh (7 / 3 + ε) (rowCount α T)) := by
  let ε := min (1 / 6 : ℝ) ((1 / α - 10 / 3) / 2)
  have hgap : 10 / 3 < 1 / α := (lt_div_iff₀ hα).2 (by linarith)
  have he : 0 < ε := lt_min (by norm_num) (by linarith)
  have hcap : ε ≤ 1 / 6 := min_le_left _ _
  have hslack : ε ≤ (1 / α - 10 / 3) / 2 := min_le_right _ _
  have hmode : α * (10 / 3 + ε) < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hα]
    linarith
  exact ⟨ε, he, hcap, hmode, power_schedule hα (by linarith) (by linarith) (by linarith)⟩

end RiemannResearch.Analysis.PrimePhasePassage
