import RiemannResearch.Analysis.MellinDensity
import RiemannResearch.Analysis.CompositeMellinWidths
import RiemannResearch.Analysis.MellinLocalFactors

/-!
# Logarithmic profiles for the retained densities

Notes 458 and 493. Dividing a complementary weight by the corresponding
prime density produces V log u - 1 at the relevant endpoint. All profiles
used in the two mixed terms and the CRT pair are continuous on the full
logarithmic block, and have a common polynomial bound in log X.
-/

noncomputable section
open Filter Real
namespace RiemannResearch.Analysis.CompositeMellinTransfer
open RiemannResearch.Analysis.MellinLocalFactors

def logLeft (X : ℕ) (v : ℝ) : ℝ :=
  V (wheelPrimes X) * (log X + v) - 1

def logRight (X : ℕ) (v : ℝ) : ℝ :=
  V (wheelPrimes X) * log (X * exp v + 2) - 1

private theorem wheel_le_unit (X : ℕ) : 0 < V (wheelPrimes X) ∧ V (wheelPrimes X) ≤ 1 := by
  have hp : ∀ p ∈ wheelPrimes X, Nat.Prime p := fun _ h => (Finset.mem_filter.mp h).2.1
  refine ⟨V_pos hp, Finset.prod_le_one ?_ ?_⟩
  · intro p h
    have h1 : 1 < (p : ℝ) := by exact_mod_cast (hp p h).one_lt
    exact (sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℝ))).mpr h1)).le
  · intro p _
    unfold single
    exact sub_le_self _ (by positivity)

private theorem log_block (X : ℕ) (hx : 1 < (X : ℝ)) (hl : 1 ≤ log X)
    {v : ℝ} (hv : v ∈ Set.Icc 0 (log 2)) :
    |density X 1 v| ≤ 8 ∧ |logLeft X v| ≤ 4 * log X ∧ |logRight X v| ≤ 4 * log X := by
  have h0 := log_pos hx
  have hv0 := hv.1
  have hv1 : v ≤ 1 := by linarith [hv.2, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hev : exp v ≤ 2 := (exp_le_exp.mpr hv.2).trans_eq (exp_log (by norm_num))
  have hvx : (X : ℝ) ≤ X * exp v + 2 := by nlinarith [Real.one_le_exp hv0]
  have hux : X * exp v + 2 ≤ (X : ℝ) * 4 := by nlinarith
  have hp : 0 < (X : ℝ) := by linarith
  have hlo := log_le_log hp hvx
  have hhi := log_le_log (hp.trans_le hvx) hux
  rw [log_mul hp.ne' (by norm_num)] at hhi
  have hf := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have ht (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 4 * log X) :
      |V (wheelPrimes X) * t - 1| ≤ 4 * log X := by
    obtain ⟨hpos, hle⟩ := wheel_le_unit X
    exact abs_le.mpr ⟨by linarith [mul_nonneg hpos.le ha],
      by linarith [mul_le_of_le_one_left ha hle]⟩
  refine ⟨?_, ht _ (by linarith) (by linarith), ht _ (by linarith) (by linarith)⟩
  have he := density_pointwise X 1 hx hv
  rw [one_mul, abs_one, mul_one] at he
  have hb : 6 / log X ≤ 6 := (div_le_iff₀ h0).mpr (by linarith)
  obtain ⟨ha,hu⟩ := abs_le.mp (he.trans hb)
  exact abs_le.mpr ⟨by linarith [exp_pos v], by linarith⟩

private theorem log_continuity (X : ℕ) :
    Continuous (logLeft X) ∧ Continuous (logRight X) := by
  have hh : Continuous (fun v : ℝ => log (X * exp v + 2)) := by
    apply Continuous.log (by fun_prop)
    intro v
    positivity
  unfold logLeft logRight
  constructor <;> fun_prop

private theorem log_start : ∀ᶠ X : ℕ in atTop, 1 < (X : ℝ) ∧ 1 ≤ log X := by
  filter_upwards [eventually_gt_atTop 1,
    log_atTop_nat.eventually (eventually_ge_atTop 1)] with X hx hl
  exact ⟨by exact_mod_cast hx, hl⟩

theorem log_base_bound : ∀ᶠ X : ℕ in atTop,
    ContinuousOn (fun v => density X 1 v)
      (Set.Icc 0 (log 2)) ∧
    ∀ v ∈ Set.Icc 0 (log 2),
      |density X 1 v| ≤ 200 * |log X| ^ 2 := by
  filter_upwards [log_start] with X hx
  have h0 := log_pos hx.1
  refine ⟨density_continuousOn X 1 hx.1, ?_⟩
  intro v hv
  obtain ⟨hd,hlf,hr⟩ := log_block X hx.1 hx.2 hv
  rw [abs_of_pos h0]
  nlinarith [hx.2]

theorem log_left_bound : ∀ᶠ X : ℕ in atTop,
    ContinuousOn (fun v => density X 1 v * logLeft X v)
      (Set.Icc 0 (log 2)) ∧
    ∀ v ∈ Set.Icc 0 (log 2),
      |density X 1 v * logLeft X v| ≤ 200 * |log X| ^ 2 := by
  filter_upwards [log_start] with X hx
  have h0 := log_pos hx.1
  refine ⟨(density_continuousOn X 1 hx.1).mul
    (log_continuity X).1.continuousOn, ?_⟩
  intro v hv
  obtain ⟨hd,hlf,hr⟩ := log_block X hx.1 hx.2 hv
  rw [abs_of_pos h0, abs_mul]
  refine (mul_le_mul hd hlf
    (by positivity) (by norm_num)).trans ?_
  nlinarith [hx.2]

theorem log_right_bound : ∀ᶠ X : ℕ in atTop,
    ContinuousOn (fun v => density X 1 v * logRight X v)
      (Set.Icc 0 (log 2)) ∧
    ∀ v ∈ Set.Icc 0 (log 2),
      |density X 1 v * logRight X v| ≤ 200 * |log X| ^ 2 := by
  filter_upwards [log_start] with X hx
  have h0 := log_pos hx.1
  refine ⟨(density_continuousOn X 1 hx.1).mul
    (log_continuity X).2.continuousOn, ?_⟩
  intro v hv
  obtain ⟨hd,hlf,hr⟩ := log_block X hx.1 hx.2 hv
  rw [abs_of_pos h0, abs_mul]
  refine (mul_le_mul hd hr
    (by positivity) (by norm_num)).trans ?_
  nlinarith [hx.2]

theorem log_sum_bound : ∀ᶠ X : ℕ in atTop,
    ContinuousOn (fun v => density X 1 v * (logLeft X v + logRight X v))
      (Set.Icc 0 (log 2)) ∧
    ∀ v ∈ Set.Icc 0 (log 2),
      |density X 1 v * (logLeft X v + logRight X v)| ≤ 200 * |log X| ^ 2 := by
  filter_upwards [log_start] with X hx
  have h0 := log_pos hx.1
  refine ⟨(density_continuousOn X 1 hx.1).mul
    ((log_continuity X).1.add (log_continuity X).2).continuousOn, ?_⟩
  intro v hv
  obtain ⟨hd,hlf,hr⟩ := log_block X hx.1 hx.2 hv
  rw [abs_of_pos h0, abs_mul]
  refine (mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hlf hr))
    (by positivity) (by norm_num)).trans ?_
  nlinarith [hx.2]

theorem log_product_bound : ∀ᶠ X : ℕ in atTop,
    ContinuousOn (fun v => density X 1 v * (logLeft X v * logRight X v))
      (Set.Icc 0 (log 2)) ∧
    ∀ v ∈ Set.Icc 0 (log 2),
      |density X 1 v * (logLeft X v * logRight X v)| ≤ 200 * |log X| ^ 2 := by
  filter_upwards [log_start] with X hx
  have h0 := log_pos hx.1
  refine ⟨(density_continuousOn X 1 hx.1).mul
    ((log_continuity X).1.mul (log_continuity X).2).continuousOn, ?_⟩
  intro v hv
  obtain ⟨hd,hlf,hr⟩ := log_block X hx.1 hx.2 hv
  rw [abs_of_pos h0, abs_mul, abs_mul]
  refine (mul_le_mul hd (mul_le_mul hlf hr (abs_nonneg _) (by positivity))
    (by positivity) (by norm_num)).trans ?_
  nlinarith [hx.2]

end RiemannResearch.Analysis.CompositeMellinTransfer
