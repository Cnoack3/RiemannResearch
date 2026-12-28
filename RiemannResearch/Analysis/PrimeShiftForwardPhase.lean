import RiemannResearch.Analysis.PrimeShiftTupleProjection
import RiemannResearch.Analysis.PrimeShiftTupleBand
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.PrimeThirdMomentIntegral
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Forward logarithmic phase on reversible ordinate tuples

Source: user-provided exact phase proposal, using the band and projection of
dd2e65fa. Labels and the underlying band stay fixed under sign reversal.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible.Forward

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

def phaseSum (s : Finset ℕ) (W : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (t u : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, W i j * Real.cos (γ i * t + γ j * u)

theorem reverse_sign (s : Finset ℕ) (W : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (t u : ℝ) :
    phaseSum s W (fun i => -γ i) t u = phaseSum s W γ t u := by
  simp only [phaseSum, neg_mul, ← neg_add, Real.cos_neg]

theorem balance (s : Finset ℕ) (l : ℕ → ℕ) (γ : ℕ → ℝ) (t u : ℝ) :
    phaseSum s (K s l) γ t u = phaseSum s (K s l) γ u t := by
  unfold phaseSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [K_symm, add_comm]

theorem phase_difference {s : Finset ℕ} {W : ℕ → ℕ → ℝ}
    (rows : ∀ i ∈ s, ∑ j ∈ s, W i j = 1) (γ : ℕ → ℝ) (t u : ℝ) :
    phaseSum s W γ t u - ∑ i ∈ s, osc γ (t + u) i =
      ∑ i ∈ s, ∑ j ∈ s, W i j * (Real.cos (γ i * t + γ j * u) -
        Real.cos (γ i * (t + u))) := by
  rw [phaseSum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, rows i hi, one_mul]
  rfl

theorem phase_bound {s : Finset ℕ} {W : ℕ → ℕ → ℝ}
    (rows : ∀ i ∈ s, ∑ j ∈ s, W i j = 1)
    (pos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ W i j) (γ : ℕ → ℝ) (t u : ℝ) :
    |phaseSum s W γ t u - ∑ i ∈ s, osc γ (t + u) i| ≤ |u| * travel s W γ := by
  rw [phase_difference rows]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold travel
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul, abs_of_nonneg (pos i hi j hj)]
  refine (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (pos i hi j hj)).trans ?_
  rw [show γ i * t + γ j * u - γ i * (t + u) = u * (γ j - γ i) by ring, abs_mul]
  exact le_of_eq (by ring)

def stepLog (p : ℕ) := Real.log (1 + 2 / (p : ℝ))

def detector (H : ℝ) (k p : ℕ) :=
  scale H (p + 2) * phaseSum (idx H) (K (idx H) (fun i => i / k))
    (cutoffOrdinate (2 * H)) (Real.log p) (stepLog p)

theorem diagonal {p : ℕ} (hp : 0 < (p : ℝ)) :
    Real.log p + stepLog p = Real.log ((p + 2 : ℕ) : ℝ) := by
  rw [stepLog, ← Real.log_mul hp.ne' (by positivity), Nat.cast_add, Nat.cast_ofNat,
    mul_add, mul_one, mul_div_cancel₀ _ hp.ne']

theorem coupling {H x : ℝ} {k p : ℕ} (hH : 0 < H) (hx : 3 ≤ x)
    (hp : x ≤ p) (hk : 0 < k) :
    |detector H k p - bandScore H (p + 2)| ≤ 8 * Real.pi * k / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx := Real.log_pos (by linarith : 1 < x)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl := Real.log_pos (show (1 : ℝ) < p by linarith)
  have hs := Real.sqrt_pos_of_pos hp0
  have hn : (p : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hn0 := hp0.trans_le hn
  have hln := hl.trans_le (Real.log_le_log hp0 hn)
  have hstep : |stepLog p| ≤ 2 / (p : ℝ) := by
    have ht : (1 : ℝ) < 1 + 2 / p := lt_add_of_pos_right _ (by positivity)
    rw [stepLog, abs_of_pos (Real.log_pos ht)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / p by positivity)]
  have tr := consecutive_travel (s := idx H) (N := Ncount 0 (2 * H))
    (cutoffOrdinate_monotone (2 * H)) (cutoffOrdinate_le (2 * H))
    (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩) hH.le hk
  have bd := phase_bound (s := idx H) (W := K (idx H) (fun i => i / k))
    (fun _ hi => K_row _ hi) (fun i _ j _ => K_nonneg _ _ i j)
    (cutoffOrdinate (2 * H)) (Real.log p) (stepLog p)
  rw [diagonal hp0] at bd
  have hb := (bd.trans (mul_le_mul_of_nonneg_left tr (abs_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hstep (by positivity))
  have hsq : Real.sqrt ((p + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt p := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt hp0.le]
    push_cast
    linarith
  rw [detector, bandScore, wave, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  rw [scale_eq hn0, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by positivity : 0 < H * Real.log ((p + 2 : ℕ) : ℝ))]
  calc
    _ ≤ 2 * Real.pi * (2 * Real.sqrt p) / (H * Real.log p) * (2 / (p : ℝ) * (k * H)) := by
      have hle := Real.log_le_log hp0 hn
      gcongr
    _ = 8 * Real.pi * k / (Real.sqrt p * Real.log p) := by
      field_simp
      rw [Real.sq_sqrt hp0.le]
      <;> ring
    _ ≤ _ := by
      have hh := Real.log_le_log hx0 hp
      gcongr

def fullHeight (x : ℝ) := x ^ 2 / 2

/-- The same Landau constant works at every admissible height. -/
theorem band_error (rh : RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ x H : ℝ, 3 ≤ x → 1 < H → 2 * H ≤ (3 * x) ^ 2 →
      ∀ n : ℕ, 1 < n → (n : ℝ) ≤ 3 * x →
        |bandScore H n - score n| ≤ 12 * a * x * Real.log x / H := by
  obtain ⟨a,ha,he⟩ := signal_bound
  refine ⟨a,ha,?_⟩
  intro x H hx hh high n hn hn'
  have hx0 : 0 < x := by linarith
  have hpos : 0 < H := by linarith
  have ht : Real.log (3 * x) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by positivity : 0 < 3 * x)
      (show 3 * x ≤ x ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have est (T : ℝ) (hT : 1 < T) (hs : T ≤ 2 * H) :
      |(signal T n).re - score n| * T ≤ 6 * a * x * Real.log x := by
    have h := he (3 * x) T hT (hs.trans high)
      (fun ρ hr => RH_implies_on_line rh (mem_cutoff.mp hr).1) n hn hn'
    have hd : |(signal T n).re - score n| ≤ ‖signal T n - (score n : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (signal T n - (score n : ℂ))
    refine ((mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ T)).trans h).trans ?_
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a * (3 * x))).trans
      (le_of_eq (by ring))
  rw [band_eq hpos, show 2 * (signal (2 * H) n).re - (signal H n).re -
    score n = 2 * ((signal (2 * H) n).re - score n) -
      ((signal H n).re - score n) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2), le_div_iff₀ hpos]
  linarith only [est (2 * H) (by linarith) le_rfl, est H hh (by linarith)]

def error (a x : ℝ) (k : ℕ) :=
  8 * Real.pi * k / (Real.sqrt x * Real.log x) + 24 * a * Real.log x / x

/-- No primality, residue or multiplicity assumption on either endpoint. -/
theorem recovery (rh : RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 3 ≤ x → ∀ p : ℕ, x ≤ p → (p : ℝ) ≤ 2 * x →
      ∀ k : ℕ, 0 < k → |detector (fullHeight x) k p - score (p + 2)| ≤ error a x k := by
  obtain ⟨a,ha,h⟩ := band_error rh
  refine ⟨a,ha,?_⟩
  intro x hx p hp hu k hk
  have hx0 : 0 < x := by linarith
  have hh : 1 < fullHeight x := by unfold fullHeight; nlinarith
  have hb := h x (fullHeight x) hx hh (by unfold fullHeight; nlinarith)
    (p + 2) (by omega) (by push_cast; linarith)
  rw [show 12 * a * x * Real.log x / fullHeight x = 24 * a * Real.log x / x by
    unfold fullHeight; field_simp <;> ring] at hb
  exact (abs_sub_le _ (bandScore (fullHeight x) (p + 2)) _).trans
    (add_le_add (coupling (by linarith) hx hp hk) hb)

theorem log_sq_bound {x : ℝ} (hx : 3 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_pos_of_pos hx0
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hs)
  rw [Real.log_sqrt hs.le,Real.log_sqrt hx0.le] at h
  have hl := Real.log_pos (by linarith : 1 < x)
  have ht := pow_le_pow_left₀ hl.le
    (by linarith : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x)) 2
  rwa [mul_pow, Real.sq_sqrt hs.le, show (4 : ℝ)^2 = 16 by norm_num] at ht

def constant (a : ℝ) (k : ℕ) := 8 * Real.pi * k + 384 * a

theorem error_bound {a x : ℝ} (ha : 0 < a) (hx : 3 ≤ x) (k : ℕ) :
    error a x k ≤ constant a k / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  have hs := Real.sqrt_pos_of_pos hx0
  rw [error, constant, add_div]
  refine add_le_add le_rfl ?_
  calc
    _ = (24 * a * Real.log x ^ 2 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
      field_simp
      rw [Real.sq_sqrt hx0.le]
      <;> ring
    _ ≤ (24 * a * (16 * Real.sqrt x) / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
      have := log_sq_bound hx
      gcongr
    _ = _ := by field_simp <;> ring

end RiemannResearch.Analysis.PrimeShift.Reversible.Forward
