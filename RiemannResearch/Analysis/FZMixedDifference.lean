import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Recovering a missing zero lag from positive lags

Use f(1), then 2 f(1) - f(2), then 3 f(1) - 3 f(2) + f(3), etc.
The error is the full mth difference. Its action on a cosine costs
at most the mth power of the phase step, while errors in the samples
can be amplified by up to 2^m - 1.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.AnnularPairs

def lagEstimate : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m+1, f => f 1 + lagEstimate m (fun k => f k - f (k+1))

def lagDefect (m : ℕ) (f : ℕ → ℝ) := f 0 - lagEstimate m f

theorem lagDefect_step (m : ℕ) (f : ℕ → ℝ) :
    lagDefect (m+1) f = lagDefect m (fun k => f k - f (k+1)) := by
  rw [lagDefect,lagEstimate,lagDefect]
  simp only [Nat.zero_add]
  ring

theorem lagEstimate_error (m : ℕ) (f g : ℕ → ℝ) {B : ℝ}
    (h : ∀ k, 1 ≤ k → k ≤ m → |f k - g k| ≤ B) :
    |lagEstimate m f - lagEstimate m g| ≤ ((2 : ℝ)^m - 1)*B := by
  induction m generalizing f g B with
  | zero => simp [lagEstimate]
  | succ m ih =>
    have he (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
        |(f k - f (k+1)) - (g k - g (k+1))| ≤ B+B := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (h k hk (by omega)) (h (k+1) (by omega) (by omega)))
    rw [lagEstimate,lagEstimate,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (h 1 le_rfl (by omega))
      (ih (fun k => f k - f (k+1)) (fun k => g k - g (k+1)) he)).trans_eq ?_)
    ring

theorem lagDefect_mul (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    lagDefect m (fun k => a*f k) = a*lagDefect m f := by
  induction m generalizing f with
  | zero => simp [lagDefect,lagEstimate]
  | succ m ih =>
    rw [lagDefect_step,lagDefect_step m f]
    simp only [← mul_sub]
    exact ih _

theorem lagDefect_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ℕ → ι → ℝ) :
    lagDefect m (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, lagDefect m (fun k => f k i) := by
  induction m generalizing f with
  | zero => simp [lagDefect,lagEstimate]
  | succ m ih =>
    simp only [lagDefect_step,← Finset.sum_sub_distrib]
    exact ih (fun k i => f k i - f (k+1) i)

/-- The signed identity, also valid at zero frequency. -/
theorem lagDefect_cos (m : ℕ) (v d : ℝ) :
    lagDefect m (fun k => Real.cos (v+k*d)) =
      (2*Real.sin (d/2))^m * Real.cos (v+m*(d/2-Real.pi/2)) := by
  induction m generalizing v with
  | zero => simp [lagDefect,lagEstimate]
  | succ m ih =>
    have shift : (fun k : ℕ => Real.cos (v+k*d) - Real.cos (v+((k+1 : ℕ) : ℝ)*d)) =
        (fun k : ℕ => 2*Real.sin (d/2) * Real.cos (v+(d/2-Real.pi/2)+k*d)) := by
      funext k
      rw [Nat.cast_add,Nat.cast_one,Real.cos_sub_cos,
        show (v+k*d+(v+(k+1)*d))/2 = v+k*d+d/2 by ring,
        show (v+k*d-(v+(k+1)*d))/2 = -(d/2) by ring,Real.sin_neg,
        show v+(d/2-Real.pi/2)+k*d = (v+k*d+d/2)-Real.pi/2 by ring,
        Real.cos_sub,Real.sin_pi_div_two,Real.cos_pi_div_two]
      ring
    rw [lagDefect_step,shift,lagDefect_mul,ih,Nat.cast_succ,pow_succ,
      show v+(d/2-Real.pi/2)+(m : ℝ)*(d/2-Real.pi/2) =
        v+(m+1)*(d/2-Real.pi/2) by ring]
    ring

theorem lagDefect_cos_le (m : ℕ) (v : ℝ) {d : ℝ} (hd : |d| ≤ 1 / 2) :
    |lagDefect m (fun k => Real.cos (v+k*d))| ≤ (1/2 : ℝ)^m := by
  have h : |2*Real.sin (d/2)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx := Real.abs_sin_le_abs (x:=d/2)
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx
    linarith
  rw [lagDefect_cos,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) h m)

/-- info: 'RiemannResearch.Analysis.AnnularPairs.lagDefect_cos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lagDefect_cos

/-- info: 'RiemannResearch.Analysis.AnnularPairs.lagEstimate_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lagEstimate_error

end RiemannResearch.Analysis.AnnularPairs
