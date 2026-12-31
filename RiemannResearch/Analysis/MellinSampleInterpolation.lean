import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSampleSlope
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interpolation degree and the near-pole exceptional set

Source: *Mellin sampling at zeta ordinates*, pp. 3–4.
The only analytic input is a pole-cleared function on the disk with a lower witness.
The degree, logarithmic losses and geometric remainder are handled here.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

variable {L K A C ℓ : ℝ} {n : ℕ}

theorem interpolation_budget (hL : 1 < L)
    (hlog : 160 * (A + 1) ^ 2 ≤ log L) (hK : K = cutoff L)
    (hC : C ≤ A) (hn : 1 ≤ (n : ℝ))
    (hn₀ : A * K ≤ n) (hn₁ : (n : ℝ) ≤ (A + 1) * K) :
    log 2 + log n + ((n - 1 : ℕ) : ℝ) * log (18 * n) + C * K ≤ L / 8 := by
  have hL0 : 0 < L := by linarith
  have hx : 0 < log L := log_pos hL
  have hk : 0 ≤ K := by rw [hK]; exact Real.sqrt_nonneg _
  have hsq : K ^ 2 = L / log L := by rw [hK, cutoff, Real.sq_sqrt (by positivity)]
  have hn' : 0 < (n : ℝ) := by linarith
  have hn₂ : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have ht : ((n - 1 : ℕ) : ℝ) * log (18 * n) ≤ (n : ℝ) * (18 * n) := by
    have he : log (18 * n) ≤ 18 * n := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 18 * (n : ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((n - 1 : ℕ) : ℝ))).trans
      (mul_le_mul_of_nonneg_right hn₂ (by positivity))
  calc
    _ ≤ 20 * (n : ℝ) ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.log_le_sub_one_of_pos hn', mul_le_mul_of_nonneg_right hC hk]
    _ ≤ 20 * ((A + 1) * K) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn₁ 2) (by norm_num)
    _ ≤ _ := by
      rw [mul_pow, hsq, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hx]
      nlinarith [mul_le_mul_of_nonneg_left hlog hL0.le]

theorem interpolation_remainder (_hK : 0 ≤ K) (_hc : 0 ≤ C)
    (hn : 6 * C * K ≤ n) :
    C * K * (6 / 15 : ℝ) ^ n ≤ exp (-C * K) / 2 := by
  have h : (6 / 15 : ℝ) ≤ exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1/2)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 15) h n
  rw [← Real.exp_nat_mul] at hpow
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = 2 * C * K * (6 / 15 : ℝ) ^ n := by ring
    _ ≤ exp (2 * C * K) * exp ((n : ℝ) * (-1 / 2)) := by
      apply mul_le_mul _ hpow (by positivity) (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (2*C*K)]
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith



/-- Pole cancellation and a single off-axis witness suffice. -/
structure Witness (E : Set ℝ) (C K L : ℝ) : Prop where
  exists_function : ∃ (f : ℂ → ℂ) (z : ℂ),
    DifferentiableOn ℂ f (Metric.closedBall 0 16) ∧
    (∀ w : ℂ, ‖w‖ = 16 → ‖f w‖ ≤ C * K) ∧ ‖z‖ ≤ 5 ∧
    exp (-C * K) ≤ ‖f z‖ ∧ (∀ x ∈ E, ‖f x‖ ≤ exp (-L / 4))

theorem near_flat {E : Set ℝ} (hE : E ⊆ Ioc (0:ℝ) 1)
    (hL : 1 < L) (hlog : 160 * (A + 1) ^ 2 ≤ log L)
    (hC : 0 ≤ C) (hA : 3 ≤ A) (hCA : 6 * C ≤ A)
    (hw : Witness E C (cutoff L) L) :
    volume.real E ≤ exp (-(1 / (16 * (A + 1))) * (L / cutoff L)) := by
  obtain ⟨f,z,hf,hM,hz,hlo,hsmall⟩ := hw.exists_function
  let ℓ := volume.real E
  by_cases he : 0 < ℓ
  swap
  · exact (not_lt.mp he).trans (Real.exp_pos _).le
  have hℓ : ℓ ≤ 1 := by
    have h := measureReal_mono (μ := volume) hE (by simp)
    simpa using h
  let K := cutoff L
  let n := ⌈A * K⌉₊
  have hk : 2 ≤ K := (scale_bounds hL (by nlinarith)).1
  have hk' : 0 < K := by linarith
  have h₀ : A * K ≤ n := Nat.le_ceil _
  have h₁ : (n : ℝ) < A * K + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have h₂ : 1 ≤ (n : ℝ) := by nlinarith
  have hn : 1 ≤ ((n+1:ℕ):ℝ) := by simp
  have h₃ : (((n+1) - 1 : ℕ) : ℝ) ≤ (A + 1) * K := by
    rw [Nat.add_sub_cancel]
    linarith
  let d := ℓ / (2 * ((n:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hdu : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : 2 * d * n < ℓ := by
    unfold d
    field_simp
    linarith
  have hp := hlo.trans (propagation n hf hM (Real.exp_pos _).le hz hd hdu hE hs hsmall)
  have hp' : exp (-C*K) ≤ ((n+1:ℕ):ℝ) * exp (-L / 4) *
      (18 * ((n+1:ℕ):ℝ) / (ℓ/2)) ^ ((n+1)-1) + C*K*(6/15)^n := by
    apply hp.trans
    apply add_le_add_left
    apply mul_le_mul (le_mul_of_one_le_left (Real.exp_pos _).le hn) _ (by positivity)
      (by positivity)
    rw [Nat.add_sub_cancel]
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_add, Nat.cast_one]
    unfold d
    field_simp
    linarith
  have hbudget := interpolation_budget (A := A) (K := K) (n := n+1) hL hlog rfl
    (by linarith : C ≤ A) hn (by rw [Nat.cast_succ]; linarith)
    (by rw [Nat.cast_succ]; linarith)
  have hh := interpolation_length (by linarith : 0 < L) hk' (by linarith : 0 < A + 1)
    (by linarith : 0 < ((n+1:ℕ):ℝ)) h₃ hbudget
    (interpolation_remainder hk'.le hC
      ((mul_le_mul_of_nonneg_right hCA hk'.le).trans h₀)) hp'
  have hkk : K ^ 2 * log L = L := by
    have hp : 0 < log L := log_pos hL
    unfold K cutoff
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  have hlarge : 16 * (A+1) * K ≤ L := by
    calc
      _ ≤ K * (K * log L) := by
        rw [mul_comm (16 * (A+1))]
        apply mul_le_mul_of_nonneg_left _ hk'.le
        nlinarith [mul_le_mul_of_nonneg_right hk (log_pos hL).le]
      _ = L := by rw [← mul_assoc, ← sq, hkk]
  have hl : 1 ≤ 1/(16*(A+1)) * (L/K) := by
    have hp : 0 < A+1 := by linarith
    rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]
    exact hlarge
  refine (show ℓ ≤ exp 1 * exp (-(1 / (8 * (A+1))) * (L/K)) from ?_).trans ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)
    linarith
  · rw [← Real.exp_add, Real.exp_le_exp]
    change 1 + _ ≤ -(1 / (16 * (A+1))) * (L/K)
    have hap : 0 < A+1 := by linarith
    rw [show 1 / (8 * (A+1)) = 2 * (1 / (16 * (A+1))) by field_simp <;> norm_num]
    linarith

end RiemannResearch.Analysis.MellinSampleOscillation
