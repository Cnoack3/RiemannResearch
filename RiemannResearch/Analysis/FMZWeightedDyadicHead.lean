import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic bounds for the weighted fourth moment of FMZ lattice modes

Source: the dyadic head estimates in the quantitative FMZ endpoint note.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint

open FMZCriticalSobolev

/-- The normalized head recurrence for shells 2^n < r ≤ 2^(n+1).
The input bounds the reciprocal of the additional **squared** energy weight. -/
def dyadicHead (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => dyadicHead u n / 4 + u n

/-- The public inverse-weight tail is enough to connect the weighted head
to the scalar recurrence, including the radius-one cube. -/
theorem finite_dyadic_fourth {d : ℕ} (w : Mode d → ℝ) (hw : ∀ k, 1 ≤ w k)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hcut : ∀ n k, (2 : ℝ)^n < ‖k‖ → (w k)⁻¹ ≤ u n) :
    ∀ (m : ℕ) (s : Finset (Mode d)), (∀ k ∈ s, ‖k‖ ≤ (2 : ℝ)^m) →
      ∑ k ∈ s, ‖k‖^4 / (weight k * w k) ≤
        ((3 : ℝ)^d + 8*5^d) * (4:ℝ)^m * dyadicHead u m := by
  classical
  let C := (3 : ℝ)^d + 8*5^d
  have hw0 (k : Mode d) : 0 < w k := zero_lt_one.trans_le (hw k)
  have wh (k : Mode d) : weight k ≤ weight k * w k :=
    le_mul_of_one_le_right (weight_pos k).le (hw k)
  intro m
  induction m with
  | zero =>
    intro s hs
    calc
      _ ≤ ∑ k ∈ s, (weight k)⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        have h4 : ‖k‖^4 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg k) (hs k hk) 4
        rw [← one_div]
        exact (div_le_div_of_nonneg_right h4 (mul_pos (weight_pos k) (hw0 k)).le).trans
          (one_div_le_one_div_of_le (weight_pos k) (wh k))
      _ ≤ (3 : ℝ)^d + 2*5^d := inverse_weight_all s
      _ ≤ _ := by simp only [pow_zero, mul_one, dyadicHead]; linarith [show 0 ≤ (5:ℝ)^d by positivity]
  | succ n ih =>
    intro s hs
    let X := (2:ℝ)^n
    have hX : 0 < X := by dsimp [X]; positivity
    have hX2 : X^2 = (4:ℝ)^n := by
      dsimp [X]
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    let p := fun k : Mode d => ‖k‖ ≤ X
    let t := s.filter (fun k => ¬ p k)
    have hlo := ih (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
    have hcut' (k) (hk : k ∈ t) : X < ‖k‖ := lt_of_not_ge (Finset.mem_filter.mp hk).2
    have hi := inverse_weight_sum_le (d := d) (R := 2^n)
      (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) t
      (fun k hk => by simpa [X] using hcut' k hk)
    have hinv : (∑ k ∈ t, (weight k)⁻¹) ≤ 2*(5:ℝ)^d / X^2 := by
      simpa [weight, X] using hi
    have htail : (∑ k ∈ t, ‖k‖^4/(weight k * w k)) ≤ 32*(5:ℝ)^d*X^2*u n := by
      calc
        _ ≤ ∑ k ∈ t, ((2*X)^4*u n)*(weight k)⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          have htop : ‖k‖ ≤ 2*X := by
            simpa only [X, pow_succ, mul_comm] using hs k (Finset.mem_filter.mp hk).1
          calc
            _ = (‖k‖^4*(w k)⁻¹)*(weight k)⁻¹ := by
              rw [div_eq_mul_inv, mul_inv_rev]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg k) htop 4) (hcut n k (hcut' k hk))
                (inv_nonneg.mpr (hw0 k).le) (by positivity)) (inv_nonneg.mpr (weight_pos k).le)
        _ = ((2*X)^4*u n)*∑ k ∈ t, (weight k)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ ((2*X)^4*u n)*(2*5^d/X^2) := mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (by positivity) (hu n))
        _ = _ := by field_simp [hX.ne'] <;> ring
    have hcoef : (32:ℝ)*5^d ≤ 4*C := by
      dsimp [C]
      linarith [show 0 ≤ (3:ℝ)^d by positivity]
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    refine (add_le_add hlo htail).trans ?_
    change C*4^n*dyadicHead u n + 32*(5:ℝ)^d*X^2*u n ≤ C*4^(n+1)*dyadicHead u (n+1)
    rw [hX2, pow_succ, dyadicHead]
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ (4:ℝ)^n)) (hu n)
    linarith only [hx]

theorem dyadicHead_geometric_eq (b : ℝ) (m : ℕ) :
    dyadicHead (fun j => b^j) m * (4:ℝ)^m =
      1 + 4 * ∑ j ∈ Finset.range m, (4*b)^j := by
  induction m with
  | zero => simp [dyadicHead]
  | succ m ih =>
    rw [dyadicHead, pow_succ, Finset.sum_range_succ,
      show (4*b)^m = (4:ℝ)^m*b^m from mul_pow ..]
    linarith only [ih]

/-- For b=4^(-s), this gives the subcritical power bound when 0<s<1. -/
theorem dyadicHead_subcritical {b : ℝ} (hb : (1:ℝ)/4 < b) (m : ℕ) :
    dyadicHead (fun j => b^j) m ≤ (1 + 1/(b-1/4)) * b^m := by
  let A := 1 + 1/(b-1/4)
  have hp : 0 < b - 1/4 := sub_pos.mpr hb
  have hA : 1 ≤ A := by dsimp [A]; linarith [one_div_nonneg.mpr hp.le]
  have hstep : A/4+1 ≤ A*b := by
    have h : A*(b-1/4) = (b-1/4)+1 := by
      dsimp [A]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [h, hp]
  induction m with
  | zero => simpa [dyadicHead, A] using hA
  | succ n ih =>
    rw [dyadicHead, pow_succ]
    change dyadicHead (fun j => b^j) n / 4 + b^n ≤ A * (b^n*b)
    have hi := div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 4)
    have hj := mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith : 0 ≤ b) n)
    change dyadicHead (fun j => b^j) n / 4 ≤ (A * b^n) / 4 at hi
    linarith only [hi, hj]

theorem dyadicHead_critical (m : ℕ) :
    dyadicHead (fun j => ((1:ℝ)/4)^j) m = (1+4*(m:ℝ))/(4:ℝ)^m := by
  have hh : dyadicHead (fun j => ((1:ℝ)/4)^j) m * (4:ℝ)^m = 1+4*(m:ℝ) := by
    simpa using dyadicHead_geometric_eq ((1:ℝ)/4) m
  calc
    _ = (dyadicHead (fun j => ((1:ℝ)/4)^j) m * (4:ℝ)^m) / (4:ℝ)^m := by
      field_simp [show (4:ℝ)^m ≠ 0 by positivity]
    _ = _ := by rw [hh]

theorem dyadicHead_supercritical {b : ℝ} (hb : 0 ≤ b) (ht : 4*b < 1) (m : ℕ) :
    dyadicHead (fun j => b^j) m ≤ (1+4/(1-4*b))/(4:ℝ)^m := by
  apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)^m)).2
  rw [dyadicHead_geometric_eq]
  have h0 : 0 ≤ 4*b := by positivity
  have h := (summable_geometric_of_lt_one h0 ht).sum_le_tsum (Finset.range m)
    (fun j _ => pow_nonneg h0 j)
  rw [tsum_geometric_of_lt_one h0 ht] at h
  rw [div_eq_mul_inv]
  linarith only [h]

/-- For u(n)=(1+n)^(-2*q), cut the recurrence at n=floor(m/2).
The earlier head is geometrically small and u(n) is comparable to u(m). -/
theorem dyadicHead_two_scale {u : ℕ → ℝ} (hu : Antitone u) (hu0 : ∀ n, 0 ≤ u n)
    (n h : ℕ) :
    dyadicHead u (n+h) ≤ ((1:ℝ)/4)^h * dyadicHead u n + (4/3)*u n := by
  induction h with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    linarith [hu0 n]
  | succ h ih =>
    rw [Nat.add_succ, dyadicHead, pow_succ]
    have h1 := div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 4)
    have h2 := hu (show n ≤ n+h by omega)
    linarith only [h1,h2]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
