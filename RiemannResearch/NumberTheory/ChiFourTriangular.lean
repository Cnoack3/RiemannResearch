import RiemannResearch.NumberTheory.ChiFourCorrelation
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Signed triangular sums for conductor four

The finite identity F4(2M) = 4F(M) - F(2M) needs only odd-index vanishing and
S(4k) = S(2k). It uses no asymptotic estimate for prime correlations or the
singular series. For positive-shift singular-series applications set S(0)=0;
the abstract finite identity permits any finite value there.
-/

open scoped BigOperators

theorem Finset.sum_range_double_interleave
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    (∑ r ∈ Finset.range (2 * N), f r) =
      ∑ r ∈ Finset.range N, (f (2 * r) + f (2 * r + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hn : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [add_assoc]

namespace RiemannResearch.NumberTheory.ChiFourCorrelation

noncomputable def triangularSum (S : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, ((H : ℝ) - h) * S h

noncomputable def signedTriangularSum (S : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, ((H : ℝ) - h) * value (h + 1) * S h

theorem paired_scale_factor (S : ℕ → ℝ)
    (hodd : ∀ k, k % 2 = 1 → S k = 0)
    (hscale : ∀ k, S (4 * k) = S (2 * k)) (k : ℕ) :
    (value (2 * k + 1) + 1) * S (2 * k) = 2 * S k := by
  have he : (2 * k + 1) % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have hr : (2 * k + 1) % 4 = 1 := by omega
    have hs : S (2 * k) = S k := by
      calc
        S (2 * k) = S (4 * (k / 2)) := congrArg S (by omega)
        _ = S (2 * (k / 2)) := hscale (k / 2)
        _ = S k := congrArg S (by omega)
    norm_num [value_eq, he, hr, hs]
  · have hr : (2 * k + 1) % 4 = 3 := by omega
    have hs : S k = 0 := hodd k hk
    norm_num [value_eq, he, hr, hs]

theorem signedTriangularSum_double (S : ℕ → ℝ)
    (hodd : ∀ k, k % 2 = 1 → S k = 0)
    (hscale : ∀ k, S (4 * k) = S (2 * k)) (M : ℕ) :
    signedTriangularSum S (2 * M) =
      4 * triangularSum S M - triangularSum S (2 * M) := by
  have hsum :
      signedTriangularSum S (2 * M) + triangularSum S (2 * M) =
        4 * triangularSum S M := by
    calc
      signedTriangularSum S (2 * M) + triangularSum S (2 * M) =
          ∑ h ∈ Finset.range (2 * M),
            (((2 * M : ℕ) : ℝ) - h) * (value (h + 1) + 1) * S h := by
        unfold signedTriangularSum triangularSum
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro h hh
        ring
      _ = ∑ k ∈ Finset.range M, 4 * (((M : ℝ) - k) * S k) := by
        rw [Finset.sum_range_double_interleave]
        apply Finset.sum_congr rfl
        intro k hk
        have hz : S (2 * k + 1) = 0 := hodd (2 * k + 1) (by omega)
        rw [hz]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_zero, add_zero]
        calc
          (2 * (M : ℝ) - 2 * (k : ℝ)) *
              (value (2 * k + 1) + 1) * S (2 * k) =
              (2 * ((M : ℝ) - k)) *
                ((value (2 * k + 1) + 1) * S (2 * k)) := by ring
          _ = 4 * (((M : ℝ) - k) * S k) := by
            rw [paired_scale_factor S hodd hscale k]
            ring
      _ = 4 * triangularSum S M := by
        simp only [triangularSum, Finset.mul_sum]
  exact eq_sub_iff_add_eq.mpr hsum

end RiemannResearch.NumberTheory.ChiFourCorrelation
