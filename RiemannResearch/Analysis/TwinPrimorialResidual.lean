import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite projection and primorial tail estimates for the common-height twin detector.
See TwinPrimorialResidual.md for the FMZ application. The analytic progression and Euler tail estimates are explicit hypotheses.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.TwinPrimorialResidual

/-- Unnormalized empirical pairing. -/
def pair {ι : Type*} (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, a i * b i

/-- Projection onto residue classes. The two orthogonality identities are
exact for empirical class means, including incomplete periods. -/
theorem split_pair {ι : Type*} (s : Finset ι) (a b u v : ι → ℝ)
    (hu : pair s u (fun i => b i - v i) = 0)
    (hv : pair s (fun i => a i - u i) v = 0) :
    pair s (fun i => a i - u i) (fun i => b i - v i) =
      pair s a b - pair s u v := by
  have h : pair s a b = pair s (fun i => a i - u i) (fun i => b i - v i) +
      pair s u (fun i => b i - v i) + pair s (fun i => a i - u i) v +
      pair s u v := by
    unfold pair
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Exact signed contribution of the omitted prime factors.
For consecutive primes after y use d i = (p i - 1)⁻² and
S i the singular product before inserting p i. -/
theorem tail_exact (d S : ℕ → ℝ) (n : ℕ)
    (hs : ∀ i, S (i + 1) = S i * (1 - d i)) :
    S 0 - S n = ∑ i ∈ range n, S i * d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, hs n]
    ring

/-- Two-sided finite band bounds on the residual after centering at C.
The omitted tail past n is kept explicitly as S n - C. -/
theorem band_bounds (d S : ℕ → ℝ) (n : ℕ) {W R C E : ℝ}
    (hs : ∀ i, S (i + 1) = S i * (1 - d i))
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, C ≤ S i ∧ S i ≤ S 0)
    (ha : |R - (W - S 0)| ≤ E) :
    W - S 0 * (∑ i ∈ range n, d i) - (S n - C) - E ≤ R + C ∧
    R + C ≤ W - C * (∑ i ∈ range n, d i) - (S n - C) + E := by
  have hl : C * (∑ i ∈ range n, d i) ≤ S 0 - S n := by
    rw [tail_exact d S n hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (hd i)
  have hu : S 0 - S n ≤ S 0 * (∑ i ∈ range n, d i) := by
    rw [tail_exact d S n hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (hd i)
  rw [abs_le] at ha
  constructor <;> linarith

#print axioms tail_exact
#print axioms band_bounds

/-- Finite enclosure of the signed margin at any positive scale.
Use a = y log y and C = 2 C₂. -/
theorem scaled_enclosure {W R S C a E δ : ℝ}
    (ha : 0 ≤ a) (h : |R - (W - S)| ≤ E)
    (ht : |a * (S - C) - C| ≤ δ) :
    |a * (R + C - W) + C| ≤ δ + a * E := by
  rw [abs_le] at h ht ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 ha]
  · linarith [mul_le_mul_of_nonneg_left h.2 ha]

/-- The negative correction tends to zero as the scaling grows. -/
theorem scaled_floor {W R S C a E δ : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ W) (h : |R - (W - S)| ≤ E)
    (ht : |a * (S - C) - C| ≤ δ) :
    -C - δ - a * E ≤ a * (R + C) := by
  have hl := (abs_le.mp (scaled_enclosure ha h ht)).1
  linarith [mul_nonneg ha hw]

/-- Even a crossing with no fixed margin forces a quantitative
weighted twin count when the Euler and projection errors are small. -/
theorem crossing_mass {W R S C a E δ : ℝ}
    (ha : 0 ≤ a) (hc : -C ≤ R) (h : |R - (W - S)| ≤ E)
    (ht : |a * (S - C) - C| ≤ δ) :
    C - δ - a * E ≤ a * W := by
  have hu := (abs_le.mp (scaled_enclosure ha h ht)).2
  have hn : 0 ≤ R + C := by linarith
  linarith [mul_nonneg ha hn]

#print axioms crossing_mass

/-- A fixed positive margin on arbitrarily large blocks. -/
def OftenAbove (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, b + ε ≤ f n

/-- The strict limsup problem is exactly positive weighted density
on a subsequence, even with an arbitrary vanishing two-sided error. -/
theorem strict_iff (W R : ℕ → ℝ) (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |R n + C - W n| ≤ ε) :
    OftenAbove R (-C) ↔ OftenAbove W 0 := by
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨M, hM⟩ := h (e / 2) (by linarith)
    refine ⟨e / 2, by linarith, fun N => ?_⟩
    obtain ⟨n, hn, hr⟩ := hs (max N M)
    exact ⟨n, le_trans (le_max_left _ _) hn, by
      linarith [(abs_le.mp (hM n (le_trans (le_max_right _ _) hn))).2]⟩
  · rintro ⟨e, he, hs⟩
    obtain ⟨M, hM⟩ := h (e / 2) (by linarith)
    refine ⟨e / 2, by linarith, fun N => ?_⟩
    obtain ⟨n, hn, hw⟩ := hs (max N M)
    exact ⟨n, le_trans (le_max_left _ _) hn, by
      linarith [(abs_le.mp (hM n (le_trans (le_max_right _ _) hn))).1]⟩

#print axioms split_pair
#print axioms scaled_enclosure
#print axioms scaled_floor
#print axioms strict_iff

end RiemannResearch.Analysis.TwinPrimorialResidual
