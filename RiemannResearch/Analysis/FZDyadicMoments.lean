import RiemannResearch.Analysis.CosineAutocorrelation
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularPairCuts
import Mathlib.Tactic

/-!
# Exact cosine moments for the dyadic test

Use a common nonnegative weight at resolution h. The low moments
are second differences of the unweighted tent statistic. Every
translate has a nonnegative moment, by the exact shifted triangle
formula for the actual spectrum.
-/

noncomputable section
open Filter Set MeasureTheory Finset
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open CosineCertificate DyadicAnchoredSinePairs

def gridMoment (T h : ℝ) (k : ℕ) := h^2 * shiftedPairs T h (k*h)

theorem gridMoment_zero (T h : ℝ) : gridMoment T h 0 = tentPower T h := by
  simp [gridMoment,shiftedPairs,tentPower,fejerPairs]

theorem gridMoment_bounds {T h : ℝ} (ht : 1 < T) (hh : 0 < h) (k : ℕ) :
    0 ≤ gridMoment T h k ∧ gridMoment T h k ≤ gridMoment T h 0 := by
  rw [gridMoment_zero,gridMoment,tentPower]
  exact ⟨mul_nonneg (sq_nonneg _) (shifted_nonneg ht hh _),
    mul_le_mul_of_nonneg_left (shiftedPairs_le ht _ _) (sq_nonneg _)⟩

theorem gridMoment_delta (T : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (copies k : ℝ) * gridMoment T h k =
      tentPower T ((↑(k+1 : ℕ))*h) - tentPower T (k*h) -
      (tentPower T (k*h) - tentPower T ((↑(k-1 : ℕ))*h)) := by
  by_cases hk : k = 0
  · subst k
    rw [gridMoment_zero]
    simp [copies,tentPower]
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_add,Nat.cast_one,
    add_mul,sub_mul,one_mul,copies,if_neg hk,Int.cast_ofNat]
  have hl : h ≤ k*h := le_mul_of_one_le_left hh.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have h' := shifted_second T h (k*h)
  rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*h+h),
    abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*h),abs_of_nonneg (sub_nonneg.mpr hl)] at h'
  unfold gridMoment
  linarith only [h']

theorem tentPower_grid (T : ℝ) {h : ℝ} (hh : 0 < h) (n m : ℕ) (hm : n ≤ m) :
    tentPower T (n*h) =
      ∑ k ∈ range m, ((n-k:ℕ):ℝ) * ((copies k:ℝ) * gridMoment T h k) := by
  let H := fun k : ℕ => tentPower T (k*h)
  let G := fun k : ℕ => H (min n k) + ((n-k:ℕ):ℝ) * (H k - H (k-1))
  have hs (k : ℕ) : ((n-k:ℕ):ℝ) * ((copies k:ℝ) * gridMoment T h k) =
      G (k+1) - G k := by
    unfold G H
    rw [gridMoment_delta T hh, Nat.add_sub_cancel]
    by_cases hk : k < n
    · rw [min_eq_right (show k+1 ≤ n by omega), min_eq_right hk.le,
        Nat.cast_sub (show k+1 ≤ n by omega),Nat.cast_sub hk.le,Nat.cast_add,Nat.cast_one]
      ring
    · rw [min_eq_left (by omega : n ≤ k+1),min_eq_left (by omega : n ≤ k),
        Nat.sub_eq_zero_of_le (by omega : n ≤ k+1),Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
      ring
  simp_rw [hs]
  rw [Finset.sum_range_sub]
  unfold G
  rw [min_eq_left hm,Nat.sub_eq_zero_of_le hm]
  simp [H,tentPower]

end RiemannResearch.Analysis.AnnularPairs
