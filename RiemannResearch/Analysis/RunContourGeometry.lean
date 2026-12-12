import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A regular height and the three unscaled sides of the Gaussian rectangle

Insert the upper endpoint into the finite set of ordinates above 2j.
The midpoint before its minimum works even if there is a zero at 2j or
if the following unit interval contains no zeros.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

theorem runHeight (j : ℕ) :
    ∃ T : ℝ, 2 * (j : ℝ) < T ∧ ActualZeroOrdinate.cutoff T = modes j ∧
      ∀ z, IsNontrivialZero z → z.im ≠ T := by
  classical
  let x := 2 * (j : ℝ)
  let S := insert (x + 1)
    (((cutoff (x + 1)).image Complex.im).filter (fun t => x < t))
  have hs : S.Nonempty := ⟨x + 1, Finset.mem_insert_self _ _⟩
  let a := S.min' hs
  have ha : x < a := by
    have h : a ∈ S := Finset.min'_mem S hs
    rcases Finset.mem_insert.mp h with he | hm
    · rw [he]
      linarith
    · exact (Finset.mem_filter.mp hm).2
  have ha' : a ≤ x + 1 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  let T := (x + a) / 2
  have ht : x < T := by unfold T; linarith only [ha]
  have ht' : T < a := by unfold T; linarith only [ha]
  have hx : 0 ≤ x := by unfold x; positivity
  have hlow {z : ℂ} (hz : IsNontrivialZero z) (hi : z.im ≤ T) : z.im ≤ x := by
    by_contra! h
    have hm : z ∈ cutoff (x + 1) :=
      mem_cutoff.mpr ⟨hz,hx.trans_lt h,hi.trans (ht'.le.trans ha')⟩
    have hmem : z.im ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hm,rfl⟩,h⟩)
    have hmin : a ≤ z.im := Finset.min'_le S _ hmem
    exact ht'.not_ge (hmin.trans hi)
  refine ⟨T,ht,?_,?_⟩
  · change cutoff T = cutoff x
    apply Finset.ext
    intro z
    rw [mem_cutoff,mem_cutoff]
    exact ⟨fun h => ⟨h.1,h.2.1,hlow h.1 h.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.trans ht.le⟩⟩
  · intro z hz he
    exact ht.not_ge (he.symm.trans_le (hlow hz he.le))

theorem runExponent {j : ℕ} (hj : 4 ≤ j) {T : ℝ} (ht : 2 * (j : ℝ) < T)
    {s : ℂ} (hl : 0 ≤ s.re) (hr : s.re ≤ 2) (he : s.re = 0 ∨ |s.im| = T) :
    s.re + (s.re^2 - s.im^2) / (4 * (j : ℝ)) ≤ 0 := by
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < 4 * (j : ℝ) := by linarith only [hj']
  rcases he with h | h
  · rw [h,zero_pow (by decide : 2 ≠ 0),zero_sub,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hp.le
  · have hi : (2 * (j : ℝ))^2 ≤ s.im^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀
        (by positivity : 0 ≤ 2 * (j : ℝ)) (ht.le.trans_eq h.symm) 2
    have hx : s.re^2 ≤ 4 := by nlinarith only [hl,hr]
    have hy : (s.re^2 - s.im^2) / (4 * (j : ℝ)) ≤ -2 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [hx,hi,hj',sq_nonneg ((j : ℝ) - 4)]
    linarith only [hr,hy]

#print axioms runHeight
#print axioms runExponent

end RiemannResearch.Analysis.PrimeRuns
