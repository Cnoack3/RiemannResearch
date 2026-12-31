import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleBoxes
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.XiPoissonInversion
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From positive majorants over all zeta zeros to the labelled count

Source: *Mellin sampling at zeta ordinates*, p. 7. Restrict to a finite
positive cutoff before comparing with a bilateral nonnegative sum.
Each chronological label represents one occurrence. No simplicity or
critical-line hypothesis is needed in this comparison.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleTransfer
open ActualZeroOrdinate ThreePrimeFirstGap UnitProbe.MellinSampling

theorem labelled_sum (T : ℝ) (g : ℝ → ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), g (ordinate j) =
      ∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ) * g ρ.im := by
  have h : ∑ j ∈ Finset.range (Ncount 0 T), g (ordinate j) =
      ∑ j ∈ Finset.range (Ncount 0 T), g (cutoffOrdinate T j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ordinate_eq_cutoff (Finset.mem_range.mp hj)]
  rw [h, cutoffOrdinate_sum]
  exact (realSum_eq_copies T (fun z => g z.im)).symm

theorem band_majorized (t δ : ℝ) (g : ℝ → ℝ) (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, |x| ≤ δ → 1 ≤ g x)
    (hs : Summable (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * g (t-ρ.val.im))) :
    ((band (t-δ) (t+δ)).card : ℝ) ≤
      ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * g (t-ρ.val.im) := by
  classical
  let T := t + δ
  let s := band (t-δ) T
  let e : (↥(cutoff T)) ↪ NontrivialZero :=
    ⟨fun z => ⟨z.val, (mem_cutoff.mp z.property).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun w : NontrivialZero => w.val) h)⟩
  have hsub : s ⊆ Finset.range (Ncount 0 T) := by
    intro j hj
    exact Finset.mem_range.mpr ((AriasRodgersHeight.ordinate_le_iff_count _ _).mp
      ((mem_hits _ _ _).mp hj).1)
  calc
    _ = ∑ _j ∈ s, (1 : ℝ) := by change (s.card : ℝ) = _; simp
    _ ≤ ∑ j ∈ s, g (t-ordinate j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hband : ordinate j ≤ t + δ ∧ t-δ ≤ ordinate j := (mem_hits _ _ _).mp hj
      apply h1
      rw [abs_le]
      constructor <;> linarith [hband.1,hband.2]
    _ ≤ ∑ j ∈ Finset.range (Ncount 0 T), g (t-ordinate j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => h0 _)
    _ = ∑ z ∈ cutoff T, (zeroMult z : ℝ) * g (t-z.im) := labelled_sum T (fun x => g (t-x))
    _ = ∑ z ∈ (Finset.univ.map e), (zeroMult z.val : ℝ) * g (t-z.val.im) := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach (cutoff T) (fun z => (zeroMult z : ℝ) * g (t-z.im))).symm
    _ ≤ _ := hs.sum_le_tsum _ fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)

/-- Interval majorants whose limiting mass is arbitrarily close to the
length yield the local upper estimate with all endpoints included. -/
theorem boxes_of_majorants
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ (g F : ℝ → ℝ) (m : ℝ),
      (∀ x, 0 ≤ g x) ∧ (∀ x, |x| ≤ δ → 1 ≤ g x) ∧
      (∀ t, HasSum
        (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * g (t-ρ.val.im)) (F t)) ∧
      Tendsto (fun t => F t / intensity t) atTop (𝓝 m) ∧ m < 2*δ + ε) :
    SmallBoxes := by
  intro δ hd ε he
  obtain ⟨g,F,m,hg,hg',hF,ht,hm⟩ := h δ hd ε he
  filter_upwards [ht.eventually (gt_mem_nhds hm), eventually_gt_atTop (1:ℝ)] with t h' ht'
  refine (band_majorized t δ g hg hg' (hF t).summable).trans ?_
  rw [(hF t).tsum_eq]
  exact ((div_lt_iff₀ (intensity_pos ht')).mp h').le

end RiemannResearch.Analysis.MellinSampleTransfer
