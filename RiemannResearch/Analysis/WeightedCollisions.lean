import RiemannResearch.Analysis.StopLossBandMoments
import RiemannResearch.Analysis.FiniteStrictTailSecondMoment
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroHorizontalMomentRate

/-! # Integrating the exterior distinct-root stop-loss

Source: user-provided layer-cake argument, 11 December 2026. The copies
are ordered. The diagonal removed here consists of all copies of a single
complex root. A tied pair contributes its larger squared displacement once.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryFormFactor
open ActualZeroCoshMass

/-- The smallest closed symmetric strip containing both roots. -/
def collisionRadius (ρ σ : ℂ) : ℝ :=
  max |ρ.re - 1 / 2| |σ.re - 1 / 2|

/-- Actual ordered occurrence pairs at one height with distinct roots. -/
def tiedRootPairs (T : ℝ) : Finset (Copies T × Copies T) :=
  Finset.univ.filter fun e => e.1.1.1.im = e.2.1.1.im ∧ e.1.1.1 ≠ e.2.1.1

def copyPairRadius (T : ℝ) (e : Copies T × Copies T) : ℝ :=
  collisionRadius e.1.1.1 e.2.1.1

theorem copyPairRadius_mem (T : ℝ) (e : Copies T × Copies T) :
    copyPairRadius T e ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨(abs_nonneg _).trans (le_max_left _ _),
    max_le (displacement_lt_half e.1.1.2).le (displacement_lt_half e.2.1.2).le⟩

/-- The unnormalized weighted pair count. -/
def weightedCollisions (T : ℝ) : ℝ :=
  ∑ e ∈ tiedRootPairs T, (copyPairRadius T e) ^ 2

theorem weightedCollisions_nonneg (T : ℝ) : 0 ≤ weightedCollisions T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Regroup by analytic root, restoring the product of the two orders. -/
theorem weightedCollisions_eq_sum (T : ℝ) :
    weightedCollisions T = ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
      (distinctZeroPairWeight ρ σ : ℝ) * collisionRadius ρ σ ^ 2 := by
  let f := fun z w : ℂ => if z.im = w.im ∧ z ≠ w then collisionRadius z w ^ 2 else 0
  calc
    _ = ∑ i : Copies T, ∑ j : Copies T, f i.1.1 j.1.1 := by
      rw [weightedCollisions, tiedRootPairs, Finset.sum_filter, Fintype.sum_prod_type]
      rfl
    _ = realSum T (fun z => realSum T (f z)) := by
      simp only [realSum_eq_copies]
    _ = _ := by
      unfold realSum
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : z.im = w.im ∧ z ≠ w <;>
        simp [f, distinctZeroPairWeight, h, mul_assoc]

theorem tiedRootPairs_tail (T d : ℝ) :
    FiniteStrictTail.tail (tiedRootPairs T) (copyPairRadius T) d =
      (omittedCollisions T (outsideStrip d) : ℝ) := by
  rw [← sum_omittedPairIndicator, FiniteStrictTail.tail, tiedRootPairs,
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.1.1.im = j.1.1.im ∧ i.1.1 ≠ j.1.1
  · simp [omittedPairIndicator, copyPairRadius, collisionRadius, outsideStrip, h]
  · simp only [omittedPairIndicator, h, and_false, if_false, Nat.cast_zero]

/-- Exact layer cake, with a strict exterior and both integration endpoints. -/
theorem weightedCollisions_eq_integral (T : ℝ) :
    weightedCollisions T =
      ∫ d in (0 : ℝ)..(1 / 2), (omittedCollisions T (outsideStrip d) : ℝ) * (2*d) := by
  simpa only [weightedCollisions, tiedRootPairs_tail] using
    FiniteStrictTail.secondMoment_eq_integral (tiedRootPairs T) (copyPairRadius T)
      (1 / 2) (by norm_num) (fun e _ => copyPairRadius_mem T e)

/-- Retaining just the reflected partner in each row gives a simultaneous
lower bound. Each off-line root occurs once in this sum. -/
theorem reflectedSquares_le_weightedCollisions (T : ℝ) :
    (∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ)^2 * |ρ.re - 1 / 2|^2) ≤ weightedCollisions T := by
  rw [weightedCollisions_eq_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  by_cases h : ρ.re = 1 / 2
  · rw [h, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hn : ρ ≠ reflect ρ := by
    intro he
    have hh := congrArg Complex.re he
    rw [reflect_re] at hh
    exact h (by linarith)
  have hm := zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1
  calc
    _ = (distinctZeroPairWeight ρ (reflect ρ) : ℝ) * collisionRadius ρ (reflect ρ)^2 := by
      rw [collisionRadius, abs_displacement_reflect, max_self]
      simp [distinctZeroPairWeight, reflect_im, hn, hm, pow_two]
    _ ≤ _ := Finset.single_le_sum
      (f := fun σ => (distinctZeroPairWeight ρ σ : ℝ) * collisionRadius ρ σ ^ 2)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (reflect_mem hρ)

theorem horizontalEnergy_le_weightedCollisions (T : ℝ) :
    horizontalEnergy T ≤ weightedCollisions T := by
  apply le_trans _ (reflectedSquares_le_weightedCollisions T)
  unfold horizontalEnergy realSum
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [sq_abs]
  have hm : (1 : ℝ) ≤ zeroMult ρ := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hm]) (sq_nonneg _)

/-- A fixed root and its reflection count in both orders at every later prefix. -/
theorem reflected_floor_weightedCollisions {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) :
    2 * (zeroMult ρ : ℝ)^2 * |ρ.re - 1 / 2|^2 ≤ weightedCollisions T := by
  have hn : ρ ≠ reflect ρ := by
    intro he
    have hh := congrArg Complex.re he
    rw [reflect_re] at hh
    exact hoff (by linarith)
  have hs : ({ρ, reflect ρ} : Finset ℂ) ⊆ cutoff T := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hρ (reflect_mem hρ)
  apply le_trans _ (reflectedSquares_le_weightedCollisions T)
  calc
    _ = ∑ z ∈ ({ρ, reflect ρ} : Finset ℂ), (zeroMult z : ℝ)^2 * |z.re - 1 / 2|^2 := by
      rw [Finset.sum_pair hn, abs_displacement_reflect,
        zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem weightedCollisions_mono : Monotone weightedCollisions := by
  intro S T h
  have hs := cutoff_subset_of_le h
  rw [weightedCollisions_eq_sum, weightedCollisions_eq_sum]
  calc
    _ ≤ ∑ ρ ∈ cutoff S, ∑ σ ∈ cutoff T,
        (distinctZeroPairWeight ρ σ : ℝ) * collisionRadius ρ σ ^ 2 :=
      Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem weightedCollisions_eq_zero_iff (T : ℝ) :
    weightedCollisions T = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  constructor
  · intro hz ρ hρ
    by_contra hoff
    have hm := multiplicity_pos hρ
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    have hf := reflected_floor_weightedCollisions hρ hoff
    rw [hz] at hf
    exact (not_lt_of_ge hf) (by positivity)
  · intro h
    rw [weightedCollisions_eq_sum]
    exact Finset.sum_eq_zero fun ρ hρ => Finset.sum_eq_zero fun σ hσ => by
      simp [collisionRadius, h ρ hρ, h σ hσ]

/-- An arbitrary cofinal prefix schedule. No strip, rate or simplicity premise. -/
theorem cofinal_weightedCollisions_iff_RH {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, weightedCollisions (T j) < ε) ↔
      RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  rw [← hcrit]
  constructor
  · intro hf H
    apply (weightedCollisions_eq_zero_iff H).mp
    refine le_antisymm (le_of_not_gt ?_) (weightedCollisions_nonneg H)
    intro hp
    obtain ⟨j, hj, hh⟩ := ((hf _ hp).and_eventually (hT.eventually_ge_atTop H)).exists
    exact hj.not_ge (weightedCollisions_mono hh)
  · intro h ε hε
    exact (Eventually.of_forall fun j => ((weightedCollisions_eq_zero_iff _).mpr
      (h (T j))).trans_lt hε).frequently

theorem weightedCollisions_tendsto_zero_iff_RH {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => weightedCollisions (T j)) atTop (𝓝 0) ↔ RiemannHypothesis := by
  constructor
  · intro hv
    exact (cofinal_weightedCollisions_iff_RH hT).mp
      (fun _ hε => (hv.eventually_lt_const hε).frequently)
  · intro h
    have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr h)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
      ((weightedCollisions_eq_zero_iff _).mpr (hall (T j))).symm)

end RiemannResearch.Analysis.PrimeCountingWindow
