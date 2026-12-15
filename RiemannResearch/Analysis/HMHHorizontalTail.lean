import RiemannResearch.Analysis.MovingOrdinatePhysicalMoments
import RiemannResearch.Analysis.DyadicTieHeightAverage
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ShrinkingWindowSquareTail
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Tactic

/-!
# Exponential tails for horizontal multiplicity in dyadic blocks

All zeros with a common ordinate are counted together, in the sense of
Goldston–Lee–Schettler–Suriajaya, Part I, §7, <https://arxiv.org/abs/2503.15449>.
Integrating over every start that sees a given height transfers the square
tail to horizontal fibres with no assumption on distinct positive spacings.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicHMHContour
open ActualZeroOrdinate ActualZeroCollisionCertificate
open VerticalDisk (excessSquare excessSquare_integrable)

open SignedOccurrenceSlidingDetector (heights)

/-- The part of each squared horizontal multiplicity above M². -/
def horizontalSquareTail (T M : ℝ) :=
  ∑ x ∈ heights T (2 * T), max ((actualOrdinateMultiplicity (2 * T) x : ℝ)^2 - M^2) 0

private theorem square_sum_cap (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (M : ℝ) :
    (∑ x ∈ S, max ((f x)^2 - M^2) 0) ≤ max ((∑ x ∈ S, f x)^2 - M^2) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    apply (add_le_add (le_refl _) ih).trans
    have hp := mul_nonneg (hf x) (Finset.sum_nonneg (s := S) (fun i _ => hf i))
    simp only [max_def]
    split_ifs <;> nlinarith [sq_nonneg M, sq_nonneg (f x), sq_nonneg (∑ i ∈ S, f i)]

private theorem count_heights (U t h : ℝ) :
    (∑ x ∈ actualOrdinateSupport U, if t < x ∧ x ≤ t + h then
        (actualOrdinateMultiplicity U x : ℝ) else 0) ≤ (Ncount t (t + h) : ℝ) := by
  classical
  let f := fun x : ℝ => if t < x ∧ x ≤ t + h then (1 : ℝ) else 0
  have hm : ∀ i ∈ (Finset.univ : Finset (Copies U)), copyOrdinate U i ∈ actualOrdinateSupport U :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have he := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Copies U)))
    (t := actualOrdinateSupport U) (g := copyOrdinate U) hm f
  apply le_trans _ (Nat.cast_le.mpr
    (Ncount_mono (le_max_right 0 t) (min_le_right U (t + h))) :
      (Ncount (max 0 t) (min U (t + h)) : ℝ) ≤ Ncount t (t + h))
  rw [← MovingOrdinateArc.clipped_height_count_eq U h t]
  change _ ≤ ∑ i : Copies U, f (copyOrdinate U i)
  rw [← he]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_const, nsmul_eq_mul]
  change _ = (actualOrdinateMultiplicity U x : ℝ) * f x
  unfold f
  split <;> simp

/-- A height with multiplicity m is seen on exactly h units of starting
height. Superadditivity keeps this lower bound even if many intervals overlap. -/
theorem horizontalSquareTail_charge {T h : ℝ} (hh : 0 < h) (ht : h ≤ T) (M : ℝ) :
    h * horizontalSquareTail T M ≤ ∫ t in T - h..2 * T, excessSquare M h t := by
  classical
  let S := heights T (2 * T)
  let m := fun x => (actualOrdinateMultiplicity (2 * T) x : ℝ)
  let w := fun x => max ((m x)^2 - M^2) 0
  let g := fun x => (Ico (x - h) x).indicator (fun _ : ℝ => w x)
  have hg (x : ℝ) (_ : x ∈ S) : IntervalIntegrable (g x) volume (T - h) (2 * T) := by
    have hi : Integrable (g x) := (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp : volume (Ico (x - h) x) ≠ ⊤))
    exact hi.intervalIntegrable
  have he (x : ℝ) (hx : x ∈ S) : (∫ t in T - h..2 * T, g x t) = h * w x := by
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hx).2
    have hs : Ico (x - h) x ⊆ Ioc (T - h) (2 * T) := fun t ht' =>
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rw [intervalIntegral.integral_of_le (by linarith : T - h ≤ 2 * T)]
    unfold g
    rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    have hm : (volume.restrict (Ioc (T - h) (2 * T))).real (Ico (x - h) x) =
        volume.real (Ico (x - h) x) := by
      unfold Measure.real
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hs]
    rw [hm, Real.volume_real_Ico, sub_sub_cancel, max_eq_left hh.le]
  have hi : IntervalIntegrable (fun t => ∑ x ∈ S, g x t) volume (T - h) (2 * T) := by
    rw [show (fun t => ∑ x ∈ S, g x t) = ∑ x ∈ S, g x by funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum S hg
  have hs : (∫ t in T - h..2 * T, ∑ x ∈ S, g x t) = h * horizontalSquareTail T M := by
    rw [intervalIntegral.integral_finsetSum hg, horizontalSquareTail, Finset.mul_sum]
    exact Finset.sum_congr rfl he
  rw [← hs]
  refine intervalIntegral.integral_mono_on (by linarith) hi
    (excessSquare_integrable M (by linarith) (by linarith) hh.le) ?_
  intro t _
  let A := S.filter (fun x => t < x ∧ x ≤ t + h)
  have ha : (∑ x ∈ S, g x t) = ∑ x ∈ A, w x := by
    unfold A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he' : t ∈ Ico (x - h) x ↔ t < x ∧ x ≤ t + h := by
      rw [mem_Ico]; constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp [g, Set.indicator, he']
  have hN : (∑ x ∈ A, m x) ≤ (Ncount t (t + h) : ℝ) := by
    refine le_trans ?_ (count_heights (2 * T) t h)
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hx', hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, hp⟩
    · exact fun x _ _ => Nat.cast_nonneg _
  rw [ha]
  refine (square_sum_cap A m (fun _ => Nat.cast_nonneg _) M).trans ?_
  exact max_le_max (sub_le_sub (pow_le_pow_left₀ (Finset.sum_nonneg
    (fun _ _ => Nat.cast_nonneg _)) hN 2) le_rfl) le_rfl

/-- Uniform exponential estimate on horizontal fibres up to any fixed
multiple of log log T. There is no pair-correlation or moment premise. -/
theorem horizontalSquareTail_bound {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      horizontalSquareTail T (31000 * k) ≤ C * T * Real.log T * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨C, hC, hm⟩ := VerticalDisk.enlarged_excessSquare hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT ht hl
  intro k hk hb
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hh := one_div_pos.mpr hl0
  have hw := (div_le_one hl0).mpr hl
  have ha : 1 / Real.log T ≤ 32 / Real.log (3 * T) := by
    apply (div_le_div_iff₀ hl0 (Real.log_pos (by linarith : 1 < 3 * T))).mpr
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) ht]
  have hu := (horizontalSquareTail_charge hh (by linarith : 1 / Real.log T ≤ T) (31000 * k)).trans
    (hT k hk hb _ hh hw ha)
  rw [one_div, inv_mul_le_iff₀ hl0] at hu
  exact hu.trans_eq (by ring)

/-- Number of equal consecutive gaps internal to the block. -/
def blockAdjacentTies (T : ℝ) :=
  ∑ x ∈ heights T (2 * T), ((actualOrdinateMultiplicity (2 * T) x - 1 : ℕ) : ℝ)

theorem blockAdjacentTies_le (T : ℝ) :
    blockAdjacentTies T ≤ (zeroInteriorGapCount (2 * T) : ℝ) := by
  classical
  let S := actualOrdinateSupport (2 * T)
  have hs : (∑ x ∈ S, ((actualOrdinateMultiplicity (2 * T) x - 1 : ℕ) : ℝ)) =
      (zeroInteriorGapCount (2 * T) : ℝ) := by
    have hn (x : ℝ) (hx : x ∈ S) :
        ((actualOrdinateMultiplicity (2 * T) x - 1 : ℕ) : ℝ) =
          (actualOrdinateMultiplicity (2 * T) x : ℝ) - 1 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      have hpos : 0 < actualOrdinateMultiplicity (2 * T) x := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rw [Nat.cast_sub (show 1 ≤ actualOrdinateMultiplicity (2 * T) x from hpos), Nat.cast_one]
    rw [Finset.sum_congr rfl hn, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum : (Ncount 0 (2 * T) : ℝ) =
        ∑ x ∈ S, (actualOrdinateMultiplicity (2 * T) x : ℝ) := by
      exact_mod_cast actualCount_eq_sum_ordinateMultiplicity (2 * T)
    have hcard : (zeroInteriorGapCount (2 * T) : ℝ) + (S.card : ℝ) = Ncount 0 (2 * T) := by
      exact_mod_cast zeroInteriorGapCount_add_support (2 * T)
    linarith only [hsum, hcard]
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

private theorem fibre_cap (n : ℕ) {M : ℝ} (hm : 1 ≤ M) :
    ((n * (n - 1) : ℕ) : ℝ) ≤ M * ((n - 1 : ℕ) : ℝ) + max ((n : ℝ)^2 - M^2) 0 := by
  rw [Nat.cast_mul]
  rcases le_total (n : ℝ) M with hl|hl
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
      (le_max_right _ _)
  · have hn : 1 ≤ n := by exact_mod_cast (hm.trans hl)
    rw [Nat.cast_sub hn, Nat.cast_one]
    apply le_trans _ (add_le_add (le_refl _) (le_max_left _ _))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ M + 1 by linarith)]

/-- Exact block localization before estimating the height tail. -/
theorem block_ties_le_cap {T M : ℝ} (ht : 0 ≤ T) (hm : 1 ≤ M) :
    prefixTies (2 * T) - prefixTies T ≤ M * blockAdjacentTies T + horizontalSquareTail T M := by
  classical
  rw [prefixTies_sub_eq_sum (by linarith : T ≤ 2 * T) le_rfl, ← Finset.sum_filter,
    blockAdjacentTies, horizontalSquareTail, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => fibre_cap (actualOrdinateMultiplicity (2 * T) x) hm

/-- Upgrading adjacent ties to all ordered ties costs one factor of k,
with an exponentially decreasing remainder, uniformly for moving k. -/
theorem block_ties_exponential {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 32 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      prefixTies (2 * T) - prefixTies T ≤ 31000 * k * blockAdjacentTies T +
        C * T * Real.log T * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨C, hC, hm⟩ := horizontalSquareTail_bound hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (0 : ℝ)] with T hT ht
  intro k hk hb
  have hp : (32 : ℝ) ≤ k := by exact_mod_cast hk
  exact (block_ties_le_cap ht (by linarith : 1 ≤ 31000 * (k : ℝ))).trans
    (add_le_add le_rfl (hT k hk hb))

/-- The tolerance d can vary with height. The loss relative to the
adjacent tie proportion is at most a single logarithm. -/
theorem block_ties_log_bound {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 →
      33 - 4 * Real.log d ≤ B * Real.log (Real.log T) →
      blockAdjacentTies T ≤ d * (T * Real.log T) →
      prefixTies (2 * T) - prefixTies T ≤
        (31000 * (33 - 4 * Real.log d) + C) * d * (T * Real.log T) := by
  obtain ⟨C, hC, hm⟩ := block_ties_exponential hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm, eventually_gt_atTop (1 : ℝ)] with T hT ht
  intro d hd hd1 hb ha
  obtain ⟨k, hk0, hk1, he⟩ := VerticalDisk.exists_tail_cutoff hd hd1
  have ht0 : 0 < T := by linarith
  have hlog := Real.log_pos ht
  have hu := hT k hk0 (hk1.trans hb)
  have h1 := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 31000 * (k : ℝ))).trans
    (mul_le_mul_of_nonneg_right
      (by linarith : 31000 * (k : ℝ) ≤ 31000 * (33 - 4 * Real.log d)) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * T * Real.log T)
  exact (hu.trans (add_le_add h1 h2)).trans_eq (by ring)

/-- info: 'RiemannResearch.Analysis.DyadicHMHContour.block_ties_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_ties_log_bound

/-- info: 'RiemannResearch.Analysis.DyadicHMHContour.horizontalSquareTail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalSquareTail_bound

/-- info: 'RiemannResearch.Analysis.DyadicHMHContour.block_ties_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_ties_exponential

end RiemannResearch.Analysis.DyadicHMHContour
