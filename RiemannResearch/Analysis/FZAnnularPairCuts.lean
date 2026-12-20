import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.FZAnnularRH
import RiemannResearch.Analysis.FZAnnularTransfer
import RiemannResearch.Analysis.FZAnnularWindow
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.MicroscopicPairDeletion
import RiemannResearch.Analysis.MicroscopicRankDeletion
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ZeroDPPCollisionLoss
import Mathlib.Tactic

/-!
# Cutting the actual positive-gap process at prescribed phases

For each z in a finite family Z cut at every (k+z)/α. A short ordered
pair crossing any cut has its first label in the union of narrow phase
arcs. The annular comparison bounds the number of such labels. The
collision-inclusive tail in MicroscopicExponentialRanks and the label
deletion inequality in MicroscopicRankDeletion bound the cost in pairs.
No bound on the largest multiplicity is needed.

The one-point input is FZAnnularRH at tilt zero. The derivation and
the remaining correlation estimate are recorded in RH/FZAnnularPairs.md.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open MicroscopicRankCover ZeroDPPCollisionLoss
open FZInterval MicroscopicSelbergPrimeTrace MicroscopicRankDeletion

/-- The common refinement of half-open height periods, with no wraparound. -/
def block (α : ℝ) (Z : Finset ℝ) (x : ℝ) : Z → ℤ :=
  fun z => ⌊α * x - (z : ℝ)⌋

def pairMean (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (∑ i : Copies T, ∑ j : Copies T, f (copyOrdinate T i) (copyOrdinate T j)) /
    (T * unfoldingScale T)

theorem pairMean_sorted (T : ℝ) (f : ℝ → ℝ → ℝ) :
    pairMean T f =
      (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        f (cutoffOrdinate T i) (cutoffOrdinate T j)) / (T * unfoldingScale T) := by
  unfold pairMean
  congr 1
  symm
  calc
    _ = ∑ i ∈ Finset.range (Ncount 0 T), ∑ d : Copies T,
          f (cutoffOrdinate T i) (copyOrdinate T d) :=
      Finset.sum_congr rfl (fun i _ => cutoffOrdinate_sum T (f (cutoffOrdinate T i)))
    _ = _ := cutoffOrdinate_sum T (fun x => ∑ d : Copies T, f x (copyOrdinate T d))

def crossing (α T Q : ℝ) (Z : Finset ℝ) (x y : ℝ) : ℝ :=
  if x < y ∧ unfoldingScale T * (y - x) ≤ Q ∧ block α Z x ≠ block α Z y then 1 else 0

def crossingMass (α T Q : ℝ) (Z : Finset ℝ) := pairMean T (crossing α T Q Z)

def edge (α T Q z : ℝ) : Finset ℕ :=
  (Finset.range (Ncount 0 T)).filter fun i =>
    Real.log T * |offset (Int.fract (α * cutoffOrdinate T i)) z| ≤ 2 * Real.pi * α * Q

def edges (α T Q : ℝ) (Z : Finset ℝ) := Z.biUnion (edge α T Q)

/-- The closed arc count is the untilted phase window, with multiplicities. -/
theorem edge_card (α T Q z : ℝ) :
    ((edge α T Q z).card : ℝ) = phaseWindow α 0 T z (2 * Real.pi * α * Q) := by
  let f (x : ℝ) := if Real.log T * |offset (Int.fract (α*x)) z| ≤ 2 * Real.pi * α * Q
    then (1 : ℝ) else 0
  calc
    _ = ∑ i ∈ Finset.range (Ncount 0 T), f (cutoffOrdinate T i) := by
      simp [edge, f]
    _ = ∑ i : Copies T, f (copyOrdinate T i) := cutoffOrdinate_sum T f
    _ = _ := by simp [phaseWindow, point, tilt, f]

private theorem dist_le_int (u : ℝ) (j : ℤ) :
    |Int.fract (u + 1/2) - 1/2| ≤ |u - (j : ℝ)| := by
  have h₁ := Int.floor_le (u+1/2)
  have h₂ := Int.lt_floor_add_one (u+1/2)
  rw [Int.fract]
  rcases lt_trichotomy ⌊u+1/2⌋ j with h|h|h
  · have hh : (⌊u+1/2⌋ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    refine le_trans ?_ (neg_le_abs (u - (j : ℝ)))
    rw [abs_le]
    constructor <;> linarith
  · rw [h, add_sub_right_comm, add_sub_cancel_right]
  · have hh : (j : ℝ) + 1 ≤ (⌊u+1/2⌋ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    refine le_trans ?_ (le_abs_self (u - (j : ℝ)))
    rw [abs_le]
    constructor <;> linarith

theorem crossing_arc {u v z : ℝ} (huv : u ≤ v)
    (hne : ⌊u - z⌋ ≠ ⌊v - z⌋) :
    |offset (Int.fract u) z| ≤ v - u := by
  have he := lt_of_le_of_ne (Int.floor_mono (sub_le_sub_right huv z)) hne
  have hh : (⌊u-z⌋ : ℝ) + 1 ≤ (⌊v-z⌋ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr he)
  have h := dist_le_int (Int.fract u - z) (⌊u-z⌋ + 1 - ⌊u⌋)
  refine h.trans ?_
  rw [Int.fract, Int.cast_sub, Int.cast_add, Int.cast_one, abs_le]
  have h₁ := Int.lt_floor_add_one (u-z)
  have h₂ := Int.floor_le (v-z)
  constructor <;> linarith

theorem first_mem_edges {α T Q : ℝ} (ha : 0 < α) (ht : 1 < T)
    {Z : Finset ℝ} {i j : ℕ} (hi : i ∈ Finset.range (Ncount 0 T))
    (hxy : cutoffOrdinate T i < cutoffOrdinate T j)
    (hg : unfoldingScale T * (cutoffOrdinate T j - cutoffOrdinate T i) ≤ Q)
    (hne : block α Z (cutoffOrdinate T i) ≠ block α Z (cutoffOrdinate T j)) :
    i ∈ edges α T Q Z := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
  refine Finset.mem_biUnion.mpr ⟨z, z.property, Finset.mem_filter.mpr ⟨hi,?_⟩⟩
  have hb := crossing_arc (z := z) (mul_le_mul_of_nonneg_left hxy.le ha.le) hz
  refine (mul_le_mul_of_nonneg_left hb (Real.log_pos ht).le).trans ?_
  have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * Real.pi * α by positivity)
  refine le_trans (le_of_eq ?_) h
  unfold unfoldingScale
  field_simp

/-- No averaging over phase offsets. One orientation of the deleted pairs suffices. -/
theorem crossing_le_deleted {α T : ℝ} (ha : 0 < α) (ht : 1 < T)
    (Q : ℝ) (Z : Finset ℝ) :
    2 * crossingMass α T Q Z ≤ deletedPairMass T Q (edges α T Q Z) := by
  rw [crossingMass, pairMean_sorted, deletedPairMass, deletedPairCount]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
    (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le) (by norm_num)
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
  unfold crossing
  split
  · rename_i h
    have hij : i < j := by
      exact lt_of_not_ge fun hji => h.1.not_ge (cutoffOrdinate_monotone T hji)
    have hg : cutoffOrdinate T j - cutoffOrdinate T i ≤ Q / unfoldingScale T :=
      (le_div_iff₀ (scale_pos ht)).mpr ((mul_comm _ _).trans_le h.2.1)
    rw [if_pos ⟨hij, hg, Or.inl (first_mem_edges ha ht hi h.1 h.2.1 h.2.2)⟩]
  · split <;> norm_num

theorem edge_bound {α Q : ℝ} (ha : 0 < α) (hq : 0 < Q)
    (hann : AnnularComparison α 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Icc 0 1 →
      ((edges α T Q Z).card : ℝ) ≤ Z.card * (B*T) := by
  obtain ⟨A,hm⟩ := localMass_of_annularComparison ha le_rfl zero_lt_one hann
  let W := 2 * Real.pi * α * Q
  have hw : 0 < W := by unfold W; positivity
  refine ⟨(1+W)^2 * (|A|+1), by positivity, ?_⟩
  filter_upwards [hm, eventually_gt_atTop (1:ℝ)] with T h ht
  intro Z hZ
  have ht0 := zero_lt_one.trans ht
  calc
    _ ≤ (∑ z ∈ Z, ((edge α T Q z).card : ℝ)) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (Finset.card_biUnion_le)
    _ ≤ ∑ _z ∈ Z, ((1+W)^2 * (|A|+1)) * T := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [edge_card]
      refine (phaseWindow_le_soft ht hw.le α 0 z).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h z (hZ hz)).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) ht0.le)) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Quantitative loss for arbitrary moving cuts, with the frequency held fixed.
The rate in rank is independent of α and Q. -/
theorem crossing_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {α Q : ℝ}, 0 < α → 0 < Q → AnnularComparison α 0 →
      ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ,
        ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Icc 0 1 →
        crossingMass α T Q Z ≤ B * J * (Z.card / Real.log T) +
          C * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,hd⟩ := uniform_rank_exponent
  refine ⟨c,hc,?_⟩
  intro α Q ha hq hann
  obtain ⟨A,hA,he⟩ := edge_bound ha hq hann
  obtain ⟨C,hC,hr⟩ := hd Q hq
  refine ⟨4 * Real.pi * A,C,by positivity,hC,?_⟩
  filter_upwards [he,hr,eventually_gt_atTop (1:ℝ)] with T hu hr' ht
  intro J Z hZ
  have hsub : edges α T Q Z ⊆ Finset.range (Ncount 0 T) := by
    intro i hi
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hz).1
  have hden := mul_pos (zero_lt_one.trans ht) (scale_pos ht)
  have hx := crossing_le_deleted ha ht Q Z
  rw [deletedPairMass] at hx
  have hne := (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp hx
  have hn : normalizer T = T * unfoldingScale T := mul_div_assoc _ _ _
  have hl := normalized_deletedPairCount_le ht Q J _ hsub
  rw [hn] at hl
  refine hne.trans (hl.trans (add_le_add ?_ (hr' J)))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hu Z hZ) hden.le)
    (by positivity : 0 ≤ 2 * (J:ℝ))).trans_eq ?_
  have ht0 := zero_lt_one.trans ht
  unfold unfoldingScale
  field_simp
  ring

theorem exp_rank_tendsto {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun j : ℕ => C * Real.exp (-c*(j:ℝ))) atTop (𝓝 0) := by
  have hlim := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [Function.comp_def] using hlim.const_mul C

/-- Uniformity holds over every family of at most d(T) phases, even if
the phases are chosen after seeing the zeros at that height. -/
theorem crossing_small_of_RH (hRH : RiemannHypothesis) {α Q : ℝ}
    (ha : 0 < α) (hq : 0 < Q) {d : ℝ → ℕ}
    (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Icc 0 1 →
      Z.card ≤ d T → crossingMass α T Q Z < ε := by
  obtain ⟨c,hc,he⟩ := crossing_bound
  obtain ⟨B,C,hB,_,h⟩ := he ha hq (annularComparison_of_RH hRH ha le_rfl)
  obtain ⟨J,hJ⟩ := ((exp_rank_tendsto hc C).eventually_lt_const (half_pos hε)).exists
  have hm := hd.const_mul (B * (J : ℝ))
  rw [mul_zero] at hm
  filter_upwards [h, hm.eventually_lt_const (half_pos hε),
    eventually_gt_atTop (1:ℝ)] with T hu hm' ht
  intro Z hZ hz
  have hf := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show (Z.card : ℝ) ≤ d T by exact_mod_cast hz) (Real.log_pos ht).le)
    (by positivity : 0 ≤ B * (J : ℝ))).trans_lt hm'
  exact (hu J Z hZ).trans_lt ((add_lt_add hf hJ).trans_eq (add_halves ε))

def strictHit (T b x y : ℝ) : ℝ :=
  if 0 < unfoldingScale T * (y-x) ∧ unfoldingScale T * (y-x) ≤ b then 1 else 0

theorem strict_mean (T b : ℝ) : pairMean T (strictHit T b) = positiveGapMass T b := by
  unfold pairMean positiveGapMass
  rw [show T * unfoldingScale T = T * Real.log T / (2 * Real.pi) from (mul_div_assoc _ _ _).symm]
  rfl

/-- Count only true strict positive gaps whose endpoints belong to the
same height block. No reduction modulo a period appears in the gap. -/
def withinMass (α T q : ℝ) (Z : Finset ℝ) :=
  pairMean T fun x y => if block α Z x = block α Z y then strictHit T q x y else 0

theorem gap_decomposition {T : ℝ} (ht : 1 < T) (α q : ℝ) (Z : Finset ℝ) :
    positiveGapMass T q = withinMass α T q Z + crossingMass α T q Z := by
  rw [← strict_mean, withinMass, crossingMass]
  unfold pairMean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := scale_pos ht
  by_cases h : block α Z (copyOrdinate T i) = block α Z (copyOrdinate T j)
  · simp [h,crossing]
  · simp [h,crossing,strictHit,mul_pos_iff_of_pos_left hp,sub_pos]

/-- A single threshold works for every width in the compact box and
every allowed cut placement, including endpoints which are ordinates. -/
theorem within_uniform_of_RH (hRH : RiemannHypothesis) {α Q : ℝ}
    (ha : 0 < α) (hq : 0 < Q) {d : ℝ → ℕ}
    (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Icc 0 1 →
      Z.card ≤ d T → ∀ q ≤ Q, 0 ≤ positiveGapMass T q - withinMass α T q Z ∧
        positiveGapMass T q - withinMass α T q Z < ε := by
  filter_upwards [crossing_small_of_RH hRH ha hq hd hε, eventually_gt_atTop (1:ℝ)]
    with T h ht
  intro Z hZ hn q hb
  rw [gap_decomposition ht α q Z,add_sub_cancel_left]
  have hden := (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  constructor
  · unfold crossingMass pairMean
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) hden
    unfold crossing
    split <;> norm_num
  refine lt_of_le_of_lt ?_ (h Z hZ hn)
  unfold crossingMass pairMean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) hden
  unfold crossing
  split_ifs <;> grind

/-- info: 'RiemannResearch.Analysis.AnnularPairs.crossing_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_bound

/-- info: 'RiemannResearch.Analysis.AnnularPairs.crossing_small_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_small_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.gap_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_decomposition

/-- info: 'RiemannResearch.Analysis.AnnularPairs.within_uniform_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms within_uniform_of_RH

end RiemannResearch.Analysis.AnnularPairs
