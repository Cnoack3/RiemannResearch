/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomerySampledArgumentError
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# Binning actual zero ordinates in the signed positive-gap comparison

Physical cells are half open and carry every occurrence, including repeated
ordinates. The finite histogram controls the two secants of the triangle
energy. Its zero-lag coefficient bounds the complete equal-ordinate mass.

The positive-gap convention and the separate horizontal diagonal are those
of Goldston, Lee, Schettler and Suriajaya, *Pair Correlation Conjecture for the
zeros of the Riemann zeta-function I*, §§3–6, arXiv:2503.15449.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryGapHistogram
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroDiscrepancy
open MontgomeryPositiveGap MontgomeryPrimeTrace

/-- The finitely many cell labels hit by the sample. -/
def occupied {ι : Type*} [Fintype ι] (b : ι → ℤ) : Finset ℤ :=
  Finset.univ.image b

/-- Number of labeled occurrences in a cell. -/
def occupancy {ι : Type*} [Fintype ι] (b : ι → ℤ) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i => b i = j).card

/-- Sum a two-point kernel using just the integer cell labels and their counts. -/
def histogramSum {ι : Type*} [Fintype ι] (b : ι → ℤ) (K : ℤ → ℤ → ℝ) : ℝ :=
  ∑ i ∈ occupied b, ∑ j ∈ occupied b, (occupancy b i : ℝ) * occupancy b j * K i j

private theorem sum_by_occupancy {ι : Type*} [Fintype ι] (b : ι → ℤ) (f : ℤ → ℝ) :
    (∑ i, f (b i)) = ∑ j ∈ occupied b, (occupancy b j : ℝ) * f j := by
  classical
  calc
    _ = ∑ i, ∑ j ∈ occupied b, if j = b i then f j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [occupied]
    _ = ∑ j ∈ occupied b, ∑ i, if j = b i then f j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [occupancy, eq_comm, nsmul_eq_mul]

theorem histogramSum_eq_pair_sum {ι : Type*} [Fintype ι] (b : ι → ℤ) (K : ℤ → ℤ → ℝ) :
    histogramSum b K = ∑ i, ∑ j, K (b i) (b j) := by
  classical
  symm
  calc
    _ = ∑ i ∈ occupied b, (occupancy b i : ℝ) * ∑ j, K i (b j) :=
      sum_by_occupancy b (fun i => ∑ j, K i (b j))
    _ = _ := by
      unfold histogramSum
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_by_occupancy b (K i), Finset.mul_sum]
      simp only [mul_assoc]

/-- The bin index of a physical height at pitch a. -/
def label (a x : ℝ) : ℤ := ⌊x / a⌋

private theorem label_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (label a x : ℝ) * a ≤ x ∧ x < (label a x : ℝ) * a + a := by
  have h₁ := (le_div_iff₀ ha).mp (Int.floor_le (x / a))
  have h₂ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x / a))
  exact ⟨h₁, by simpa only [add_mul, one_mul, label] using h₂⟩

private theorem quantized_distance {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |abs ((label a x : ℝ) * a - (label a y : ℝ) * a) - abs (x - y)| ≤ a := by
  obtain ⟨hx, hx'⟩ := label_bounds ha x
  obtain ⟨hy, hy'⟩ := label_bounds ha y
  apply (abs_abs_sub_abs_le _ _).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem hinge_perturbation {u v a : ℝ} (h : |u - v| ≤ a) (r : ℝ) :
    |max (r-u) 0 - max (r-v) 0| ≤ a := by
  have h' := abs_max_sub_max_le_abs (r - u) (r - v) 0
  rw [show (r - u) - (r - v) = -(u - v) by ring, abs_neg] at h'
  exact h'.trans h

/-- The binned triangle is determined by one histogram of all actual ordinates. -/
def binnedTriangle (T a q : ℝ) : ℝ :=
  histogramSum (fun i : Copies T => label a (copyOrdinate T i))
    (fun l r => max (q / unfoldingScale T - |(l : ℝ)*a - (r : ℝ)*a|) 0) / T

/-- Replacing true heights by cell endpoints perturbs every unfolded triangle
by at most one physical pitch per ordered pair, uniformly in its width. -/
theorem binnedTriangle_error {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (q : ℝ) :
    |binnedTriangle T a q - unfoldedWindowEnergy T q| ≤ (Ncount 0 T : ℝ)^2 * a / T := by
  classical
  let x := copyOrdinate T
  let e (i j : Copies T) := max (q / unfoldingScale T -
    |(label a (x i) : ℝ)*a - (label a (x j) : ℝ)*a|) 0 -
    max (q / unfoldingScale T - |x i - x j|) 0
  have he (i j : Copies T) : |e i j| ≤ a :=
    hinge_perturbation (quantized_distance ha (x i) (x j)) _
  have hsum : |∑ i, ∑ j, e i j| ≤ (Ncount 0 T : ℝ)^2 * a := by
    calc
      _ ≤ ∑ i : Copies T, |∑ j, e i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Copies T, ∑ _j : Copies T, a := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => he i j)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, pow_two, mul_assoc]
  unfold binnedTriangle
  rw [histogramSum_eq_pair_sum]
  change |(_ / T) - (∑ i : Copies T, ∑ j : Copies T,
    max (q / unfoldingScale T - |x i - x j|) 0) / T| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hT, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right hsum hT.le

/-- This physical pitch uses the cutoff and occurrence count alone. -/
def certifiedPitch (T : ℝ) : ℝ :=
  ((1 + (Ncount 0 T : ℝ) + |unfoldingScale T|)^2)⁻¹

theorem certifiedPitch_pos (T : ℝ) : 0 < certifiedPitch T := by
  unfold certifiedPitch
  positivity

private theorem certifiedPitch_pair_budget (T : ℝ) :
    (Ncount 0 T : ℝ)^2 * certifiedPitch T ≤ 1 := by
  let n : ℝ := Ncount 0 T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs : 0 < 1+n+|unfoldingScale T| := by linarith [abs_nonneg (unfoldingScale T)]
  change n^2 * ((1+n+|unfoldingScale T|)^2)⁻¹ ≤ 1
  rw [← div_eq_mul_inv, div_le_one (sq_pos_of_pos hs)]
  exact pow_le_pow_left₀ hn (by linarith [abs_nonneg (unfoldingScale T)]) 2

/-- The deterministic error is at most 1/T simultaneously at all widths. -/
theorem certifiedTriangle_error {T : ℝ} (hT : 0 < T) (q : ℝ) :
    |binnedTriangle T (certifiedPitch T) q - unfoldedWindowEnergy T q| ≤ 1/T :=
  (binnedTriangle_error hT (certifiedPitch_pos T) q).trans
    (div_le_div_of_nonneg_right (certifiedPitch_pair_budget T) hT.le)

/-- The normalized sum of the squared cell counts, including self-pairs. -/
def zeroLagMass (T a : ℝ) : ℝ :=
  let b := fun i : Copies T => label a (copyOrdinate T i)
  (∑ j ∈ occupied b, (occupancy b j : ℝ)^2) / unfoldedCutoff T

private theorem occupied_squares_eq {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    (∑ j ∈ occupied b, (occupancy b j : ℝ)^2) =
      ∑ i, ∑ k, if b i = b k then (1 : ℝ) else 0 := by
  classical
  rw [← histogramSum_eq_pair_sum b (fun j k => if j = k then (1 : ℝ) else 0)]
  unfold histogramSum
  apply Finset.sum_congr rfl
  intro j hj
  simp [mul_ite, hj, pow_two, eq_comm]

private theorem same_cell_close {a x y : ℝ} (ha : 0 < a) (hb : label a x = label a y) :
    y - x < a := by
  have hx := (label_bounds ha x).1
  have hy := (label_bounds ha y).2
  rw [hb] at hx
  linarith

/-- Same-cell pairs include the entire horizontal atom. Every other such pair
is a strict positive gap smaller than one cell, counted in both orders. -/
theorem zero_lag_bounds {T a : ℝ} (hT : 1 < T) (ha : 0 < a) :
    normalizedOrdinateCollision T ≤ zeroLagMass T a ∧
      zeroLagMass T a - normalizedOrdinateCollision T ≤
        2 * positiveGapMass T (unfoldingScale T * a) := by
  classical
  let D := unfoldedCutoff T
  let L := unfoldingScale T
  let x := copyOrdinate T
  let b := fun i : Copies T => label a (x i)
  let g := fun i j : Copies T =>
    if 0 < L*(x j-x i) ∧ L*(x j-x i) ≤ L*a then (1 : ℝ) else 0
  let c := fun i j : Copies T => if x i = x j then (1 : ℝ) else 0
  let z := fun i j : Copies T => if b i = b j then (1 : ℝ) else 0
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hcount : (actualCollision T : ℝ) = ∑ i, ∑ j, c i j := by
    simp [actualCollision, OrdinateCollisionCertificate.occurrenceCollision, c, x]
  have hz : zeroLagMass T a = (∑ i, ∑ j, z i j)/D := by
    change (∑ j ∈ occupied b, (occupancy b j : ℝ)^2)/D = _
    rw [occupied_squares_eq]
  have hc : normalizedOrdinateCollision T = (∑ i, ∑ j, c i j)/D := by
    unfold normalizedOrdinateCollision
    rw [hcount]
    rfl
  have hg : positiveGapMass T (L*a) = (∑ i, ∑ j, g i j)/D := rfl
  have hn (i j) : 0 ≤ g i j := ite_nonneg zero_le_one le_rfl
  have lower (i j) : c i j ≤ z i j := by
    by_cases he : x i = x j
    · simp [c, z, b, he]
    · simp only [c, if_neg he]
      exact ite_nonneg zero_le_one le_rfl
  have upper (i j) : z i j ≤ c i j + (g i j + g j i) := by
    by_cases he : x i = x j
    · have hb : b i = b j := congrArg (label a) he
      simp only [z,c,if_pos hb,if_pos he]
      linarith [hn i j,hn j i]
    by_cases hb : b i = b j
    · have forward (u v : Copies T) (h : x u < x v) (huv : b u = b v) : g u v = 1 :=
        if_pos ⟨mul_pos hL (sub_pos.mpr h),
          mul_le_mul_of_nonneg_left (same_cell_close ha huv).le hL.le⟩
      rcases lt_or_gt_of_ne he with h | h
      · simp only [z,c,if_pos hb,if_neg he,forward i j h hb]
        linarith [hn j i]
      · simp only [z,c,if_pos hb,if_neg he,forward j i h hb.symm]
        linarith [hn i j]
    · simp only [z,c,if_neg hb,if_neg he]
      linarith [hn i j,hn j i]
  rw [hz,hc,hg]
  constructor
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => lower i j) hD.le
  · have hu := Finset.sum_le_sum (s := (Finset.univ : Finset (Copies T))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Copies T))) fun j _ => upper i j
    simp only [Finset.sum_add_distrib] at hu
    have hswap : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := Finset.sum_comm
    rw [hswap] at hu
    rw [← sub_div, show 2 * ((∑ i, ∑ j, g i j)/D) = (2*(∑ i, ∑ j, g i j))/D by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) hD.le

/-- The histogram alone suffices for density one if its normalized zero lag
converges to one. The strict positive-gap conjecture is unnecessary here. -/
theorem density_one_of_zero_lag {a : ℝ → ℝ} (ha : ∀ᶠ T in atTop, 0 < a T)
    (h : Tendsto (fun T => zeroLagMass T (a T)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => (criticalLineCount T : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply density_one_of_collision_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_count_div_mainTerm h
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hc : Ncount 0 T ≤ actualCollision T := by rw [actualCollision_eq_count_add_excess]; omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc)
      (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity))
  · filter_upwards [eventually_gt_atTop (1 : ℝ),ha] with T hT haT
    exact (zero_lag_bounds hT haT).1

/-- If strict pairs have the sine law, a shrinking unfolded bin can differ
from the exact zero atom only by a quantity tending to zero. -/
theorem zero_lag_sub_atom_of_PCC (hp : PositiveGapPCC) {a : ℝ → ℝ}
    (ha : ∀ᶠ T in atTop, 0 < a T)
    (hs : Tendsto (fun T => unfoldingScale T * a T) atTop (𝓝 0)) :
    Tendsto (fun T => zeroLagMass T (a T) - normalizedOrdinateCollision T) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop (1 : ℝ),ha] with T hT haT
    exact sub_nonneg.mpr (zero_lag_bounds hT haT).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ),ha] with T hT haT
    exact (zero_lag_bounds hT haT).2
  · simpa using (shrinking_positive_gap_limit hp hs).const_mul 2

/-- At any fixed height all sufficiently fine grids count exactly the
horizontal atom, including repeated zeros and distinct zeros at the same
ordinate. No uniform spacing assumption enters the choice of the pitch. -/
theorem eventually_exact_zero_lag (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
      zeroLagMass T a = normalizedOrdinateCollision T := by
  classical
  let x := copyOrdinate T
  let sep (p : Copies T × Copies T) := |x p.1 - x p.2|
  let s := insert (1 : ℝ) ((Finset.univ.image sep).filter fun u => 0 < u)
  have h1 : (1 : ℝ) ∈ s := Finset.mem_insert_self _ _
  let δ := s.min' ⟨1, h1⟩
  have hδ : 0 < δ := by
    have hm : δ ∈ s := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · simpa only [h] using (zero_lt_one : (0 : ℝ) < 1)
    · exact (Finset.mem_filter.mp h).2
  refine ⟨δ, hδ, ?_⟩
  intro a ha hap
  let b := fun i : Copies T => label a (x i)
  have eq (i j : Copies T) : b i = b j ↔ x i = x j := by
    refine ⟨fun hb => ?_, congrArg (label a)⟩
    by_contra h
    have hm : sep (i,j) ∈ s := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr h)⟩)
    have hlow : a ≤ |x i - x j| := hap.trans (Finset.min'_le _ _ hm)
    have h₁ := same_cell_close ha (x := x j) (y := x i) hb.symm
    have h₂ := same_cell_close ha (x := x i) (y := x j) hb
    exact (not_lt_of_ge hlow) (abs_lt.mpr ⟨by linarith only [h₂], h₁⟩)
  change (∑ j ∈ occupied b, (occupancy b j : ℝ) ^ 2) / unfoldedCutoff T = _
  rw [occupied_squares_eq]
  simp_rw [eq]
  unfold normalizedOrdinateCollision
  congr 1
  simp [actualCollision, OrdinateCollisionCertificate.occurrenceCollision, x]

/-- The smallest normalized zero-lag mass over physical grids. -/
def histogramAtom (T : ℝ) : ℝ := sInf (zeroLagMass T '' Ioi (0 : ℝ))

/-- The infimum of the grid counts recovers the atom exactly. For finite T
the infimum is attained at every sufficiently small pitch. -/
theorem histogramAtom_eq_collision {T : ℝ} (hT : 1 < T) :
    histogramAtom T = normalizedOrdinateCollision T := by
  let s := zeroLagMass T '' Ioi (0 : ℝ)
  obtain ⟨δ, hδ, he⟩ := eventually_exact_zero_lag T
  have hmem : normalizedOrdinateCollision T ∈ s := ⟨δ, hδ, he δ hδ le_rfl⟩
  have hl : ∀ y ∈ s, normalizedOrdinateCollision T ≤ y := by
    rintro _ ⟨a, ha, rfl⟩
    exact (zero_lag_bounds hT ha).1
  exact le_antisymm (csInf_le ⟨_, hl⟩ hmem) (le_csInf ⟨_, hmem⟩ hl)

/-- A two-sided bound on the actual signed increment, including the whole
equal-ordinate atom and the sampled gamma contribution. The rounding allowance
in either secant is 1/(T*d) after dividing by two. -/
theorem signed_increment_bounds {T q d : ℝ} (hT : 1 < T) (hd : 0 < d) (hq : d ≤ q) :
    let B := binnedTriangle T (certifiedPitch T)
    let C := normalizedOrdinateCollision T
    let S := sampledHeightIncrement smoothCount T q
    ((B q - B (q-d) - 2/T)/d - C)/2 - S ≤ sampledArgumentIncrement T q ∧
    sampledArgumentIncrement T q ≤ ((B (q+d) - B q + 2/T)/d - C)/2 - S := by
  let B := binnedTriangle T (certifiedPitch T)
  let W := unfoldedWindowEnergy T
  let C := normalizedOrdinateCollision T
  let P := positiveGapMass T q
  have hq' := hd.trans_le hq
  have h₁ := (unfoldedWindowEnergy_secant_bounds hT (sub_nonneg.mpr hq)
    (show q-d < q by linarith)).2
  have h₂ := (unfoldedWindowEnergy_secant_bounds hT hq'.le
    (show q < q+d by linarith)).1
  rw [show q-(q-d)=d by ring] at h₁
  rw [show q+d-q=d by ring] at h₂
  have hw₁ : W q - W (q-d) ≤ (C+2*P)*d := (div_le_iff₀ hd).mp h₁
  have hw₂ : (C+2*P)*d ≤ W (q+d) - W q := (le_div_iff₀ hd).mp h₂
  have he (u : ℝ) : -(1/T) ≤ B u - W u ∧ B u - W u ≤ 1/T :=
    abs_le.mp (certifiedTriangle_error (zero_lt_one.trans hT) u)
  have hb₁ : (B q - B (q-d) - 2/T)/d ≤ C+2*P := (div_le_iff₀ hd).mpr (by
    rw [show 2 / T = 1 / T + 1 / T by ring]
    linarith only [hw₁,(he q).2,(he (q-d)).1])
  have hb₂ : C+2*P ≤ (B (q+d) - B q + 2/T)/d := (le_div_iff₀ hd).mpr (by
    rw [show 2 / T = 1 / T + 1 / T by ring]
    linarith only [hw₂,(he (q+d)).1,(he q).2])
  dsimp only
  rw [sampledArgumentIncrement_eq_gap_sub_smooth hT hq']
  change ((B q - B (q-d) - 2/T)/d - C)/2 - _ ≤ P - _ ∧
    P - _ ≤ ((B (q+d) - B q + 2/T)/d - C)/2 - _
  constructor <;> linarith only [hb₁,hb₂]

/-- Signed primitive deficit calculated from cell counts, including their zero lag. -/
def binnedGapDeficit (T q : ℝ) : ℝ :=
  (2 * (∫ u in (0 : ℝ)..q, sineGapMass u) -
    (binnedTriangle T (certifiedPitch T) q - q * histogramAtom T)) / q

theorem binnedGapDeficit_sub {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    binnedGapDeficit T q - integratedGapDeficit T q =
      (unfoldedWindowEnergy T q - binnedTriangle T (certifiedPitch T) q)/q := by
  have hW : unfoldedWindowEnergy T q = q * normalizedOrdinateCollision T +
      2 * ∫ u in (0 : ℝ)..q, positiveGapMass T u :=
    physicalTriangle_eq_collision_add_positive_gaps hT hq
  rw [hW, binnedGapDeficit, integratedGapDeficit, histogramAtom_eq_collision hT]
  ring

/-- The finite-bin replacement has vanishing error at every fixed positive width. -/
theorem binnedGapDeficit_error_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => binnedGapDeficit T q - integratedGapDeficit T q) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => 1 / T / q) atTop (𝓝 0) := by
    simpa only [one_div, zero_div] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).div_const q
  have he : ∀ᶠ T : ℝ in atTop,
      |binnedGapDeficit T q - integratedGapDeficit T q| ≤ 1 / T / q := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [binnedGapDeficit_sub hT hq.le, abs_div, abs_of_pos hq, abs_sub_comm]
    exact div_le_div_of_nonneg_right (certifiedTriangle_error (zero_lt_one.trans hT) q) hq.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
  · exact he.mono fun _ ht => by simpa only [one_div] using (abs_le.mp ht).1
  · exact he.mono fun _ ht => (abs_le.mp ht).2

/-- The remaining arithmetic obligation is now a limit of explicit finite
cell-count quadratic forms, at rational widths, on one prescribed mesh. -/
theorem positiveGapPCC_iff_binnedGapDeficit :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => binnedGapDeficit T q) atTop (𝓝 0) := by
  rw [positiveGapPCC_iff_rationalIntegratedGapDeficit]
  constructor
  · intro h q hq
    have he := binnedGapDeficit_error_tendsto (by exact_mod_cast hq : 0 < (q : ℝ))
    simpa only [sub_add_cancel, zero_add] using he.add (h q hq)
  · intro h q hq
    have he := binnedGapDeficit_error_tendsto (by exact_mod_cast hq : 0 < (q : ℝ))
    simpa only [sub_sub_cancel, sub_zero] using (h q hq).sub he

/-- Exact form of the signed comparison at every positive rational width,
with its arithmetic premise expressed entirely in ordinate cell counts. -/
theorem rational_signed_sine_iff_binned_deficits :
    (∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => sampledArgumentIncrement T q) atTop
      (𝓝 (-(∫ x in (0 : ℝ)..(q : ℝ), Real.sinc (Real.pi * x) ^ 2)))) ↔
      ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => binnedGapDeficit T q) atTop (𝓝 0) := by
  simpa only [primeSineHoleMass_eq, neg_sub] using
    positiveGapPCC_iff_rationalSampledArgumentIncrement.symm.trans
      positiveGapPCC_iff_binnedGapDeficit

/-- The histogram condition and Fujii's argument-increment upper estimate
suffice for the GLSS count asymptotics, including density-one simplicity. -/
theorem glss_counts_of_binned_deficits
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => binnedGapDeficit T q) atTop (𝓝 0))
    (hf : FujiiArgumentIncrementUpper) : GLSSCountAsymptotics :=
  glss_counts_of_positiveGapPCC (positiveGapPCC_iff_binnedGapDeficit.mpr h) hf

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.signed_increment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_increment_bounds

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.eventually_exact_zero_lag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_exact_zero_lag

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.histogramAtom_eq_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms histogramAtom_eq_collision

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.density_one_of_zero_lag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_one_of_zero_lag

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.rational_signed_sine_iff_binned_deficits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_signed_sine_iff_binned_deficits

/-- info: 'RiemannResearch.Analysis.MontgomeryGapHistogram.glss_counts_of_binned_deficits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glss_counts_of_binned_deficits

end RiemannResearch.Analysis.MontgomeryGapHistogram
