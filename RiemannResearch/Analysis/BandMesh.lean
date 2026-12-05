/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.ReciprocalMellinMesh
import RiemannResearch.Analysis.ActualZeroTriangularIntegral

/-! # Finite signed contour readings for the filtered pair integral

One adaptive tree of inclusive zero-frequency signed contour prefixes
supplies all widths and band radii at a given height. We apply the inverse
cosine transform of the band multiplier to each pair of occupied leaves.
The cosine kernel retains its sign. Each occurrence moves by at most one
cell, including an occurrence on a cell boundary. The resulting error is
at most 24 q B log(T)/T² for all nonnegative q and B at sufficiently large
T. In particular it vanishes at every fixed radius, including B > 1.

The number of contour prefix queries is bounded in ReciprocalMellinMesh.
BandContour permits rounding each prefix after truncation of its right
Euler edge. Other contour sides are still present in each query. These
identities control discretization, leaving an upper bound on the signed
correlation of the prefix increments as an explicit arithmetic input.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
  MontgomeryPositiveGap LowFrequencyMellinPrimeDetector PositiveGapFourierTruncation
  MarkedFourierTail TentFourierInversion TentFourierIntegral PrimeCountingWindow

private def depth (T : ℝ) : ℕ := Nat.clog 2 (reciprocalMeshSize 1 T)

private def cells (T : ℝ) : ℕ := 2 ^ depth T

private def node (T : ℝ) (i : ℕ) : ℝ := (i : ℝ) / (cells T : ℝ) * T

private theorem cells_pos (T : ℝ) : 0 < (cells T : ℝ) := by unfold cells; positivity

private theorem node_mono {T : ℝ} (hT : 0 ≤ T) : Monotone (node T) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij)
    (cells_pos T).le) hT

private theorem node_last (T : ℝ) : node T (cells T) = T := by
  simp only [node, div_self (cells_pos T).ne', one_mul]

private theorem cells_ge (T : ℝ) : T^3 * (1 + (Ncount 0 T : ℝ)) ≤ (cells T : ℝ) := by
  have he : reciprocalMeshSize 1 T ≤ cells T := Nat.le_pow_clog (by decide) _
  rw [← bandContour_prefix_eq_count T]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr he)

/-- The tree can be read repeatedly with different weights without further
contour prefix evaluations. -/
def bandContourRead (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (reciprocalAdaptiveMesh 1 T).tree.read (fun j => f (node T j))

private theorem read_eq_sum {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    bandContourRead T f = ∑ j ∈ Finset.range (cells T),
      ((Ncount 0 (node T (j+1)) : ℝ) - (Ncount 0 (node T j) : ℝ)) * f (node T j) := by
  let P := dyadicPrefixOracle 1 T (depth T)
  have he (j : ℕ) : P j = Ncount 0 (node T j) :=
    meshPrefixNat_eq_count zero_lt_one bandContour_base _
  have hP : Monotone P := by
    intro i j hij
    rw [he, he]
    exact Ncount_mono le_rfl (node_mono hT hij)
  have ht : (reciprocalAdaptiveMesh 1 T).tree =
      RiemannResearch.DyadicPrefix.build P (depth T) 0 (P 0) (P (0 + 2 ^ depth T)) := by
    have h0 : P 0 = meshPrefixNat 1 0 := by simp [P, dyadicPrefixOracle]
    have hn : P (0 + 2 ^ depth T) = meshPrefixNat 1 T := by
      rw [Nat.zero_add, he, meshPrefixNat_eq_count zero_lt_one bandContour_base]
      change Ncount 0 (node T (cells T)) = _
      rw [node_last]
    rw [reciprocalAdaptiveMesh_eq zero_lt_one bandContour_base, h0, hn]
    rfl
  rw [bandContourRead, ht, RiemannResearch.DyadicPrefix.read_build hP]
  simp only [RiemannResearch.DyadicPrefix.full, Nat.zero_add, cells]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_sub (hP (Nat.le_succ j)), he, he]

/-- Each adaptive reading equals a finite weighted sum of increments of the
rounded signed contour with any positive right-edge prime cutoff. -/
theorem bandContourRead_eq_rounded {T : ℝ} (hT : 0 ≤ T) {X : ℕ} (hX : 1 ≤ X) (f : ℝ → ℝ) :
    bandContourRead T f = ∑ j ∈ Finset.range (cells T),
      (roundedTruncatedPrimePrefix X (node T (j+1)) - roundedTruncatedPrimePrefix X (node T j)) *
        f (node T j) := by
  rw [roundedTruncatedPrimePrefix_eq hX]
  simp only [bandContour_prefix_eq_count]
  exact read_eq_sum hT f

private theorem exists_cell (x : ℝ) (u : ℕ → ℝ) (h₀ : u 0 < x) (m : ℕ) :
    x ≤ u m → ∃ j, j < m ∧ u j < x ∧ x ≤ u (j + 1) := by
  induction m with
  | zero => exact fun h => (h₀.not_ge h).elim
  | succ m ih =>
    intro h
    by_cases hh : x ≤ u m
    · obtain ⟨j,hj,hjx,hxj⟩ := ih hh
      exact ⟨j, hj.trans (Nat.lt_succ_self m), hjx, hxj⟩
    · exact ⟨m, Nat.lt_succ_self m, lt_of_not_ge hh, h⟩

/-- A single assignment of all actual occurrences to leaves works for every
function used in the tree. This assignment is only used in the proof. -/
private theorem read_eq_occurrences {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : Copies T → ℝ, (∀ i, |x i - copyOrdinate T i| ≤ T / (cells T : ℝ)) ∧
      ∀ f : ℝ → ℝ, bandContourRead T f = ∑ i : Copies T, f (x i) := by
  classical
  let a := copyOrdinate T
  have hm := node_mono hT
  have he (i : Copies T) : ∃ j, j < cells T ∧ node T j < a i ∧ a i ≤ node T (j+1) := by
    have h0 : node T 0 < a i := by
      simpa only [node, Nat.cast_zero, zero_div, zero_mul] using (show 0 < a i from
        (mem_cutoff.mp i.1.property).2.1)
    apply exists_cell (a i) (node T) h0 (cells T)
    rw [node_last]
    exact (mem_cutoff.mp i.1.property).2.2
  choose k hk hlo hhi using he
  refine ⟨fun i => node T (k i), ?_, ?_⟩
  · intro i
    change |node T (k i) - a i| ≤ _
    rw [abs_of_neg (sub_neg.mpr (hlo i)), neg_sub]
    calc
      _ ≤ node T (k i+1) - node T (k i) := sub_le_sub_right (hhi i) _
      _ = _ := by dsimp only [node]; push_cast; ring
  have hcount (j : ℕ) (hj : j ∈ Finset.range (cells T)) :
      (Ncount 0 (node T (j+1)) : ℝ) - (Ncount 0 (node T j) : ℝ) =
        ∑ i : Copies T, if j = k i then (1 : ℝ) else 0 := by
    have hj' := Finset.mem_range.mp hj
    have hju : node T (j+1) ≤ T := (hm (Nat.succ_le_of_lt hj')).trans_eq (node_last T)
    have hjl : node T j ≤ T := (hm hj'.le).trans_eq (node_last T)
    rw [cumulative_copy_steps hju, cumulative_copy_steps hjl, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (if a i ≤ node T (j+1) then (1 : ℝ) else 0) -
      (if a i ≤ node T j then 1 else 0) = _
    rcases lt_trichotomy j (k i) with h | rfl | h
    · have hu := (hm (Nat.succ_le_of_lt h)).trans_lt (hlo i)
      have hl := (hm h.le).trans_lt (hlo i)
      simp only [hu.not_ge, hl.not_ge, h.ne, if_false, sub_self]
    · simp [hhi, (hlo i).not_ge]
    · have hl := (hhi i).trans (hm (Nat.succ_le_of_lt h))
      have hu := hl.trans (hm (Nat.le_succ j))
      simp [hl, hu, h.ne']
  intro f
  rw [read_eq_sum hT]
  calc
    _ = ∑ j ∈ Finset.range (cells T), ∑ i : Copies T, if j = k i then f (node T j) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcount j hj, Finset.sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.mem_range.mpr (hk i)]

private def region (B : ℝ) : Set ℝ := {α : ℝ | B ≤ |α|}ᶜ

/-- Signed inverse cosine transform on the specified band. -/
def bandCosineKernel (q B z : ℝ) : ℝ :=
  ∫ α in region B, zeroSumFilter q α * Real.cos (z * α)

/-- Finite signed correlations of the contour count increments. The same
tree of counts supplies both arguments of the kernel. -/
def bandContourMeshEnergy (T q B : ℝ) : ℝ :=
  bandContourRead T (fun x => bandContourRead T (fun y =>
    bandCosineKernel q B ((x-y) * Real.log T))) / unfoldedCutoff T

private theorem filter_integrable_mesh (q : ℝ) : Integrable (zeroSumFilter q) :=
  ((tentTransform_integrable_complex q).re.const_mul 8).sub
    (tentTransform_integrable_complex (2*q)).re

private theorem kernel_integrable (q z : ℝ) :
    Integrable (fun α : ℝ => zeroSumFilter q α * Real.cos (z * α)) := by
  have hi := filter_integrable_mesh q
  apply hi.mono' (hi.aestronglyMeasurable.mul
    (show Continuous (fun α : ℝ => Real.cos (z*α)) by fun_prop).aestronglyMeasurable)
  filter_upwards with α
  change ‖zeroSumFilter q α * Real.cos (z*α)‖ ≤ zeroSumFilter q α
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zeroSumFilter_nonneg q α)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (z*α))
    (zeroSumFilter_nonneg q α)

private theorem filter_integral_mesh {q : ℝ} (hq : 0 ≤ q) :
    (∫ α : ℝ, zeroSumFilter q α) = 6*q := by
  have hm {v : ℝ} (hv : 0 ≤ v) : (∫ a : ℝ, tentTransform v a) = v := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal (μ := volume) (f := tentTransform v)]
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      tent, abs_zero, sub_zero, max_eq_left hv] using integral_tentTransform_phase v hv 0
  have hi (v : ℝ) : Integrable (tentTransform v) := (tentTransform_integrable_complex v).re
  unfold zeroSumFilter
  rw [integral_sub ((hi q).const_mul 8) (hi (2*q)), integral_const_mul, hm hq,
    hm (show 0 ≤ 2*q by positivity)]
  ring

theorem bandCosineKernel_lipschitz {q B : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) (x y : ℝ) :
    |bandCosineKernel q B x - bandCosineKernel q B y| ≤ 6*q*B*|x-y| := by
  have hi := filter_integrable_mesh q
  have hm : MeasurableSet (region B) :=
    (measurableSet_le measurable_const measurable_id.abs).compl
  have hsum : (∫ α in region B, zeroSumFilter q α) ≤ 6*q := by
    rw [← filter_integral_mesh hq]
    exact setIntegral_le_integral hi (Eventually.of_forall (zeroSumFilter_nonneg q))
  have hx := (kernel_integrable q x).integrableOn (s := region B)
  have hy := (kernel_integrable q y).integrableOn (s := region B)
  let f := fun α => zeroSumFilter q α * Real.cos (x*α) - zeroSumFilter q α * Real.cos (y*α)
  rw [bandCosineKernel, bandCosineKernel, ← integral_sub hx hy, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ α in region B, ‖f α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in region B, zeroSumFilter q α * (B*|x-y|) := by
      apply integral_mono_ae (hx.sub hy).norm (hi.mul_const _).integrableOn
      filter_upwards [ae_restrict_mem (μ := volume) hm] with α hα
      have ha : |α| ≤ B := (lt_of_not_ge (show ¬ B ≤ |α| from hα)).le
      have hd := Real.abs_cos_sub_cos_le (x*α) (y*α)
      rw [← sub_mul, abs_mul, mul_comm |x-y|] at hd
      change ‖zeroSumFilter q α * Real.cos (x*α) - zeroSumFilter q α * Real.cos (y*α)‖ ≤ _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (zeroSumFilter_nonneg q α)]
      exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
        (zeroSumFilter_nonneg q α)
    _ ≤ _ := by
      rw [integral_mul_const]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hsum (mul_nonneg hB (abs_nonneg (x-y)))

private theorem projected_power_pairs (T α : ℝ) :
    projectedZeroPower T α = ∑ i : Copies T, ∑ j : Copies T,
      Real.cos (((copyOrdinate T i - copyOrdinate T j) * Real.log T) * α) := by
  rw [projectedZeroPower, bandContour_amplitude_eq_ordinateSum, ← Complex.normSq_eq_norm_sq,
    ← actual_occurrenceAmplitude, occurrenceAmplitude_normSq]
  simp only [mul_assoc, mul_comm α (Real.log T)]

theorem zeroSumFilterBandEnergy_eq_cosinePairs (T q B : ℝ) :
    zeroSumFilterBandEnergy T q B = (∑ i : Copies T, ∑ j : Copies T,
      bandCosineKernel q B ((copyOrdinate T i - copyOrdinate T j) * Real.log T)) /
        unfoldedCutoff T := by
  let z (i j : Copies T) := (copyOrdinate T i - copyOrdinate T j) * Real.log T
  let F (i j : Copies T) (α : ℝ) := zeroSumFilter q α * Real.cos (z i j * α)
  have hf (i j : Copies T) : IntegrableOn (F i j) (region B) := (kernel_integrable q _).integrableOn
  unfold zeroSumFilterBandEnergy
  simp_rw [projected_power_pairs, Finset.mul_sum]
  change (∫ α in region B, ∑ i : Copies T, ∑ j : Copies T, F i j α) / unfoldedCutoff T =
    (∑ i : Copies T, ∑ j : Copies T, ∫ α in region B, F i j α) / unfoldedCutoff T
  rw [integral_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hf i j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hf i j)

theorem bandContourMeshEnergy_error {T q B : ℝ} (hT : 1 < T) (hq : 0 ≤ q) (hB : 0 ≤ B) :
    |bandContourMeshEnergy T q B - zeroSumFilterBandEnergy T q B| ≤
      ((Ncount 0 T : ℝ) / unfoldedCutoff T) * (12*q*B*Real.log T) / T^2 := by
  have ht : 0 < T := zero_lt_one.trans hT
  have hl := (Real.log_pos hT).le
  have hD : 0 < unfoldedCutoff T := div_pos (mul_pos ht (Real.log_pos hT)) (by positivity)
  let N : ℝ := Ncount 0 T
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := T / (cells T : ℝ)
  have hδ : N * δ ≤ 1/T^2 := by
    dsimp only [N, δ]
    rw [← mul_div_assoc, div_le_div_iff₀ (cells_pos T) (sq_pos_of_pos ht)]
    nlinarith only [cells_ge T, pow_nonneg ht.le 3]
  obtain ⟨x,hx,hr⟩ := read_eq_occurrences ht.le
  let a := copyOrdinate T
  let K := fun t u => bandCosineKernel q B ((t-u) * Real.log T)
  let c := 12*q*B*Real.log T
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hp (i j : Copies T) : |K (x i) (x j) - K (a i) (a j)| ≤ c * δ := by
    have hgap : |(x i-x j)-(a i-a j)| ≤ 2*δ := by
      rw [show (x i-x j)-(a i-a j) = (x i-a i)-(x j-a j) by ring, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hx i) (hx j))
    apply (bandCosineKernel_lipschitz hq hB _ _).trans
    rw [← sub_mul, abs_mul, abs_of_nonneg hl]
    calc
      _ ≤ 6*q*B*((2*δ)*Real.log T) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hgap hl) (by positivity)
      _ = _ := by dsimp only [c]; ring
  have hrow (i : Copies T) :
      |∑ j : Copies T, (K (x i) (x j) - K (a i) (a j))| ≤ N * (c*δ) := by
    calc
      _ ≤ ∑ j : Copies T, |K (x i) (x j) - K (a i) (a j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Copies T, c*δ := Finset.sum_le_sum fun j _ => hp i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, N]
  have hs : |∑ i : Copies T, ∑ j : Copies T, (K (x i) (x j) - K (a i) (a j))| ≤
      N * (N * (c*δ)) := by
    calc
      _ ≤ ∑ i : Copies T, |∑ j : Copies T, (K (x i) (x j) - K (a i) (a j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Copies T, N * (c*δ) := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, N]
  rw [zeroSumFilterBandEnergy_eq_cosinePairs, bandContourMeshEnergy]
  simp_rw [hr]
  rw [← sub_div, abs_div, abs_of_pos hD]
  simp only [Finset.sum_sub_distrib] at hs
  calc
    _ ≤ N * (N * (c*δ)) / unfoldedCutoff T := div_le_div_of_nonneg_right hs hD.le
    _ = (N / unfoldedCutoff T * c) * (N * δ) := by ring
    _ ≤ (N / unfoldedCutoff T * c) * (1/T^2) :=
      mul_le_mul_of_nonneg_left hδ (mul_nonneg (div_nonneg hN hD.le) hc)
    _ = _ := by simp only [N, c, div_eq_mul_inv, one_mul]

theorem eventually_bandContourMeshEnergy_error :
    ∀ᶠ T : ℝ in atTop, ∀ q B : ℝ, 0 ≤ q → 0 ≤ B →
      |bandContourMeshEnergy T q B - zeroSumFilterBandEnergy T q B| ≤
        24*q*B*Real.log T/T^2 := by
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [hN.eventually_lt_const (by norm_num : (1 : ℝ) < 2), eventually_gt_atTop (1 : ℝ)]
    with T hN hT q B hq hB
  have hl := (Real.log_pos hT).le
  apply (bandContourMeshEnergy_error hT hq hB).trans
  rw [show (24:ℝ)*q*B*Real.log T = 2*(12*q*B*Real.log T) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN.le (by positivity)) (sq_nonneg T)

theorem bandContourMeshEnergy_sub_tendsto_zero {q B : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) :
    Tendsto (fun T : ℝ => bandContourMeshEnergy T q B - zeroSumFilterBandEnergy T q B)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => 24*q*B/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_bandContourMeshEnergy_error, eventually_gt_atTop (0 : ℝ)] with T he hT
  rw [Real.norm_eq_abs]
  calc
    _ ≤ 24*q*B*Real.log T/T^2 := he q B hq hB
    _ ≤ 24*q*B*T/T^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hT).trans (sub_le_self _ zero_le_one))
        (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp [hT.ne']

/-- Remaining arithmetic upper bound on the signed finite correlations of
the contour increments, at every fixed width and finite band radius. -/
def BandContourMeshUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ B : ℝ, 1 ≤ B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, bandContourMeshEnergy T q B ≤
      8 * sineWindowEnergy q - sineWindowEnergy (2 * (q : ℝ)) + ε

theorem bandContourMeshUpper_iff : BandContourMeshUpper ↔ ZeroSumFilterBandUpper := by
  constructor <;> intro h q hq B hB ε he
  · have hd := bandContourMeshEnergy_sub_tendsto_zero (q := (q:ℝ))
      (by exact_mod_cast hq.le) (zero_le_one.trans hB)
    filter_upwards [h q hq B hB _ (half_pos he),
      hd.eventually_const_lt (neg_lt_zero.mpr (half_pos he))]
      with T hu hv
    linarith only [hu,hv]
  · have hd := bandContourMeshEnergy_sub_tendsto_zero (q := (q:ℝ))
      (by exact_mod_cast hq.le) (zero_le_one.trans hB)
    filter_upwards [h q hq B hB _ (half_pos he), hd.eventually_lt_const (half_pos he)] with T hu hv
    linarith only [hu,hv]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
