/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualInghamMollifierMoment
import RiemannResearch.Analysis.DyadicInverseMiddleCoefficients
import RiemannResearch.Analysis.DyadicInverseWeightedMoment
import RiemannResearch.Analysis.MiddleShiftMoment
import RiemannResearch.Analysis.DirichletTailMeanSquare
import Mathlib.Tactic

/-!
# Centered Fourier coefficients of the genuine middle Dirichlet block

The physical block is `tailPartial q (1/2) U N`, on indices U+1,...,U+N.
Subtracting the mean of the actual mollified zeta weight kills each diagonal
frequency exactly. The remaining entries retain their real signs. The
Montgomery–Vaughan mean-value estimate (https://doi.org/10.1112/jlms/s2-8.1.73)
controls the separate mean term from explicit coefficient budgets.
-/

noncomputable section
open MeasureTheory Complex
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare ZeroOrdinate

/-- The physical critical-line weight for an arbitrary finite mollifier. -/
def criticalMollifierWeight (m : ℕ → ℂ) (D : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) * tailPartial m (1 / 2) 0 D t‖ ^ 2

theorem continuous_criticalMollifierWeight (m : ℕ → ℂ) (D : ℕ) :
    Continuous (criticalMollifierWeight m D) :=
  (InghamMollifier.continuous_critical_zeta.mul (continuous_tailPartial m (1 / 2) 0 D)).norm.pow 2

/-- Fourier coefficient of the centered weight, with the positive phase convention. -/
def centeredWeightFourier (w : ℝ → ℝ) (a b ξ : ℝ) : ℂ :=
  ∫ t in a..b, ((w t - intervalWeightMean w a b : ℝ) : ℂ) * phase ξ t

theorem centeredWeightFourier_zero (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a < b) : centeredWeightFourier w a b 0 = 0 := by
  have h := (centeredWeightPrimitive_endpoints w hw hab).2
  simp only [centeredWeightFourier, phase_zero, mul_one, intervalIntegral.integral_ofReal]
  simpa only [centeredWeightPrimitive, Complex.ofReal_eq_zero] using h

/-- A signed pair in the middle block at the physical logarithmic frequency. -/
def centeredBlockEntry (w : ℝ → ℝ) (q : ℕ → ℂ) (a b : ℝ) (n m : ℕ) : ℝ :=
  (tailCoefficient q (1 / 2) n * star (tailCoefficient q (1 / 2) m) *
    centeredWeightFourier w a b (Real.log m - Real.log n)).re

theorem centeredBlockEntry_self (w : ℝ → ℝ) (q : ℕ → ℂ) (hw : Continuous w)
    {a b : ℝ} (hab : a < b) (n : ℕ) : centeredBlockEntry w q a b n n = 0 := by
  simp [centeredBlockEntry, centeredWeightFourier_zero w hw hab]

private theorem pairEntry_centered_eq (w : ℝ → ℝ) (q : ℕ → ℂ) (hw : Continuous w)
    (a b : ℝ) (n m : ℕ) :
    MiddleInverse.pairEntry (fun t => w t - intervalWeightMean w a b)
      (tailTerm q (1 / 2)) a b n m = centeredBlockEntry w q a b n m := by
  let A := tailCoefficient q (1 / 2) n * star (tailCoefficient q (1 / 2) m)
  let ξ := Real.log m - Real.log n
  let v := fun t => w t - intervalWeightMean w a b
  have point (t : ℝ) : (tailTerm q (1 / 2) n t) * star (tailTerm q (1 / 2) m t) =
      A * phase ξ t := by
    have hξ : ξ = -Real.log n - (-Real.log m) := by dsimp [ξ]; ring
    rw [hξ, phase_sub]
    simp only [tailTerm, A, star_mul]
    ring
  have he (t : ℝ) : v t * ((tailTerm q (1 / 2) n t).re * (tailTerm q (1 / 2) m t).re +
      (tailTerm q (1 / 2) n t).im * (tailTerm q (1 / 2) m t).im) =
      (A * ((v t : ℂ) * phase ξ t)).re := by
    have h := congrArg Complex.re (point t)
    rw [show A * ((v t : ℂ) * phase ξ t) = (v t : ℂ) * (A * phase ξ t) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← h]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hi : IntervalIntegrable (fun t => A * ((v t : ℂ) * phase ξ t)) volume a b := by
    apply Continuous.intervalIntegrable
    dsimp [v, phase]
    fun_prop
  change (∫ t in a..b, v t * _) = (A * ∫ t in a..b, (v t : ℂ) * phase ξ t).re
  simp_rw [he]
  rw [← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral, Complex.sub_re]
  exact congrArg₂ (· - ·) (Complex.reCLM.integral_comp_comm hi.1)
    (Complex.reCLM.integral_comp_comm hi.2)

/-- Exact mean contribution and centered signed pairs of the physical middle.
The sum includes diagonal entries, all of which vanish by `centeredBlockEntry_self`. -/
theorem middle_block_fourier_identity (w : ℝ → ℝ) (q : ℕ → ℂ) (U N : ℕ)
    (hw : Continuous w) (a b : ℝ) :
    (∫ t in a..b, w t * ‖tailPartial q (1 / 2) U N t‖ ^ 2) =
      intervalWeightMean w a b * (∫ t in a..b, ‖tailPartial q (1 / 2) U N t‖ ^ 2) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        centeredBlockEntry w q a b (i + U + 1) (j + U + 1) := by
  let v := fun t => w t - intervalWeightMean w a b
  let P := fun t => ‖tailPartial q (1 / 2) U N t‖ ^ 2
  have hP : Continuous P := (continuous_tailPartial q (1 / 2) U N).norm.pow 2
  have hv : Continuous v := hw.sub continuous_const
  have hs := MiddleInverse.integral_square_eq_pair_sum (Finset.range N) v
    (fun i => tailTerm q (1 / 2) (i + U + 1)) a b hv
    (fun i => by unfold tailTerm phase; fun_prop)
  have hp (i j : ℕ) :
      MiddleInverse.pairEntry v (fun i => tailTerm q (1 / 2) (i + U + 1)) a b i j =
        centeredBlockEntry w q a b (i + U + 1) (j + U + 1) :=
    pairEntry_centered_eq w q hw a b _ _
  simp_rw [← tailPartial_eq_sum_range, hp] at hs
  have he : (fun t => w t * P t) =
      fun t => intervalWeightMean w a b * P t + v t * P t := by
    funext t; dsimp [v]; ring
  change (∫ t in a..b, w t * P t) = intervalWeightMean w a b * (∫ t in a..b, P t) + _
  rw [he, intervalIntegral.integral_add (f := fun t => intervalWeightMean w a b * P t)
    (g := fun t => v t * P t) ((continuous_const.mul hP).intervalIntegrable _ _)
    ((hv.mul hP).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  exact congrArg (_ + ·) hs

/-- The signed sum over selected physical pairs. The mask takes the original
natural indices, so it can combine additive and logarithmic shift cutoffs. -/
def centeredMiddleShiftSum (w : ℝ → ℝ) (q : ℕ → ℂ) (a b : ℝ)
    (U N : ℕ) (keep : ℕ → ℕ → Bool) : ℝ :=
  MiddleInverse.maskedPairSum (Finset.range N)
    (fun i j => keep (i + U + 1) (j + U + 1))
    (fun i j => centeredBlockEntry w q a b (i + U + 1) (j + U + 1))

/-- Coefficient-only majorant for the mean square of the unweighted block. -/
def middleMeanSquareBudget (q : ℕ → ℂ) (a b : ℝ) (U N : ℕ) : ℝ :=
  (b - a) * (∑ k ∈ Finset.range N, coefficientSquareWeight q 1 (k + U + 1)) +
    52 * (∑ k ∈ Finset.range N, coefficientSquareWeight q 0 (k + U + 1))

/-- Absolute error in approximating the physical mixed moment by its remote
signed sum, bounded through the coefficient budget and the selected signed sum. -/
theorem middle_block_remote_error_le (w : ℝ → ℝ) (q : ℕ → ℂ)
    (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) {a b : ℝ} (hab : a < b)
    (U N : ℕ) (near : ℕ → ℕ → Bool) :
    |(∫ t in a..b, w t * ‖tailPartial q (1 / 2) U N t‖ ^ 2) -
      centeredMiddleShiftSum w q a b U N (fun i j => !(near i j))| ≤
      intervalWeightMean w a b * middleMeanSquareBudget q a b U N +
        |centeredMiddleShiftSum w q a b U N near| := by
  have hsplit := MiddleInverse.pair_sum_eq_mask_add_complement (Finset.range N)
    (fun i j => near (i + U + 1) (j + U + 1))
    (fun i j => centeredBlockEntry w q a b (i + U + 1) (j + U + 1))
  have heq := middle_block_fourier_identity w q U N hw a b
  rw [hsplit] at heq
  change _ = _ + (centeredMiddleShiftSum w q a b U N near +
    centeredMiddleShiftSum w q a b U N (fun i j => !(near i j))) at heq
  have hmv := abs_tailPartial_mean_square_sub_diagonal_le q (1 / 2) U N a b
  norm_num only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self] at hmv
  have hupper : (∫ t in a..b, ‖tailPartial q (1 / 2) U N t‖ ^ 2) ≤
      middleMeanSquareBudget q a b U N := by
    unfold middleMeanSquareBudget
    linarith only [(abs_le.mp hmv).2]
  have hm : 0 ≤ intervalWeightMean w a b :=
    div_nonneg (intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le hw₀)
      (sub_nonneg.mpr hab.le)
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun t => sq_nonneg ‖tailPartial q (1 / 2) U N t‖)
  rw [heq, show ∀ x y z : ℝ, x + (y + z) - z = x + y by intros; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_of_nonneg (mul_nonneg hm hp)]
  exact mul_le_mul_of_nonneg_left hupper hm

/-- On the dyadic interval for the actual critical-line mollifier, the linear
second moment is equivalent to a one-sided bound on the complementary signed
Fourier pairs. The coefficient and selected-pair estimates are explicit inputs. -/
theorem critical_middle_second_iff_remote_fourier
    (m q : ℝ → ℕ → ℂ) (D U N : ℝ → ℕ) (near : ℝ → ℕ → ℕ → Bool)
    {S₀ B C : ℝ} (hS₀ : 0 < S₀)
    (hmean : ∀ S ≥ S₀, intervalWeightMean (criticalMollifierWeight (m S) (D S))
      (2 * S / 3) (3 * S) * middleMeanSquareBudget (q S) (2 * S / 3) (3 * S) (U S) (N S)
        ≤ B * S)
    (hnear : ∀ S ≥ S₀, |centeredMiddleShiftSum (criticalMollifierWeight (m S) (D S))
      (q S) (2 * S / 3) (3 * S) (U S) (N S) (near S)| ≤ C * S) :
    (∃ K : ℝ, ∀ S ≥ S₀, (∫ t in 2 * S / 3..3 * S,
      criticalMollifierWeight (m S) (D S) t * ‖tailPartial (q S) (1 / 2) (U S) (N S) t‖ ^ 2)
        ≤ K * S) ↔
    (∃ K : ℝ, ∀ S ≥ S₀, centeredMiddleShiftSum (criticalMollifierWeight (m S) (D S))
      (q S) (2 * S / 3) (3 * S) (U S) (N S) (fun i j => !(near S i j)) ≤ K * S) := by
  have he (S : ℝ) (hS : S₀ ≤ S) := abs_le.mp ((middle_block_remote_error_le
    (criticalMollifierWeight (m S) (D S)) (q S) (continuous_criticalMollifierWeight _ _)
    (fun t => sq_nonneg _) (show 2 * S / 3 < 3 * S by linarith)
    (U S) (N S) (near S)).trans (add_le_add (hmean S hS) (hnear S hS)))
  constructor <;> rintro ⟨K, hK⟩ <;> refine ⟨K + B + C, ?_⟩ <;> intro S hS
  · linarith only [(he S hS).1, hK S hS, add_mul K B S, add_mul (K + B) C S]
  · linarith only [(he S hS).2, hK S hS, add_mul K B S, add_mul (K + B) C S]

/-- Total energy of the disjoint packets, summed once per occupied label.
The label takes the original coefficient index throughout. -/
def middlePacketEnergy (w : ℝ → ℝ) (q : ℕ → ℂ) (a b : ℝ)
    (U N : ℕ) (label : ℕ → ℕ) : ℝ :=
  let s := Finset.range N
  let L := fun i => label (i + U + 1)
  ∑ k ∈ s.image L, ∫ t in a..b, w t *
    ‖∑ i ∈ s.filter (fun i => L i = k), tailTerm q (1 / 2) (i + U + 1) t‖ ^ 2

/-- Ordered signed pairs belonging to distinct packets, with the full physical weight. -/
def middleCrossPacketSum (w : ℝ → ℝ) (q : ℕ → ℂ) (a b : ℝ)
    (U N : ℕ) (label : ℕ → ℕ) : ℝ :=
  MiddleInverse.maskedPairSum (Finset.range N)
    (fun i j => !(decide (label (i + U + 1) = label (j + U + 1))))
    (MiddleInverse.pairEntry w (fun i => tailTerm q (1 / 2) (i + U + 1)) a b)

/-- An arbitrary disjoint partition of the physical middle separates its
energy exactly into the sum of individual packet energies and one signed
cross-packet sum. The number of packets is unrestricted. -/
theorem middle_block_packet_identity (w : ℝ → ℝ) (q : ℕ → ℂ) (hw : Continuous w)
    (a b : ℝ) (U N : ℕ) (label : ℕ → ℕ) :
    (∫ t in a..b, w t * ‖tailPartial q (1 / 2) U N t‖ ^ 2) =
      middlePacketEnergy w q a b U N label + middleCrossPacketSum w q a b U N label := by
  let s := Finset.range N
  let L := fun i => label (i + U + 1)
  let f := fun i => tailTerm q (1 / 2) (i + U + 1)
  let e := MiddleInverse.pairEntry w f a b
  let same := fun i j => decide (L i = L j)
  have hf (i : ℕ) : Continuous (f i) := by unfold f tailTerm phase; fun_prop
  have hfull := MiddleInverse.integral_square_eq_pair_sum s w f a b hw hf
  have hsplit := MiddleInverse.pair_sum_eq_mask_add_complement s same e
  have hwithin : middlePacketEnergy w q a b U N label = MiddleInverse.maskedPairSum s same e := by
    change (∑ k ∈ s.image L, ∫ t in a..b, w t * ‖∑ i ∈ s.filter (fun i => L i = k), f i t‖ ^ 2) = _
    calc
      _ = ∑ k ∈ s.image L, ∑ i ∈ s.filter (fun i => L i = k),
            ∑ j ∈ s.filter (fun j => L j = k), e i j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact MiddleInverse.integral_square_eq_pair_sum _ w f a b hw hf
      _ = ∑ k ∈ s.image L, ∑ i ∈ s, ∑ j ∈ s,
            if L i = k ∧ L j = k then e i j else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hik : L i = k <;> simp [hik]
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s.image L,
            if L i = k ∧ L j = k then e i j else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = _ := by
        unfold MiddleInverse.maskedPairSum
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : L i = L j
        · simp [same, hij, Finset.mem_image_of_mem L hj]
        · have hno (k : ℕ) : ¬(L i = k ∧ L j = k) := fun h => hij (h.1.trans h.2.symm)
          simp [same, hij, hno]
  change (∫ t in a..b, w t * ‖tailPartial q (1 / 2) U N t‖ ^ 2) =
    middlePacketEnergy w q a b U N label + MiddleInverse.maskedPairSum s (fun i j => !(same i j)) e
  rw [hwithin, ← hsplit]
  simpa only [s, f, ← tailPartial_eq_sum_range] using hfull

/-- A linear budget for the sum of all packet energies leaves precisely a
one-sided upper bound on the signed sum between distinct packets. Each
height may have its own partition and its own number of occupied packets. -/
theorem critical_middle_second_iff_cross_packets
    (m q : ℝ → ℕ → ℂ) (D U N : ℝ → ℕ) (label : ℝ → ℕ → ℕ)
    {S₀ B : ℝ} (hS₀ : 0 < S₀)
    (hpacket : ∀ S ≥ S₀, middlePacketEnergy (criticalMollifierWeight (m S) (D S)) (q S)
      (2 * S / 3) (3 * S) (U S) (N S) (label S) ≤ B * S) :
    (∃ K : ℝ, ∀ S ≥ S₀, (∫ t in 2 * S / 3..3 * S,
      criticalMollifierWeight (m S) (D S) t * ‖tailPartial (q S) (1 / 2) (U S) (N S) t‖ ^ 2)
        ≤ K * S) ↔
    (∃ K : ℝ, ∀ S ≥ S₀, middleCrossPacketSum (criticalMollifierWeight (m S) (D S)) (q S)
      (2 * S / 3) (3 * S) (U S) (N S) (label S) ≤ K * S) := by
  have he (S : ℝ) := middle_block_packet_identity (criticalMollifierWeight (m S) (D S))
    (q S) (continuous_criticalMollifierWeight _ _) (2 * S / 3) (3 * S) (U S) (N S) (label S)
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro S hS
    have hpos : 0 ≤ middlePacketEnergy (criticalMollifierWeight (m S) (D S)) (q S)
        (2 * S / 3) (3 * S) (U S) (N S) (label S) := by
      apply Finset.sum_nonneg
      intro k hk
      apply intervalIntegral.integral_nonneg_of_forall (by linarith)
      intro t
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [he S, hK S hS, hpos]
  · rintro ⟨K, hK⟩
    refine ⟨B + K, ?_⟩
    intro S hS
    linarith only [he S, hpacket S hS, hK S hS, add_mul B K S]

/-- Specialization to the normalized tapered Möbius mollifier and its true
Dirichlet-convolution inverse. The middle stops at the physical integer R. -/
theorem tapered_inverse_middle_packet_identity
    (D U R : ℕ) (taper : ℕ → ℂ) (hD : 1 ≤ D) (htaper : taper 1 = 1)
    (label : ℕ → ℕ) (a b : ℝ) :
    let m := taperedMobiusMollifier D taper
    let q := detectorInverse m (taperedMobiusMollifier_one hD htaper)
    (∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
      tailPartial m (1 / 2) 0 D t * tailPartial q (1 / 2) U (R - U) t‖ ^ 2) =
      middlePacketEnergy (criticalMollifierWeight m D) q a b U (R - U) label +
        middleCrossPacketSum (criticalMollifierWeight m D) q a b U (R - U) label := by
  dsimp only
  let m := taperedMobiusMollifier D taper
  let q := detectorInverse m (taperedMobiusMollifier_one hD htaper)
  simpa only [criticalMollifierWeight, norm_mul, mul_pow] using
    middle_block_packet_identity (criticalMollifierWeight m D) q
      (continuous_criticalMollifierWeight m D) a b U (R - U) label

end RiemannResearch.Analysis.InghamInverse
