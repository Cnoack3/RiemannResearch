/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiagonalHaarCollisions
import RiemannResearch.Analysis.ThreePrimeGapParseval
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ConsecutivePrimeBlockSelection

/-! # Three-prime gap synthesis with coincident orders

Source: the Compact Orbit countable reconstruction question.
All summands landing in the same rounded cell share a character. Keep
their exact complex total in the identity. The bound uses only the
square sum of the absolute coefficient masses of these cells.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

local instance gapCellMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance gapCellBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance gapCellPairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance gapCellPairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- Rounded integer orders of the two successive log ratios. -/
def gapCell (T : ℝ) (p q r : Nat.Primes) (ξ η : ℝ) : ℤ × ℤ :=
  (roundedOrder (logPrimeStep p q) (ξ * (Real.log T / (2 * Real.pi))),
   roundedOrder (logPrimeStep q r) (η * (Real.log T / (2 * Real.pi))))

/-- Exact countable error and its upper bound with arbitrary collisions.
The bound B can be the actual half-span times T / N(T), or smaller if
cancellation in the empirical samples is available. -/
theorem threePrime_gap_reconstruction_collisions {ι : Type*} {T : ℝ}
    {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    (ξ η : ι → ℝ) (a : ι → ℂ) (B : ℝ) :
    let m := fun i => gapCell T p q r (ξ i) (η i)
    let E := fun i => roundedThreePrimeSample T p q r (ξ i) (η i) -
      unfoldedAdjacentGapTransform T (ξ i) (η i)
    let c := fun i => a i * E i
    let v := fun z : ℤ × ℤ => pairWordL2 (ratioWord p q z.1) (ratioWord q r z.2)
    (∀ i, ‖E i‖ ≤ B) →
    (∀ z, Summable (fun i => ‖inMode m a z i‖)) →
    Summable (fun z => (∑' i, ‖inMode m a z i‖) ^ 2) →
    Summable (fun i => c i • v (m i)) ∧
      ‖∑' i, c i • v (m i)‖ ^ 2 = ∑' z, ‖∑' i, inMode m c z i‖ ^ 2 ∧
      ‖∑' i, c i • v (m i)‖ ^ 2 ≤ B ^ 2 * ∑' z, (∑' i, ‖inMode m a z i‖) ^ 2 := by
  intro m E c v hE ha hs
  have hle (z) (i) : ‖inMode m c z i‖ ≤ B * ‖inMode m a z i‖ := by
    by_cases hi : m i = z
    · simp only [inMode, if_pos hi, c, norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
    · simp [inMode, hi]
  have hc (z) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle z) ((ha z).mul_left B)
  have hsq (z) : (∑' i, ‖inMode m c z i‖) ^ 2 ≤ B ^ 2 * (∑' i, ‖inMode m a z i‖) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
    exact ((hc z).tsum_le_tsum (hle z) ((ha z).mul_left B)).trans_eq (tsum_mul_left ..)
  have hmaj := hs.mul_left (B ^ 2)
  have hcs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hmaj
  obtain ⟨hseries, he⟩ := diagonalHaar_parseval_collisions
    (fun z : ℤ × ℤ => ratioWord p q z.1) (fun z => ratioWord q r z.2)
    (two_prime_steps_injective hpq hqr) m c hc hcs
  refine ⟨hseries.summable, he, he.trans_le ?_⟩
  have hbound (z) : ‖∑' i, inMode m c z i‖ ^ 2 ≤ (∑' i, ‖inMode m c z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (hc z)) 2
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbound hcs
  exact (hsum.tsum_le_tsum hbound hcs).trans
    ((hcs.tsum_le_tsum hsq hmaj).trans_eq (tsum_mul_left ..))

/-- One triple works simultaneously for every translated square test, with
an inverse-square gain in the rank of the block in the squared norm. -/
theorem consecutive_block_reconstruction_L2 {ι : Type*} {C : ℝ} (hC : Real.log 3 / 2 < C) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, n ≤ j ∧ j + 2 ≤ 3 * n ∧
      ∀ T : ℝ, 0 ≤ T → ∀ (ξ η : ι → ℝ) (a : ι → ℂ),
        let p := rankedPrime j
        let q := rankedPrime (j + 1)
        let r := rankedPrime (j + 2)
        let m := fun i => gapCell T p q r (ξ i) (η i)
        let E := fun i => roundedThreePrimeSample T p q r (ξ i) (η i) -
          unfoldedAdjacentGapTransform T (ξ i) (η i)
        let v := fun z : ℤ × ℤ => pairWordL2 (ratioWord p q z.1) (ratioWord q r z.2)
        (∀ z, Summable (fun i => ‖inMode m a z i‖)) →
        Summable (fun z => (∑' i, ‖inMode m a z i‖) ^ 2) →
        Summable (fun i => (a i * E i) • v (m i)) ∧
          ‖∑' i, (a i * E i) • v (m i)‖ ^ 2 ≤
            (C / n * (T / (Ncount 0 T : ℝ))) ^ 2 * ∑' z, (∑' i, ‖inMode m a z i‖) ^ 2 := by
  filter_upwards [consecutive_block_reconstruction hC] with n hn
  obtain ⟨j, h₁, h₂, h⟩ := hn
  refine ⟨j, h₁, h₂, ?_⟩
  intro T ht ξ η a p q r m E v ha hs
  have H := threePrime_gap_reconstruction_collisions (T := T)
    (rankedPrime_next j).1 (rankedPrime_next (j + 1)).1 ξ η a _
    (fun i => h T ht (ξ i) (η i)) ha hs
  exact ⟨H.1, H.2.2⟩

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.threePrime_gap_reconstruction_collisions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threePrime_gap_reconstruction_collisions

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.consecutive_block_reconstruction_L2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_block_reconstruction_L2

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
