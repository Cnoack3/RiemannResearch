/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ThreePrimeFrequencyMesh
import RiemannResearch.Analysis.ThreePrimeGapParseval
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.AdjacentGapRoundingCost
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualConsecutiveTripleFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two independent, arbitrarily fine steps on one fixed prime triple

Source: the Compact Orbit question on two neighboring gaps. Choose one
short word by density. Subtract a multiple of it from the first ratio
to obtain an independent second short word. Both gaps use the same
three primes. There is no bound here on the size of the integer orders.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

/-- An integer power of a mixed word in the two prime ratios. -/
def gapMeshWord (p q r : Nat.Primes) (u : ℤ × ℤ) (k : ℤ) : PrimeWord :=
  ratioWord p q (k * u.1) ++ ratioWord q r (k * u.2)

def gapMeshStep (p q r : Nat.Primes) (u : ℤ × ℤ) : ℝ :=
  wordFrequency (ratioWord p q u.1 ++ ratioWord q r u.2)

theorem gapMeshWord_frequency (p q r : Nat.Primes) (u : ℤ × ℤ) (k : ℤ) :
    wordFrequency (gapMeshWord p q r u k) = (k : ℝ) * gapMeshStep p q r u :=
  threePrimeWordFrequency_mul _ _ _ _ _ _

/-- Independence is required on all integer pairs, before any test is chosen. -/
structure IndependentGapMesh (p q r : Nat.Primes) (u v : ℤ × ℤ) : Prop where
  first_pos : 0 < gapMeshStep p q r u
  second_pos : 0 < gapMeshStep p q r v
  independent : Function.Injective (fun z : ℤ × ℤ =>
    wordFrequency (gapMeshWord p q r u z.1 ++ gapMeshWord p q r v z.2))

private theorem gapMesh_independent {p q r : Nat.Primes} (hp : (p : ℕ) < q)
    (hq : (q : ℕ) < r) (a b n : ℤ) (hb : b ≠ 0) :
    Function.Injective (fun z : ℤ × ℤ =>
      wordFrequency (gapMeshWord p q r (a, b) z.1 ++
        gapMeshWord p q r (1 - n * a, -n * b) z.2)) := by
  have hf (k l : ℤ) :
      wordFrequency (gapMeshWord p q r (a, b) k ++
        gapMeshWord p q r (1 - n * a, -n * b) l) =
      gapMeshStep p q r ((k - l*n)*a + l, (k - l*n)*b) := by
    simp only [gapMeshWord, gapMeshStep, wordFrequency_append, ratioWord_frequency]
    push_cast
    ring
  rintro ⟨k,l⟩ ⟨k',l'⟩ h
  change wordFrequency (gapMeshWord p q r (a,b) k ++
      gapMeshWord p q r (1 - n * a, -n * b) l) =
    wordFrequency (gapMeshWord p q r (a,b) k' ++
      gapMeshWord p q r (1 - n * a, -n * b) l') at h
  rw [hf, hf] at h
  have hinj : Function.Injective (gapMeshStep p q r) := two_prime_steps_injective hp hq
  have he := hinj h
  have h₁ : (k-l*n)*a + l = (k'-l'*n)*a + l' := congrArg Prod.fst he
  have h₂ : (k-l*n)*b = (k'-l'*n)*b := congrArg Prod.snd he
  have hk := mul_right_cancel₀ hb h₂
  rw [hk] at h₁
  have hl := add_left_cancel h₁
  subst l'
  exact Prod.ext (by omega) rfl

/-- One pair of words works simultaneously for all heights, all test
frequencies and all Fourier coefficients. The original primes stay fixed. -/
theorem exists_independent_gap_mesh {p q r : Nat.Primes} (hp : (p : ℕ) < q)
    (hq : (q : ℕ) < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℤ × ℤ, IndependentGapMesh p q r u v ∧
      gapMeshStep p q r v < gapMeshStep p q r u ∧ gapMeshStep p q r u < ε := by
  let x := logPrimeStep p q
  have hx : 0 < x := logPrimeStep_pos hp
  obtain ⟨a,b,hd,hd',_⟩ := exists_threePrimeWordFrequency_mesh hp hq (lt_min hε hx)
  let d := gapMeshStep p q r (a,b)
  change 0 < d at hd
  change d < min ε x at hd'
  have hb : b ≠ 0 := by
    intro he
    have hh : d = (a : ℝ) * x := by
      simp [d, gapMeshStep, wordFrequency_append, ratioWord_frequency, he, x]
    have ha : (0 : ℝ) < a := pos_of_mul_pos_left (hh ▸ hd) hx.le
    have h1 : (1 : ℝ) ≤ a := by
      have : (0 : ℤ) < a := by exact_mod_cast ha
      exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    exact (not_le.mpr (lt_min_iff.mp hd').2)
      (by rw [hh]; simpa using mul_le_mul_of_nonneg_right h1 hx.le)
  let n := ⌊x / d⌋
  let v : ℤ × ℤ := (1 - n * a, -n * b)
  have hv : gapMeshStep p q r v = x - (n : ℝ) * d := by
    simp only [v, d, x, gapMeshStep, wordFrequency_append, ratioWord_frequency]
    push_cast
    ring
  have hlo : 0 ≤ gapMeshStep p q r v := by
    rw [hv]
    exact sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le _))
  have hhi : gapMeshStep p q r v < d := by
    rw [hv]
    have h : x < ((n : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
    linarith only [h]
  have hi := gapMesh_independent hp hq a b n hb
  have hne : gapMeshStep p q r v ≠ 0 := by
    intro hz
    change gapMeshStep p q r (1 - n * a, -n * b) = 0 at hz
    have he : ((0,1) : ℤ × ℤ) = (0,0) := hi (by
      simp only [wordFrequency_append, gapMeshWord_frequency, hz, Int.cast_zero,
        zero_mul, mul_zero, add_zero])
    simp at he
  exact ⟨(a,b),v,⟨hd,lt_of_le_of_ne hlo (Ne.symm hne),hi⟩,hhi,(lt_min_iff.mp hd').1⟩

/-- The two orders, now in the new ratio coordinates. -/
def gapMeshCell (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ) (ξ η : ℝ) : ℤ × ℤ :=
  (roundedOrder (gapMeshStep p q r u) (ξ * (Real.log T / (2 * Real.pi))),
   roundedOrder (gapMeshStep p q r v) (η * (Real.log T / (2 * Real.pi))))

/-- Literal samples at three consecutive zero occurrences. -/
def gapMeshSample (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ) (k l : ℤ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - 2),
    character (gapMeshWord p q r u (-k)) (phasePoint (cutoffOrdinate T j)) *
    character (gapMeshWord p q r u k ++ gapMeshWord p q r v (-l))
      (phasePoint (cutoffOrdinate T (j + 1))) *
    character (gapMeshWord p q r v l) (phasePoint (cutoffOrdinate T (j + 2)))) /
      (Ncount 0 T : ℂ)

theorem gapMeshSample_eq (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ) (k l : ℤ) :
    gapMeshSample T p q r u v k l =
      markedAdjacentGapMean T 0 (k * gapMeshStep p q r u) (l * gapMeshStep p q r v) := by
  let x := (k : ℝ) * gapMeshStep p q r u
  let y := (l : ℝ) * gapMeshStep p q r v
  have he : gapMeshSample T p q r u v k l =
      interiorTriplePhaseSum T (-x) (x-y) y / (Ncount 0 T : ℂ) := by
    unfold gapMeshSample interiorTriplePhaseSum
    simp only [character_phasePoint, wordFrequency_append, gapMeshWord_frequency,
      Int.cast_neg, neg_mul, sub_eq_add_neg, x, y]
  rw [he, interiorTriple_eq_markedGap, show -x + (x-y) + y = 0 by ring, sub_add_cancel]

def roundedGapMesh (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ) (ξ η : ℝ) : ℂ :=
  let z := gapMeshCell T p q r u v ξ η
  gapMeshSample T p q r u v z.1 z.2

/-- The original sample is recovered at the coordinate vectors. -/
theorem roundedGapMesh_standard (T : ℝ) (p q r : Nat.Primes) (ξ η : ℝ) :
    roundedGapMesh T p q r (1,0) (0,1) ξ η = roundedThreePrimeSample T p q r ξ η := by
  simp [roundedGapMesh, gapMeshCell, gapMeshSample_eq, roundedThreePrimeSample,
    resonantThreePrimeSample_eq, gapMeshStep, wordFrequency_append, ratioWord_frequency]

/-- In particular the original two unmixed steps are admissible. -/
theorem standard_gap_mesh {p q r : Nat.Primes} (hp : (p : ℕ) < q) (hq : (q : ℕ) < r) :
    IndependentGapMesh p q r (1,0) (0,1) := by
  refine ⟨?_,?_,?_⟩
  · simpa [gapMeshStep, wordFrequency_append, ratioWord_frequency] using logPrimeStep_pos hp
  · simpa [gapMeshStep, wordFrequency_append, ratioWord_frequency] using logPrimeStep_pos hq
  · intro z z' he
    apply two_prime_steps_injective hp hq
    simpa [gapMeshWord, wordFrequency_append, ratioWord_frequency] using he

def gapMeshBudget (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ) : ℝ :=
  (gapMeshStep p q r u + gapMeshStep p q r v) / 2 *
    ((T - cutoffOrdinate T 0) / (Ncount 0 T : ℝ))

theorem IndependentGapMesh.error {T : ℝ} {p q r : Nat.Primes}
    {u v : ℤ × ℤ} (h : IndependentGapMesh p q r u v) (ξ η : ℝ) :
    ‖roundedGapMesh T p q r u v ξ η - unfoldedAdjacentGapTransform T ξ η‖ ≤
      gapMeshBudget T p q r u v := by
  unfold roundedGapMesh unfoldedAdjacentGapTransform
  simp only [gapMeshCell, gapMeshSample_eq]
  apply (markedAdjacentGapMean_residual _ _ _ _ _ _).trans
  apply (gapPairResidualCost_le _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg
    (sub_nonneg.mpr (cutoffOrdinate_le T 0)) (Nat.cast_nonneg _))
  exact (add_le_add (roundedOrder_error h.first_pos _) (roundedOrder_error h.second_pos _)).trans_eq
    (by ring)

/-- Arbitrarily small uniform prefactor for a fixed triple. -/
theorem exists_gap_mesh_uniform_error {p q r : Nat.Primes} (hp : (p : ℕ) < q)
    (hq : (q : ℕ) < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℤ × ℤ, IndependentGapMesh p q r u v ∧ ∀ T : ℝ, 0 ≤ T → ∀ ξ η : ℝ,
      ‖roundedGapMesh T p q r u v ξ η - unfoldedAdjacentGapTransform T ξ η‖ ≤
        ε * (T / (Ncount 0 T : ℝ)) := by
  obtain ⟨u,v,h,hv,hu⟩ := exists_independent_gap_mesh hp hq hε
  refine ⟨u,v,h,fun T ht ξ η => (h.error ξ η).trans ?_⟩
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases hn : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hn).1.le
    rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
    exact ht
  unfold gapMeshBudget
  exact mul_le_mul (by linarith only [hu,hv])
    (div_le_div_of_nonneg_right (sub_le_self _ h0) (Nat.cast_nonneg _))
    (div_nonneg (sub_nonneg.mpr (cutoffOrdinate_le T 0)) (Nat.cast_nonneg _)) hε.le

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.exists_independent_gap_mesh'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_independent_gap_mesh

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.gapMeshSample_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapMeshSample_eq

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.exists_gap_mesh_uniform_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gap_mesh_uniform_error

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
