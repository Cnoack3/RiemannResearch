import RiemannResearch.Analysis.SinglePrimePathMellin
import RiemannResearch.Analysis.DyadicOrdinateFourierControl
import RiemannResearch.Analysis.ActualOrdinatePathRectangles
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualOrdinatePrimeTests
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding signed dyadic gap tests in the edge coordinates

Source: user-provided argument on the fixed-prime Compact Orbit criterion.
Keep every root, all multiplicities, and both boundary ordinates. The
error is charged to each gap actually used, even for sparse tests.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus AriasRodgersHeight MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- Physical spacing at signed offset r from dyadic root j. -/
def edgeGap (T : ℝ) (j : ℕ) (r : ℤ) : ℝ :=
  ordinates (Ncount 0 T + j) (r + 1) - ordinates (Ncount 0 T + j) r

theorem edgeGap_nonneg (T : ℝ) (j : ℕ) (r : ℤ) : 0 ≤ edgeGap T j r := by
  unfold edgeGap ordinates
  exact sub_nonneg.mpr (signedOrdinate_monotone (by omega))

/-- No trimming at the ends of the root sample. -/
def edgeMass (T : ℝ) (r : ℤ) : ℝ :=
  ordinates (Ncount 0 T + count T) r - ordinates (Ncount 0 T) r

theorem sum_edgeGap (T : ℝ) (r : ℤ) :
    ∑ j ∈ Finset.range (count T), edgeGap T j r = edgeMass T r := by
  have h (j : ℕ) : edgeGap T j r =
      ordinates (Ncount 0 T + (j + 1)) r - ordinates (Ncount 0 T + j) r := by
    unfold edgeGap ordinates
    push_cast
    rw [show (Ncount 0 T : ℤ) + j + (r + 1) = Ncount 0 T + ((j : ℤ) + 1) + r by omega]
  simp_rw [h]
  simpa only [Nat.add_zero, edgeMass] using
    Finset.sum_range_sub (fun j => ordinates (Ncount 0 T + j) r) (count T)

theorem edgeMass_nonneg (T : ℝ) (r : ℤ) : 0 ≤ edgeMass T r := by
  rw [← sum_edgeGap]
  exact Finset.sum_nonneg fun _ _ => edgeGap_nonneg _ _ _

theorem edgeMass_le {T : ℝ} (ht : 0 ≤ T) {r : ℤ}
    (hl : -(Ncount 0 T : ℤ) ≤ r) (hu : r < (count (2 * T) : ℤ)) :
    edgeMass T r ≤ 4 * T := by
  have h₁ := Ncount_add (a := 0) (b := T) (c := 2 * T) ht (by linarith)
  have h₂ := Ncount_add (a := 0) (b := 2 * T) (c := 4 * T) (by linarith) (by linarith)
  unfold edgeMass
  unfold count at hu ⊢
  rw [show 2 * (2 * T) = 4 * T by ring] at hu
  have hlo : 0 < ordinates (Ncount 0 T) r := by
    rw [← not_le, ordinates, signedOrdinate_le_iff_cutoff, signedCutoff, if_pos le_rfl]
    have h₀ := Ncount_add (a := 0) (b := 0) (c := 0) le_rfl le_rfl
    omega
  apply (sub_le_self _ hlo.le).trans
  rw [ordinates, signedOrdinate_le_iff_cutoff, signedCutoff, if_pos (by positivity)]
  omega

/-- Physical test. The offsets can be sparse, signed, or repeated. -/
def edgeFourier (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (u : Fin d → ℝ) : ℂ :=
  (∑ j ∈ Finset.range (count T),
    OrdinateLagPhase.phase 1 (∑ i, u i * edgeGap T j (r i))) / (count T : ℂ)

/-- Exact cost before using any estimate for the two endpoints. -/
theorem edge_cost_identity (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (w : Fin d → ℝ) :
    (∑ j ∈ Finset.range (count T), ∑ i, w i * edgeGap T j (r i)) =
      ∑ i, w i * edgeMass T (r i) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_edgeGap]

theorem edgeFourier_bound (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (u v : Fin d → ℝ) :
    ‖edgeFourier T r u - edgeFourier T r v‖ ≤
      (∑ i, |u i - v i| * edgeMass T (r i)) / (count T : ℝ) := by
  rw [edgeFourier, edgeFourier, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_natCast, ← edge_cost_identity T r (fun i => |u i - v i|)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (OrdinateLagPhase.phase_norm_sub_le _ _ _).trans
  rw [abs_one, one_mul, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [← sub_mul, abs_mul, abs_of_nonneg (edgeGap_nonneg _ _ _)]
  exact le_rfl

/-- Count the two endpoints of each directed edge with opposite powers. -/
def edgeOrders {d : ℕ} (k : Fin d → ℤ) : Fin (d + d) → ℤ := Fin.append (fun i => -k i) k

theorem sum_edgeOrders {d : ℕ} (k : Fin d → ℤ) : ∑ i, edgeOrders k i = 0 := by
  rw [Fin.sum_univ_add]
  simp only [edgeOrders, Fin.append_left, Fin.append_right, Finset.sum_neg_distrib, neg_add_cancel]

def edgePrimeAverage (p : Nat.Primes) (T : ℝ) {d : ℕ} (r k : Fin d → ℤ) : ℂ :=
  singlePrimeAverage p T (Fin.append r (fun i => r i + 1)) (edgeOrders k)

theorem edgePrimeAverage_eq (p : Nat.Primes) {T : ℝ} (hm : 0 < count T)
    {d : ℕ} (r k : Fin d → ℤ) :
    edgePrimeAverage p T r k = edgeFourier T r (fun i => (k i : ℝ) * Real.log (p : ℕ)) := by
  rw [edgePrimeAverage, singlePrimeAverage_eq, displacementFourier_sum hm, edgeFourier]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [edgeOrders, Fin.append_left, Fin.append_right, anchor, edgeGap, Int.cast_neg]
  ring

def edgePrimeTest (p : Nat.Primes) (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  edgePrimeAverage p T r (fun i => roundedOrder (Real.log (p : ℕ)) (unfoldingScale T * ξ i))

def unfoldedEdgeTest (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  edgeFourier T r (fun i => unfoldingScale T * ξ i)

theorem edgePrimeTest_cost (p : Nat.Primes) {T : ℝ} (hm : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ‖edgePrimeTest p T r ξ - unfoldedEdgeTest T r ξ‖ ≤
      (Real.log (p : ℕ) / 2 * ∑ i, edgeMass T (r i)) / (count T : ℝ) := by
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  rw [edgePrimeTest, edgePrimeAverage_eq p hm, unfoldedEdgeTest]
  apply (edgeFourier_bound T r _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (roundedOrder_error hp _) (edgeMass_nonneg _ _)

theorem edgePrimeTest_error (p : Nat.Primes) {T : ℝ} (ht : 0 ≤ T) (hm : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (hr : ∀ i, -(Ncount 0 T : ℤ) ≤ r i ∧ r i < (count (2 * T) : ℤ))
    (ξ : Fin d → ℝ) :
    ‖edgePrimeTest p T r ξ - unfoldedEdgeTest T r ξ‖ ≤
      2 * T * Real.log (p : ℕ) * d / (count T : ℝ) := by
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  apply (edgePrimeTest_cost p hm r ξ).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (∑ i, edgeMass T (r i)) ≤ ∑ _ : Fin d, 4 * T :=
    Finset.sum_le_sum fun i _ => edgeMass_le ht (hr i).1 (hr i).2
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.log (p : ℕ) / 2)).trans_eq
  simp
  ring

/-- Block of d consecutive gaps beginning at the signed offset s.
Take s = -a, d = a + b for a gaps to the left and b to the right. -/
def blockEdge (s : ℤ) {d : ℕ} (i : Fin d) : ℤ := s + i.val

/-- Collect the two visits to each interior site. The entries are
−k₀, k₀−k₁, …, k_{d−2}−k_{d−1}, k_{d−1}, also valid for d = 0. -/
def blockOrders {d : ℕ} (k : Fin d → ℤ) (i : Fin (d + 1)) : ℤ :=
  Fin.cons (α := fun _ => ℤ) 0 k i - Fin.snoc (α := fun _ => ℤ) k 0 i

theorem sum_blockOrders {d : ℕ} (k : Fin d → ℤ) : ∑ i, blockOrders k i = 0 := by
  unfold blockOrders
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (Fin.cons (α := fun _ => ℤ) 0 k),
    Fin.sum_univ_castSucc (Fin.snoc (α := fun _ => ℤ) k 0)]
  simp

theorem blockOrders_pairing {d : ℕ} (s : ℤ) (k : Fin d → ℤ) (x : Path) :
    ∑ i, (blockOrders k i : ℝ) * x (blockEdge s i) =
      ∑ i, (k i : ℝ) * (x (blockEdge s i + 1) - x (blockEdge s i)) := by
  simp only [blockOrders, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => ((Fin.cons (α := fun _ => ℤ) 0 k i : ℤ) : ℝ) * x (blockEdge s i)),
    Fin.sum_univ_castSucc (fun i =>
      ((Fin.snoc (α := fun _ => ℤ) k 0 i : ℤ) : ℝ) * x (blockEdge s i))]
  simp [blockEdge, add_assoc, mul_sub, Finset.sum_sub_distrib]

theorem edgePrimeAverage_block (p : Nat.Primes) {T : ℝ} (hm : 0 < count T)
    {d : ℕ} (s : ℤ) (k : Fin d → ℤ) :
    edgePrimeAverage p T (blockEdge s) k =
      singlePrimeAverage p T (blockEdge s) (blockOrders k) := by
  rw [edgePrimeAverage_eq p hm, singlePrimeAverage_eq, displacementFourier_sum hm, edgeFourier]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  simp only [mul_right_comm _ (Real.log (p : ℕ)), ← Finset.sum_mul]
  rw [blockOrders_pairing]
  simp [anchor, edgeGap]

/-- A prefix of the consecutive edges integrates an exact difference. -/
theorem edge_prefix {d : ℕ} (x : Path) (s t : ℤ) (hl : s ≤ t) (hu : t ≤ s + d) :
    (∑ i : Fin d, if blockEdge s i < t then
        x (blockEdge s i + 1) - x (blockEdge s i) else 0) = x t - x s := by
  let f := fun j : ℕ => x (s + j)
  let n := (t - s).toNat
  have hn : n ≤ d := by dsimp [n]; omega
  have he (i : ℕ) : (if s + i < t then x (s + i + 1) - x (s + i) else 0) =
      (if i < n then f (i + 1) - f i else 0) := by
    have h : s + i < t ↔ i < n := by dsimp [n]; omega
    simp [h, f, add_assoc]
  unfold blockEdge
  rw [Fin.sum_univ_eq_sum_range (fun i => if s + (i : ℤ) < t then
    x (s + (i : ℤ) + 1) - x (s + i) else 0)]
  simp_rw [he]
  rw [← Finset.sum_filter, show (Finset.range d).filter (fun i => i < n) = Finset.range n by
    ext i; simp; omega, Finset.sum_range_sub]
  simp only [f, Nat.cast_zero, add_zero, show s + (n : ℤ) = t by dsimp [n]; omega]

/-- An arbitrary list of anchored positions, allowing repetitions, is
one edge vector. Round only after combining all its coefficients. -/
def positionEdges (s : ℤ) {m : ℕ} (r : Fin m → ℤ) (ξ : Fin m → ℝ) {d : ℕ}
    (i : Fin d) : ℝ :=
  ∑ j, ξ j * ((if blockEdge s i < r j then (1 : ℝ) else 0) -
    (if blockEdge s i < 0 then 1 else 0))

theorem positionEdges_pairing {d m : ℕ} (x : Path) (s : ℤ) (hl : s ≤ 0) (hu : 0 ≤ s + d)
    (r : Fin m → ℤ) (hr : ∀ j, s ≤ r j ∧ r j ≤ s + d) (ξ : Fin m → ℝ) :
    ∑ i : Fin d, positionEdges s r ξ i * (x (blockEdge s i + 1) - x (blockEdge s i)) =
      ∑ j, ξ j * (x (r j) - x 0) := by
  simp only [positionEdges, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, sub_mul, ite_mul, one_mul, zero_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, edge_prefix x s (r j) (hr j).1 (hr j).2, edge_prefix x s 0 hl hu]
  ring

theorem unfoldedEdgeTest_positions {T : ℝ} (hm : 0 < count T) {d m : ℕ} (s : ℤ)
    (hl : s ≤ 0) (hu : 0 ≤ s + d) (r : Fin m → ℤ) (hr : ∀ j, s ≤ r j ∧ r j ≤ s + d)
    (ξ : Fin m → ℝ) :
    unfoldedEdgeTest T (blockEdge s) (positionEdges s r ξ (d := d)) = dyadicFourier T r ξ := by
  rw [unfoldedEdgeTest, edgeFourier, dyadicFourier, displacementFourier_sum hm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold cylinder
  apply congrArg (OrdinateLagPhase.phase 1)
  simp only [mul_assoc, ← Finset.mul_sum, anchor, one_mul, edgeGap]
  rw [positionEdges_pairing _ s hl hu r hr]

/-- The exact price of a consecutive block is its outer span summed
over roots. The formula works for any signed starting position. -/
theorem block_edgeMass_sum (T : ℝ) (s : ℤ) (d : ℕ) :
    (∑ i : Fin d, edgeMass T (blockEdge s i)) =
      ∑ j ∈ Finset.range (count T),
        (ordinates (Ncount 0 T + j) (s + d) - ordinates (Ncount 0 T + j) s) := by
  have h := edge_cost_identity T (blockEdge s) (fun _ : Fin d => (1 : ℝ))
  simp only [one_mul] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  have hp (i : Fin d) : blockEdge s i < s + d := by unfold blockEdge; omega
  simpa only [hp, if_true, edgeGap] using
    edge_prefix (ordinates (Ncount 0 T + j)) s (s + d) (by omega) le_rfl

/-- Direct comparison with the two displacement estimates. The same
denominator is used for all splits, including a = 0 or b = 0. -/
theorem two_sided_edgePrimeTest_error (p : Nat.Primes) {T : ℝ} (ht : 0 ≤ T)
    (hm : 0 < count T) {a b : ℕ} (hlo : max a b ≤ Ncount 0 T)
    (hhi : max a b ≤ count (2 * T)) (ξ : Fin (a + b) → ℝ) :
    ‖edgePrimeTest p T (blockEdge (-(a : ℤ))) ξ -
        unfoldedEdgeTest T (blockEdge (-(a : ℤ))) ξ‖ ≤
      2 * T * Real.log (p : ℕ) * (a + b : ℕ) / (count T : ℝ) := by
  apply (edgePrimeTest_cost p hm _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [block_edgeMass_sum, show -(a : ℤ) + ((a + b : ℕ) : ℤ) = b by omega]
  have h₁ := dyadic_offset_span_le ht (b : ℤ) (by omega) (by omega)
  have h₂ := dyadic_offset_span_le ht (-(a : ℤ)) (by omega) (by omega)
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  apply le_trans _ (show (Real.log (p : ℕ) / 2) *
      (((b : ℤ).natAbs : ℝ) * (4 * T) + ((-(a : ℤ)).natAbs : ℝ) * (4 * T)) ≤
      2 * T * Real.log (p : ℕ) * (a + b : ℕ) by
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_add]
    exact le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_sub_comm (ordinates _ (-(a : ℤ)))]
  exact (le_abs_self _).trans (abs_sub_le _ _ _)

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgePrimeAverage_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgePrimeAverage_block

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.unfoldedEdgeTest_positions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedEdgeTest_positions

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgePrimeTest_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgePrimeTest_error

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.two_sided_edgePrimeTest_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_edgePrimeTest_error

end RiemannResearch.Analysis.ActualOrdinatePath
