import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.Analysis.XiRationalGrid
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided certificates for windows of actual zero ordinates

Use a negative cubic moment to force a new zero between two bands.
A different, nonnegative moment charges the known count before bounding
additional occurrences. An endpoint estimate controls its whole interval
by a secant inequality in the squared ordinate. This uses the xi readings
and the sum over both signs of XiPrimeDividedDifferences and RealXiPrimeCountBudget.
-/

noncomputable section
open Zeta23
open Zeta23.XiPrime hiding Ncount
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroHorizontalEnergy RealXiPrimeCountBudget
open InterlacedXiKernels XiEvenGridCertificate XiPrimeDividedDifferences

/-- A function of a real ordinate, counted with analytic multiplicity. -/
def row (K : ℝ → ℝ) (z : ActualZero) : ℝ :=
  (zeroMult z.val : ℝ) * K z.val.im

def den (s n : ℕ) (y : ℝ) : ℝ := denominatorProduct (evenGrid s) n 0 y

theorem den_pos {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (y : ℝ) : 0 < den s n y :=
  denominator_pos (evenGrid_separated hs n) (d := 0) (by norm_num) y

theorem den_step (s n : ℕ) (y : ℝ) :
    den s (n + 1) y = den s n y * (evenGrid s n ^ 2 + y ^ 2) := by
  simp only [den, denominatorProduct, Finset.prod_range_succ, add_zero]

theorem den_mono (s n : ℕ) {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : den s n x ≤ den s n y := by
  unfold den denominatorProduct
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => by gcongr)

theorem den_secant (s n : ℕ) {L T y : ℝ} (hl : L ^ 2 ≤ y ^ 2) (hu : y ^ 2 ≤ T ^ 2) :
    (T ^ 2 - L ^ 2) * den s n y ≤
      (y ^ 2 - L ^ 2) * den s n T + (T ^ 2 - y ^ 2) * den s n L := by
  induction n with
  | zero =>
    simp only [den, denominatorProduct, Finset.range_zero, Finset.prod_empty, mul_one]
    linarith
  | succ n ih =>
    rw [den_step, den_step, den_step]
    have h₁ := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ evenGrid s n ^ 2 + y ^ 2 by positivity)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr (den_mono s n (hl.trans hu)))
    linarith only [h₁,h₂]

def lin (s n : ℕ) (A y : ℝ) := (y ^ 2 - A) / den s n y

/-- A common lower bound at the endpoints holds throughout the band,
even if the kernel changes monotonicity in the interior. -/
theorem lin_band {s n : ℕ} (hs : 1 ≤ s) {A L T y b : ℝ}
    (hb : 0 ≤ b) (hl : L ^ 2 ≤ y ^ 2) (hu : y ^ 2 ≤ T ^ 2) (hlt : L ^ 2 < T ^ 2)
    (hL : b ≤ lin s n A L) (hT : b ≤ lin s n A T) : b ≤ lin s n A y := by
  unfold lin at *
  rw [le_div_iff₀ (den_pos hs _ _)] at hL hT ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  have h₁ := mul_le_mul_of_nonneg_left (den_secant s n hl hu) hb
  have h₂ := mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hl)
  have h₃ := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hu)
  linarith only [h₁,h₂,h₃]

theorem inv_hasSum (rh : RiemannHypothesis) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    HasSum (row (fun y => 1 / den s (n + 1) y)) (evenDifference s n) := by
  have he (z : ActualZero) : resolventProduct (evenGrid s) (n + 1)
      (z.val.re - 1 / 2) z.val.im = ((1 / den s (n + 1) z.val.im : ℝ) : ℂ) := by
    rw [RH_implies_on_line rh z.property, sub_self]
    unfold resolventProduct spectralPoint den denominatorProduct
    push_cast
    rw [one_div, Finset.prod_inv_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [mul_pow, Complex.I_sq, sub_eq_add_neg]
  have hw : row (fun y => 1 / den s (n + 1) y) = zeroProductWeight (evenGrid s) (n + 1) := by
    funext z
    rw [row,zeroProductWeight,he,Complex.ofReal_re]
  rw [hw]
  exact actual_dividedDifference_hasSum (n := n) (evenGrid_separated hs _)

theorem lin_hasSum (rh : RiemannHypothesis) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (A : ℝ) :
    HasSum (row (lin s (n + 2) A)) (evenDifference s n -
      (evenGrid s (n + 1) ^ 2 + A) * evenDifference s (n + 1)) := by
  convert ((inv_hasSum rh hs n).sub
    ((inv_hasSum rh hs (n + 1)).mul_left (evenGrid s (n + 1) ^ 2 + A))) using 1 <;> try rfl
  funext z
  simp only [row, lin, den_step s (n + 1)]
  have h := den_pos hs (n + 1) z.val.im
  have h' : 0 < evenGrid s (n + 1) ^ 2 + z.val.im ^ 2 := by
    have hp := den_pos hs (n + 2) z.val.im
    rw [den_step] at hp
    exact pos_of_mul_pos_right hp h.le
  field_simp
  ring

def cubic (s n : ℕ) (A B C y : ℝ) :=
  (y ^ 2 - A) * (y ^ 2 - B) * (y ^ 2 - C) / den s n y

theorem cubic_hasSum (rh : RiemannHypothesis) {s : ℕ} (hs : 1 ≤ s)
    (n : ℕ) {A B C r p t : ℝ}
    (poly : ∀ x : ℝ,
      (x + evenGrid s (n + 1) ^ 2) * (x + evenGrid s (n + 2) ^ 2) * (x + evenGrid s (n + 3) ^ 2) -
      r * (x + evenGrid s (n + 2) ^ 2) * (x + evenGrid s (n + 3) ^ 2) +
        p * (x + evenGrid s (n + 3) ^ 2) - t =
      (x - A) * (x - B) * (x - C)) :
    HasSum (row (cubic s (n + 4) A B C))
      (evenDifference s n - r * evenDifference s (n + 1) +
        p * evenDifference s (n + 2) - t * evenDifference s (n + 3)) := by
  convert ((((inv_hasSum rh hs n).sub ((inv_hasSum rh hs (n + 1)).mul_left r)).add
    ((inv_hasSum rh hs (n + 2)).mul_left p)).sub
    ((inv_hasSum rh hs (n + 3)).mul_left t)) using 1 <;> try rfl
  funext z
  have hp (k : ℕ) : 0 < evenGrid s k ^ 2 + z.val.im ^ 2 := by
    have h := den_pos hs (k + 1) z.val.im
    rw [den_step] at h
    exact pos_of_mul_pos_right h (den_pos hs k _).le
  simp only [row, cubic]
  rw [← poly]
  simp only [den_step s (n + 3), den_step s (n + 2), den_step s (n + 1)]
  have hd := den_pos hs (n + 1) z.val.im
  have h1 := hp (n + 1)
  have h2 := hp (n + 2)
  have h3 := hp (n + 3)
  field_simp
  ring

private theorem cut_sum (K : ℝ → ℝ) {v : ℝ}
    (hv : HasSum (row K) v) (hn : ∀ z : ActualZero, 0 ≤ row K z)
    (he : ∀ y, K (-y) = K y) (T : ℝ) :
    2 * ∑ z ∈ cutoff T, (zeroMult z : ℝ) * K z.im ≤ v := by
  classical
  let e : ↥(cutoff T) ↪ ActualZero :=
    ⟨fun z => ⟨z.1,(mem_cutoff.mp z.2).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : ActualZero => z.val) h)⟩
  let P := (Finset.univ : Finset ↥(cutoff T)).map e
  let Q := P.map oneSubEquiv.toEmbedding
  have hp (z : ActualZero) (hz : z ∈ P) : 0 < z.val.im := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_cutoff.mp i.2).2.1
  have hop (z : ActualZero) : (oneSubEquiv z).val.im = -z.val.im := by
    rw [oneSub_coe,Complex.sub_im,Complex.one_im,zero_sub]
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun z hz hq => by
    obtain ⟨w,hw,hwz⟩ := Finset.mem_map.mp hq
    have hh : (oneSubEquiv w).val.im = z.val.im := congrArg (fun r : ActualZero => r.val.im) hwz
    rw [hop] at hh
    linarith only [hp z hz,hp w hw,hh]
  have hs := hv.summable.sum_le_tsum (P ∪ Q) (fun z _ => hn z)
  have heq : (∑ z ∈ Q, row K z) = ∑ z ∈ P, row K z := by
    rw [show Q = P.map oneSubEquiv.toEmbedding from rfl,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro z _
    change row K (oneSubEquiv z) = _
    rw [row,row,oneSub_mult,hop,he]
  have hmap : (∑ z ∈ P, row K z) = ∑ z ∈ cutoff T, (zeroMult z : ℝ) * K z.im :=
    (Finset.sum_map Finset.univ e (row K)).trans
      (Finset.sum_coe_sort (cutoff T) (fun z => (zeroMult z : ℝ) * K z.im))
  rw [Finset.sum_union hd,heq,hmap,← two_mul,hv.tsum_eq] at hs
  exact hs

private theorem prefix_mass {S T : ℝ} (hst : S ≤ T) (b : ℝ) :
    (∑ z ∈ cutoff T, (zeroMult z : ℝ) * (if z.im ≤ S then b else 0)) =
      (Ncount 0 S : ℝ) * b := by
  classical
  have he : (cutoff T).filter (fun z => z.im ≤ S) = cutoff S := by
    ext z
    rw [Finset.mem_filter]
    exact ⟨fun ⟨hz, h⟩ => mem_cutoff.mpr ⟨(mem_cutoff.mp hz).1,
      (mem_cutoff.mp hz).2.1,h⟩, fun hz => ⟨cutoff_mono hst hz,(mem_cutoff.mp hz).2.2⟩⟩
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, he, ← Finset.sum_mul,
    count_eq_sum, Nat.cast_sum]

/-- Two adjustable inner counts with signed coefficients. The error
outside the cutoff is discarded only after its sign is proved. -/
theorem band_count {K : ℝ → ℝ} {v a b c L U T : ℝ}
    (hv : HasSum (row K) v) (hn : ∀ z : ActualZero, 0 ≤ row K z)
    (he : ∀ y, K (-y) = K y) (hl : L ≤ T) (hu : U ≤ T)
    (hK : ∀ z ∈ cutoff T, a + (if z.im ≤ U then b else 0) +
      (if z.im ≤ L then c else 0) ≤ K z.im) :
    2 * ((Ncount 0 T : ℝ) * a + Ncount 0 U * b + Ncount 0 L * c) ≤ v := by
  classical
  apply le_trans _ (cut_sum K hv hn he T)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← prefix_mass hu b, ← prefix_mass hl c, count_eq_sum T, Nat.cast_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hK z hz) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.VerticalWindows.cubic_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_hasSum

/-- info: 'RiemannResearch.Analysis.VerticalWindows.band_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_count

end RiemannResearch.Analysis.VerticalWindows
