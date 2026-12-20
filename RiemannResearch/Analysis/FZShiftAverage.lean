import RiemannResearch.Analysis.FZShiftBoundary
import RiemannResearch.Analysis.FZShiftPrice
import RiemannResearch.Analysis.FZShiftPacket
import RiemannResearch.Analysis.FZShiftRows
import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.FZTentLower
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.FZEdgeHigh
import Mathlib.Tactic

/-!
# From signed tests to bounds on arbitrary intervals

A fixed signed test is applied at every grid point. When the test
is shifted the common terms cancel. Only a bounded number of terms
at the two ends need estimates, independent of the interval length.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open OrdinateCollisionCertificate DyadicAnchoredSinePairs CosinePacket

private theorem lin_fee (b : List ℤ) (m : ℕ) (C : ℝ) (g : ℕ → ℝ)
    (h : ∀ k, |C - g k| ≤ 267 / 100 * (fee m k : ℝ)) :
    (total b : ℝ) * C ≤ lin b g + 267 / 100 * (expense m b : ℝ) := by
  have aux (k : ℕ) :
      lin b (fun _ => C) ≤ lin b (fun j => g (k+j)) +
        267/100*(tally (fun i z => |z| * (fee m i : ℤ)) b k : ℝ) := by
    induction b generalizing k with
    | nil => simp [lin,tally]
    | cons z b ih =>
      have hz := le_abs_self ((z : ℝ)*(C-g k))
      rw [abs_mul] at hz
      simp only [lin,tally,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_natCast,
        Nat.add_zero]
      rw [show (fun j : ℕ => g (k+(j+1))) = (fun j => g (k+1+j)) from
        funext fun j => congrArg g (by omega)]
      linarith only [ih (k+1),hz,mul_le_mul_of_nonneg_left (h k) (abs_nonneg (z : ℝ))]
  have ha := aux 0
  rw [lin_const] at ha
  simpa only [Nat.zero_add,expense] using ha

theorem row_packet_exact (b : List ℤ) (T r a : ℝ) (n : ℕ) :
    lin b (fun k => testRow T r (a+k*r) n + testRow T r (a-k*r) n) =
      ∑ j ∈ Finset.range n, shiftedPacket b T r (a+j*r) := by
  let f := fun (k j : ℕ) =>
    shiftedPairs T r (a+k*r+j*r) + shiftedPairs T r (a-k*r+j*r)
  have h := lin_sum (Finset.range n) b f
  unfold f at h
  simp only [Finset.sum_add_distrib] at h
  rw [show lin b (fun k => testRow T r (a+k*r) n + testRow T r (a-k*r) n) =
    ∑ j ∈ Finset.range n, lin b (fun k =>
      shiftedPairs T r (a+k*r+j*r) + shiftedPairs T r (a-k*r+j*r)) from h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold shiftedPacket
  congr 1
  funext k
  rw [show a+k*r+j*r = a+j*r+k*r by ring,
    show a-k*r+j*r = a+j*r-k*r by ring]

theorem row_upper_of_price (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m)
    (w : List ℤ) {L : ℝ}
    (hp : (price m (lags w) : ℝ) < 3 * (m : ℝ) * L * (total (lags w) : ℝ)) :
    ∀ᶠ T : ℝ in atTop, ∀ (a : ℝ) (n : ℕ),
      (total (lags w) : ℝ)*(2*testRow T (grid m) a n) ≤
      2*(n : ℝ)*L*(total (lags w) : ℝ) + 267/100*(expense m (lags w) : ℝ) := by
  have hr := grid_pos hm
  have hm' : 0 < (m : ℝ) := by positivity
  filter_upwards [shifted_packet_upper hRH hm w (sub_pos.mpr hp),testRow_fee hRH hm,
    eventually_gt_atTop (1 : ℝ)] with T h h' ht
  intro a n
  have hb := lin_fee (lags w) m (2*testRow T (grid m) a n)
    (fun k => testRow T (grid m) (a + k * grid m) n + testRow T (grid m) (a - k * grid m) n)
    (fun k => testRow_shift ht hr a n k (h' k))
  rw [row_packet_exact] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have h₁ (c : ℝ) : shiftedPacket (lags w) T (grid m) c ≤ 2*L*(total (lags w) : ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(m : ℝ))
    linarith only [h c]
  have hs := Finset.sum_le_sum (s:=Finset.range n)
    (fun j _ => h₁ (a + j * grid m))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith only [hs]

theorem interval_of_price (hRH : RiemannHypothesis) {m : ℕ} (hm : 0 < m)
    (w : List ℤ) {L B : ℝ} (hl : 0 ≤ L) (hd : 0 < (total (lags w) : ℝ))
    (hp : (price m (lags w) : ℝ) < 3 * (m : ℝ) * L * (total (lags w) : ℝ))
    (hb : 4 * L * (total (lags w) : ℝ) + 267 / 100 * (expense m (lags w) : ℝ) ≤
      B * m * (total (lags w) : ℝ)) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, a ≤ b →
      (∫ x in a..b, foldedZeroPower T x) ≤ 2*L*(b-a)+B := by
  have hr := grid_pos hm
  have hm' : 0 < (m : ℝ) := by positivity
  filter_upwards [row_upper_of_price hRH hm w hp,eventually_gt_atTop (1 : ℝ)] with T h ht
  intro a b hab
  let n := ⌊(b-a)*(m : ℝ)⌋₊ + 1
  have h₁ : (b-a)*(m : ℝ) ≤ (n : ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one ((b-a)*(m : ℝ))).le
  have h₂ : (n : ℝ) ≤ (b-a)*(m : ℝ) + 1 := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using
      add_le_add (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hab) hm'.le)) (le_refl (1 : ℝ))
  have hv : b ≤ a+n*grid m := by
    rw [grid,mul_one_div,← sub_le_iff_le_add',le_div_iff₀ hm']
    exact h₁
  refine (extend_interval (folded_continuous T) (folded_positive ht)
    le_rfl hv).trans ((testRow_cover ht hr a n).trans ?_)
  apply le_of_mul_le_mul_left _ (mul_pos hd hm')
  have he : (m : ℝ)*(2*grid m*testRow T (grid m) a (n+1)) = 2*testRow T (grid m) a (n+1) := by
    unfold grid
    field_simp
  rw [mul_assoc (total (lags w) : ℝ) (m : ℝ),he]
  have hc := h a (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hc
  linarith only [hc,hb,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hl hd.le)]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.row_packet_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_packet_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.row_upper_of_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row_upper_of_price

/-- info: 'RiemannResearch.Analysis.AnnularPairs.interval_of_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interval_of_price

end RiemannResearch.Analysis.AnnularPairs
