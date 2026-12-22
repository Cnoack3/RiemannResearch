/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonMovingCutoff
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.OrbitHorizontalReadout
import RiemannResearch.Analysis.MellinInverseSquare

/-!
# Exact overlap from a signed Mellin contour at linear height

Motivation: the user's Pareto Holes, sections 08 and 28–30, and Prime Pareto
Shift, section 05.  We use the right limit of the signed prime rectangle,
with multiplicities. The nonlinear mask is applied to each entry before
summation. This is a recovery result and supplies no positivity premise.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinContourMask
open ActualZeroOrdinate PrimeCountingWindow OneOrdinate OneOrdinate.Common TwinMellinWindow

/-- Normalization comes from the zero-frequency contour at the same height. -/
def reading (A T : ℝ) (r s : ℕ) : ℝ :=
  (markedPrimePrefix A T (Real.log r - Real.log s)).re / primePrefix A T

theorem reading_eq_entry (rh : RiemannHypothesis) {A : ℝ} (ha : 0 < A)
    (hb : cutoff A = ∅) (T : ℝ) (r s : ℕ) :
    reading A T r s = entry T r s := by
  rw [reading, markedPrimePrefix_eq_landauSum ha hb, HorizontalCircle.raw_transfer_of_rh rh,
    primePrefix_eq_count ha hb, entry]

/-- The real two-column Gram deficit is 1 - z². The mask vanishes for
deficits at least 3/4 and is one for coincident columns. -/
def clip (z : ℝ) : ℝ := max 0 ((4*z^2-1)/3)

def Resolves (A T x : ℝ) : Prop :=
  ∀ r ∈ window x, ∀ s ∈ window x,
    (r = s → reading A T r s = 1) ∧ (r ≠ s → |reading A T r s| ≤ 1/2)

/-- Uniform over the choice of the lower contour and the entire support.
The height is independent of both the supports and their cardinalities. -/
theorem linear_height (rh : RiemannHypothesis) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ x : ℝ in atTop,
      ∀ A : ℝ, 0 < A → cutoff A = ∅ → Resolves A (L*x) x := by
  obtain ⟨K,hK,h⟩ := uniform_window_entry rh
  let L := 2*K+1
  have hL : 1 ≤ L := by unfold L; linarith
  have hL0 : 0 < L := by linarith
  have htop : Tendsto (fun x : ℝ => L*x) atTop atTop :=
    tendsto_id.const_mul_atTop hL0
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop L, htop.eventually h, htop.eventually eventually_count_pos]
    with x hx hs hn
  have hx0 : 0 < x := hL0.trans_le hx
  have hlog : Real.log (L*x) ≤ 4*x := by
    rw [Real.log_mul hL0.ne' hx0.ne']
    linarith [Real.log_le_sub_one_of_pos hL0, Real.log_le_sub_one_of_pos hx0]
  intro A ha hb r hr s ht
  rw [reading_eq_entry rh ha hb]
  constructor
  · rintro rfl
    exact entry_self hn r
  · intro hne
    refine (hs x (hL.trans hx) hlog r hr s ht hne).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < L*x)]
    unfold L
    nlinarith

theorem Resolves.delta {A T x : ℝ} (h : Resolves A T x)
    {r s : ℕ} (hr : r ∈ window x) (hs : s ∈ window x) :
    clip (reading A T r s) = if r = s then 1 else 0 := by
  obtain ⟨he,hd⟩ := h r hr s hs
  by_cases h' : r = s
  · rw [if_pos h', he h']
    norm_num [clip]
  · rw [if_neg h', clip]
    apply max_eq_left
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hd h') 2
    rw [sq_abs] at hh
    linarith

/-- Uniform robustness of a separate hard threshold under strict 1/4 error. -/
theorem Resolves.noisy {A T x : ℝ} (h : Resolves A T x)
    {r s : ℕ} (hr : r ∈ window x) (hs : s ∈ window x)
    {v : ℝ} (hv : |v - reading A T r s| < 1/4) : 3/4 < v ↔ r = s := by
  obtain ⟨he,hd⟩ := h r hr s hs
  obtain ⟨hl,hu⟩ := abs_lt.mp hv
  constructor
  · intro hgt
    by_contra hne
    linarith [(abs_le.mp (hd hne)).2]
  · intro heq
    linarith [he heq]

/-- No assumption on how the finite supports or weights were selected. -/
def shifted (A T : ℝ) (P Q : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, w p * ∑ q ∈ Q, clip (reading A T (p+2) q)

theorem Resolves.shifted_eq {A T x : ℝ} (h : Resolves A T x)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, p+2 ∈ window x)
    (hq : Q ⊆ window x) (w : ℕ → ℝ) :
    shifted A T P Q w = ∑ p ∈ P.filter (fun p => p+2 ∈ Q), w p := by
  rw [shifted, sum_filter]
  refine sum_congr rfl fun p hpp => ?_
  have hi : (∑ q ∈ Q, clip (reading A T (p+2) q)) =
      ∑ q ∈ Q, if p+2 = q then (1:ℝ) else 0 :=
    sum_congr rfl fun q hqq => h.delta (hp p hpp) (hq hqq)
  rw [hi, sum_ite_eq]
  by_cases hm : p+2 ∈ Q <;> simp [hm]

private theorem inside {X : ℝ} (hx : 8 ≤ X) {p : ℕ}
    (hp : p ∈ fullWindow X (X/8)) :
    p ∈ window (3/4*X) ∧ p+2 ∈ window (3/4*X) := by
  have hx0 : 0 < X := by linarith
  obtain ⟨_,hl,hu⟩ := (mem_fullWindow (by positivity)).mp hp
  have hp' : ⌊3/4*X⌋₊ < p := Nat.floor_lt (by positivity) |>.mpr (by linarith)
  have hp'' : p+2 ≤ ⌊2*(3/4*X)⌋₊ := Nat.le_floor (by push_cast; linarith)
  exact ⟨mem_Ioc.mpr ⟨hp',by omega⟩,mem_Ioc.mpr ⟨by omega,hp''⟩⟩

/-- Exact count on the same closed window used by the majority test. -/
def shortCount (A T X : ℝ) : ℝ :=
  let P := fullWindow X (X/8)
  shifted A T P P (fun _ => 1)

theorem short_exact {A T X : ℝ} (hx : 8 ≤ X) (h : Resolves A T (3/4*X)) :
    shortCount A T X =
      (((fullWindow X (X/8)).filter fun p => p+2 ∈ fullWindow X (X/8)).card : ℝ) := by
  have hi := fun p (hp : p ∈ fullWindow X (X/8)) => inside hx hp
  unfold shortCount
  dsimp only
  rw [h.shifted_eq (fun p hp => (hi p hp).2) (fun p hp => (hi p hp).1)]
  simp

/-- The inverse-square crossing is equivalent to a positive clipped contour
at linear height. No assertion that this happens frequently is assumed. -/
theorem linear_inverse_square (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ A : ℝ, 0 < A → cutoff A = ∅ → ∀ d : ℕ, Odd d → 42 / 25 * Real.log X ≤ d →
      (0 < shortCount A (C*X) X ↔
        1 / X^2 ≤ majorityEnergy (fullWindow X (X/8)) X d) := by
  obtain ⟨L,hL,hh⟩ := linear_height rh
  have hL0 : 0 < L := by linarith
  have ht : Tendsto (fun X : ℝ => 3/4*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3/4)
  refine ⟨L*(3/4),by positivity,?_⟩
  filter_upwards [ht.eventually hh,eventually_ge_atTop (8:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1000000] with X h hx hl
  intro A ha hb d ho hd
  rw [mul_assoc, short_exact hx (h A ha hb),
    inverse_square_detection (by linarith) hl ho hd, Nat.cast_pos, Finset.card_pos]
  simp only [Finset.Nonempty, mem_filter, exists_prop]

end RiemannResearch.Analysis.MellinContourMask
