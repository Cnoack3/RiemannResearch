import RiemannResearch.Analysis.PrimorialProjectionRate
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A signed two-modulus projection at the scale of one twin pair

Source: Mixed paper-4533 (TP-06), the signed identity `exact_error` and the
user's question about the one-pair threshold. The new statistic changes both
the row and the projection weights. It does not bound the original residual
from below. The complementary parity class provides the normalizing mass.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer TwinPrimorialResidual TwinCRT CalibratedTwins LogarithmicPrimePairs

/-- Actual class size at an observed site. -/
def classSize (X q : ℕ) [NeZero q] (n : ℕ) : ℝ := (fiber X q n).card

private theorem residual_left (X q : ℕ) [NeZero q] (f g : ℕ → ℝ) :
    residual X q f g = pair (block X) f (fun n => g n - P X q g n) / X := by
  have h := orthogonal X q f g
  unfold residual
  unfold pair at *
  simp only [sub_mul, sum_sub_distrib, h, sub_zero]

private theorem odd_totals {X m : ℕ} [NeZero m] (hm : m.Coprime 2)
    {g : ℕ → ℝ} (hg : ∀ i ∈ block X, i % 2 = 0 → g i = 0)
    {n : ℕ} (hn : n % 2 ≠ 0) :
    ∑ i ∈ fiber X (m * 2) n, g i = ∑ i ∈ fiber X m n, g i := by
  simp only [fiber, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i % 2 = 0
  · simp [hg i hi h]
  have he : i ≡ n [MOD 2] := by change i % 2 = n % 2; omega
  simp only [ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hm, he,
    and_true]

private theorem size_gap {X m : ℕ} [NeZero m] (hx : 8 * m ≤ X) {n : ℕ}
    (hn : n ∈ block X) :
    0 < classSize X (m * 2) n ∧ classSize X (m * 2) n < classSize X m n := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  constructor
  · unfold classSize
    exact_mod_cast (card_pos.mpr ⟨n,mem_filter.mpr ⟨hn,rfl⟩⟩ :
      0 < (fiber X (m * 2) n).card)
  have lo : (4:ℝ) ≤ (X:ℝ) / (↑(m * 2:ℕ):ℝ) := by
    have hd : (0:ℝ) < (↑(m * 2:ℕ):ℝ) := by push_cast; positivity
    apply (le_div_iff₀ hd).mpr
    push_cast
    linarith only [show 8 * (m:ℝ) ≤ X by exact_mod_cast hx]
  have rel : (X:ℝ) / m = 2 * ((X:ℝ) / (↑(m * 2:ℕ):ℝ)) := by
    push_cast
    field_simp
  unfold classSize
  linarith only [(abs_le.mp (size_error X m n)).1, (abs_le.mp (size_error X (m * 2) n)).2,
    lo, rel]

private theorem cancel_means {a b : ℝ} (ha : 0 < a) (hab : a < b) (x y z : ℝ) :
    b / (b - a) * x * (y - z / b) - a / (b - a) * x * (y - z / a) = x * y := by
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  field_simp
  ring

/-- A signed combination of two empirical covariances. No projected products,
prime counts or Euler factors are added to this definition. -/
def parityResidual (X m : ℕ) [NeZero m] (f g : ℕ → ℝ) : ℝ :=
  let a := classSize X (m * 2)
  let b := classSize X m
  residual X m (fun n => b n / (b n - a n) * f n) g -
    residual X (m * 2) (fun n => a n / (b n - a n) * f n) g

/-- Removing the factor two exactly cancels the two projections, even with
a partial final period. Both rows must vanish on even sites of this block. -/
theorem parityResidual_eq {X m : ℕ} [NeZero m] (hm : m.Coprime 2) (hx : 8 * m ≤ X)
    {f g : ℕ → ℝ} (hf : ∀ i ∈ block X, i % 2 = 0 → f i = 0)
    (hg : ∀ i ∈ block X, i % 2 = 0 → g i = 0) :
    parityResidual X m f g = pair (block X) f g / X := by
  unfold parityResidual
  simp only [residual_left, ← sub_div, pair, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  by_cases he : n % 2 = 0
  · simp [hf n hn he]
  obtain ⟨ha,hab⟩ := size_gap hx hn
  simp only [P, classMean, odd_totals hm hg he]
  exact cancel_means ha hab (f n) (g n) _

/-- A continuous piecewise linear readout of the row. Its definition makes
no primality test. -/
def clippedLog (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (Real.log n) (max 0 (4 * (1 - b n) - (5 / 2) * Real.log n))

private theorem nonprime_half {n : ℕ} (hn : 1 < n) (hp : ¬n.Prime) :
    2 * Λ n ≤ Real.log n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,ha,hk,rfl⟩ := (proper_iff n).mp ⟨h,hp⟩
    rw [vonMangoldt_apply_pow (show k ≠ 0 by omega), vonMangoldt_apply_prime ha,
      Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_pos (by exact_mod_cast ha.one_lt)).le
  · rw [vonMangoldt_eq_zero_iff.mpr h, mul_zero]
    exact (Real.log_pos (by exact_mod_cast hn)).le

theorem clippedLog_eq {X n : ℕ} {b : ℕ → ℝ} {e : ℝ} (hx : 1 < X)
    (hb : RowError X b e) (he : 8 * e ≤ Real.log X) (hn : X < n) (hu : n ≤ 2 * X + 2) :
    clippedLog b n = if n.Prime then Λ n else 0 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hx.trans hn
  have hl := Real.log_pos hn'
  have hle := he.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn.le) :
    Real.log (X:ℝ) ≤ Real.log n)
  obtain ⟨h1,h2⟩ := abs_le.mp (hb n hn hu)
  unfold clippedLog
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp] at h2 ⊢
    exact min_eq_left (le_max_of_le_right (by linarith only [h2,hle]))
  next hp =>
    have hh := nonprime_half (hx.trans hn) hp
    rw [max_eq_left (by linarith only [h1,hle,hh]), min_eq_right hl.le]

private theorem even_zero {X n : ℕ} {b : ℕ → ℝ} {e : ℝ} (hx : 1 < X)
    (hb : RowError X b e) (he : 8 * e ≤ Real.log X) (hn : X < n) (hu : n ≤ 2 * X + 2)
    (h : n % 2 = 0) : clippedLog b n = 0 := by
  have hp : ¬n.Prime := by
    intro hp
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  rw [clippedLog_eq hx hb he hn hu, if_neg hp]

/-- The odd part of the primorial, also for a non-initial set of odd primes. -/
def oddPart (s : Finset OddPrime) : ℕ := ∏ p ∈ s, p.val

instance (s : Finset OddPrime) : NeZero (oddPart s) :=
  ⟨prod_ne_zero_iff.mpr fun p _ => p.property.1.ne_zero⟩

theorem oddPart_coprime (s : Finset OddPrime) : (oddPart s).Coprime 2 := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro p _
  exact (Nat.coprime_primes Nat.prime_two p.property.1).mpr (ne_of_lt p.property.2)

/-- The two residuals see the same row at the same height and the same block. -/
def signedWheel (X : ℕ) (s : Finset OddPrime) (b : ℕ → ℝ) : ℝ :=
  parityResidual X (oddPart s) (clippedLog b) (fun n => clippedLog b (n + 2))

/-- Exact equality at the one-pair scale. The requirement on the row is
pointwise and contains no pair statistic. -/
theorem signedWheel_eq {X : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X) :
    signedWheel X s b = W X := by
  have hm := NeZero.pos (oddPart s)
  have hl : 8 * oddPart s ≤ X := by
    change (oddPart s * 2) ^ 4 ≤ X at hq
    have hp : oddPart s ≤ oddPart s ^ 4 := Nat.le_self_pow (by decide) _
    rw [mul_pow] at hq
    norm_num at hq
    omega
  unfold signedWheel
  rw [parityResidual_eq (oddPart_coprime s) hl]
  · unfold pair W primeOnlyBlock block
    congr 1
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    dsimp only
    rw [clippedLog_eq hx hb he hi (by omega),
      clippedLog_eq (n := n + 2) hx hb he (by omega) (by omega)]
    by_cases hp : n.Prime <;> by_cases hpp : (n + 2).Prime <;> simp [hp,hpp]
  · intro n hn ho
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    exact even_zero hx hb he hi (by omega) ho
  · intro n hn ho
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hn
    exact even_zero hx hb he (by omega) (by omega) (by omega)

/-- Both components of the signed row error in `exact_error`. Changing a row
changes the raw product and the product of the two projected rows. -/
def signedRow (X q : ℕ) [NeZero q] (b : ℕ → ℝ) : ℝ :=
  (pair (block X) (complement b) (complement (fun n => b (n + 2))) -
    pair (block X) left right) / X -
  (pair (block X) (P X q (complement b)) (P X q (complement (fun n => b (n + 2)))) -
    pair (block X) (P X q left) (P X q right)) / X

/-- The exact correction in paper-4533 reduces to the parity comparison
once the pointwise margin holds. No estimate of the signed terms is used. -/
theorem signed_bridge {X : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X) :
    corrected X (wheel s) b - signedRow X (wheel s) b = signedWheel X s b := by
  rw [signedWheel_eq hx hq hb he, corrected, signedRow]
  have h := exact_error X (wheel s) b (fun n => b (n + 2)) left right 0
  simp only [sub_div] at h ⊢
  linarith only [h]

/-- The block mass is either zero or at least one full threshold. -/
theorem threshold_iff {X : ℕ} (hx : 1 < X) :
    onePair X ≤ W X ↔ 0 < count (block X) := by
  obtain ⟨hl,hu⟩ := primeOnly_count_squeeze hx
  change onePair X * _ ≤ W X at hl
  change W X ≤ _ at hu
  constructor
  · intro h
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, mul_zero] at hu
    exact (onePair_pos hx).not_ge (h.trans hu)
  · intro h
    have hc : (1:ℝ) ≤ count (block X) := by
      exact_mod_cast (show 1 ≤ count (block X) from h)
    exact (le_mul_of_one_le_right (onePair_pos hx).le hc).trans hl

/-- The signed correction is nonnegative. A single strict inequality
improves it to the full one-pair bound, with no density hypothesis. -/
theorem signed_gap {X : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X) :
    signedWheel X s b = 0 ∨ onePair X ≤ signedWheel X s b := by
  rw [signedWheel_eq hx hq hb he]
  by_cases hc : 0 < count (block X)
  · exact Or.inr ((threshold_iff hx).mpr hc)
  left
  obtain ⟨hl,hu⟩ := primeOnly_count_squeeze hx
  change onePair X * _ ≤ W X at hl
  change W X ≤ _ at hu
  have hz := Nat.eq_zero_of_le_zero (not_lt.mp hc)
  rw [hz, Nat.cast_zero, mul_zero] at hl
  rw [hz, Nat.cast_zero, mul_zero, mul_zero] at hu
  exact le_antisymm hu hl

theorem twins_iff_W : Twins ↔ ∃ᶠ X : ℕ in atTop, onePair X ≤ W X := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    exact (h.and_eventually (eventually_gt_atTop 1)).mono fun _ hX =>
      (threshold_iff hX.2).mpr hX.1
  · intro h
    exact (h.and_eventually (eventually_gt_atTop 1)).mono fun _ hX =>
      (threshold_iff hX.2).mp hX.1

/-- Smooth spectral data suffice, uniformly in every allowed wheel. -/
theorem band_signed_eventually :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, wheel s ^ 4 ≤ X →
      signedWheel X s (band X) = W X := by
  obtain ⟨C,hC,hb⟩ := band_error
  have hg : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hg.eventually (eventually_ge_atTop (8 * C))]
    with X hx hl
  intro s hq
  apply signedWheel_eq (by omega) hq (hb X hx)
  have hh : C / X ≤ C := div_le_self hC (by exact_mod_cast (show 1 ≤ X by omega))
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans hl

/-- The sinc-squared row retains the uniform FMZ input from paper-4533. -/
theorem sinc_signed_eventually
    (fmz : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, RowError X (sincRow X) (A * envelope 3 X)) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, wheel s ^ 4 ≤ X →
      signedWheel X s (sincRow X) = W X := by
  obtain ⟨A,_,hb⟩ := fmz
  have hg : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun X => 8 * (A * envelope 3 X)) atTop (𝓝 0) := by
    simpa using ((envelope_zero 3).const_mul A).const_mul 8
  filter_upwards [eventually_gt_atTop 1, hb, hg.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with X hx hX hl hu
  exact fun _ hq => signedWheel_eq hx hq hX (le_trans (le_of_lt hu) hl)

/-- The missing strict comparison is cofinal positivity of two weighted
covariances. A fixed positive margin is unnecessary. -/
theorem twins_iff_signed {y : ℕ → ℕ}
    (hq : ∀ᶠ X : ℕ in atTop, wheel (primesThrough (y X)) ^ 4 ≤ X) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, 0 < signedWheel X (primesThrough (y X)) (band X) := by
  have he : ∀ᶠ X : ℕ in atTop,
      onePair X ≤ W X ↔ 0 < signedWheel X (primesThrough (y X)) (band X) := by
    filter_upwards [eventually_gt_atTop 1, hq, band_signed_eventually] with X hx hX h
    rw [h _ hX]
    constructor
    · exact fun hw => (onePair_pos hx).trans_le hw
    · intro hw
      apply (threshold_iff hx).mpr
      by_contra! hn
      have hu := (primeOnly_count_squeeze hx).2
      change W X ≤ _ at hu
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, mul_zero] at hu
      exact hw.not_ge hu
  rw [twins_iff_W]
  constructor
  · exact fun h => (h.and_eventually he).mono fun _ hx => hx.2.mp hx.1
  · exact fun h => (h.and_eventually he).mono fun _ hx => hx.2.mpr hx.1

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.fmz_primorial_of_GRH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fmz_primorial_of_GRH

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.band_uniform_of_GRH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_uniform_of_GRH

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.parityResidual_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parityResidual_eq

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.clippedLog_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clippedLog_eq

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signedWheel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedWheel_eq

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_bridge

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.band_signed_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_signed_eventually

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.sinc_signed_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_signed_eventually

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.twins_iff_W' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_W

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.twins_iff_signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_signed

end RiemannResearch.Analysis.PrimorialProjection
