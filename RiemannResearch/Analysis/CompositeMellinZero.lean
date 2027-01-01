import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import Mathlib.Data.Nat.Prime.Basic
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The exact zero-frequency correction and a short factor interval

Source: the user's shift-two question, Notes 440, 458 and 490 for the
normalization. The value at zero is a finite sum, independent of the choice
of representatives in the band L² space. A moving restriction on proper
factor pairs kills the double-composite term exactly. The comparison at
height X ^ 5 uses the actual zeta ordinates. Strict cofinal passage remains open.
-/

noncomputable section
open Finset Filter

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram
open scoped Classical

/-- Mass contributed by one twin start. -/
def unitMass (X : ℕ) : ℝ := Real.log X ^ 2 / X

/-- Evaluate the finite sum before taking any L² equivalence class. -/
def zeroPair (X : ℕ) (f k : ℕ → ℝ) : ℝ :=
  unitMass X * ∑ n ∈ Ioc X (2 * X), f n * k (n + 2)

def Hzero (X : ℕ) (Y : ℝ) : ℝ := zeroPair X (score X Y) (score X Y)

def correction (X : ℕ) (f k : ℕ → ℝ) : ℝ :=
  zeroPair X primes k + zeroPair X f primes - zeroPair X f k

def Czero (X : ℕ) (Y : ℝ) : ℝ := correction X (g X Y) (g X Y)

/-- Exact even when the two endpoint models are different. -/
theorem polarized_zero (X : ℕ) (f k : ℕ → ℝ) :
    zeroPair X (primes - f) (primes - k) + correction X f k =
      unitMass X * (twinSites X).card := by
  have hp : (∑ n ∈ Ioc X (2 * X), primes n * primes (n + 2)) =
      ((twinSites X).card : ℝ) := CalibratedTwins.score_exact (Ioc X (2 * X))
  rw [← hp]
  unfold correction zeroPair
  rw [← mul_add, ← mul_sub, ← mul_add]
  congr 1
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem corrected_exact (X : ℕ) (Y : ℝ) :
    Hzero X Y + Czero X Y = unitMass X * (twinSites X).card :=
  polarized_zero X (g X Y) (g X Y)

theorem mass_pos {X : ℕ} (hx : 1 < X) : 0 < unitMass X := by
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hx0 : 0 < X := by omega
  unfold unitMass
  positivity

private theorem half_mass (X : ℕ) :
    Real.log X ^ 2 / (2 * (X : ℝ)) = unitMass X / 2 := by
  unfold unitMass
  rw [mul_comm (2 : ℝ), div_mul_eq_div_div]

theorem half_iff {X : ℕ} (hx : 1 < X) (Y : ℝ) :
    Real.log X ^ 2 / (2 * (X : ℝ)) < Hzero X Y + Czero X Y ↔
      0 < (twinSites X).card := by
  have hm := mass_pos hx
  rw [corrected_exact, half_mass]
  constructor
  · intro h
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at h
    linarith
  · intro h
    have hc : (1 : ℝ) ≤ (twinSites X).card := by
      exact_mod_cast (show 1 ≤ (twinSites X).card from h)
    exact lt_of_lt_of_le (half_lt_self hm) (le_mul_of_one_le_right hm.le hc)

/-- The strict test is independent of the cutoff, including moving cutoffs. -/
theorem cofinal_iff_twins (Y : ℕ → ℝ) :
    (∃ᶠ X : ℕ in atTop, Real.log X ^ 2 / (2 * (X : ℝ)) <
      Hzero X (Y X) + Czero X (Y X)) ↔ CalibratedTwins.Twins := by
  have hc : CalibratedTwins.Covers (fun X => Ioc X (2 * X)) :=
    Eventually.of_forall fun _ => ⟨fun _ hn => (mem_Ioc.mp hn).1,
      fun _ h₁ h₂ _ _ => mem_Ioc.mpr ⟨h₁, h₂⟩⟩
  rw [← CalibratedTwins.count_iff hc]
  apply frequently_congr
  filter_upwards [eventually_gt_atTop 1] with X hx
  exact half_iff hx (Y X)

/-- A surviving composite has all proper factor pairs within distance B.
The inequality uses (a + b) ^ 2 - 4ab = (a - b) ^ 2 without natural subtraction. -/
def Narrow (B m : ℕ) : Prop :=
  m % 2 = 1 ∧ m % 3 ≠ 0 ∧
  ∀ a b : ℕ, a < m → b < m → a * b = m → (a + b) ^ 2 ≤ 4 * m + B ^ 2

theorem prime_narrow {m : ℕ} (hm : 3 < m) (hp : m.Prime) (B : ℕ) :
    Narrow B m := by
  have ho := prime_mod_ne (d := 2) hp (by omega) (by omega)
  exact ⟨by omega, prime_mod_ne hp (by omega) hm, fun a b ha hb he =>
    ((Nat.prime_iff_not_exists_mul_eq.mp hp).2 ⟨a, b, ha, hb, he⟩).elim⟩

private theorem factor_sum {a b : ℕ} (ho : (a * b) % 2 = 1)
    (hu : (a * b) % 3 ≠ 0) :
    (a + b) % 2 = 0 ∧ ((a + b) % 3 = 0 ↔ (a * b) % 3 = 2) := by
  constructor
  · rw [Nat.mul_mod] at ho
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases ha with e | e <;> simp [e] at ho
    omega
  · rw [Nat.mul_mod] at hu
    rw [Nat.add_mod, Nat.mul_mod]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with e | e | e <;> rcases hb with f | f | f <;> simp only [e, f] at hu ⊢ <;> omega

private theorem square_gap {s t r : ℕ} (hs : 2 * r ≤ s) (hst : s + 2 ≤ t) :
    s ^ 2 + 8 * r + 4 ≤ t ^ 2 := by
  nlinarith [Nat.mul_le_mul hst hst]

/-- A local replacement of the prime masks with zero double-composite error. -/
theorem narrow_dichotomy {X B n : ℕ} (hx : 3 ≤ X) (hn : X < n)
    (hw : B ^ 2 + 8 ≤ 8 * Nat.sqrt X) (h : Narrow B n) (k : Narrow B (n + 2)) :
    n.Prime ∨ (n + 2).Prime := by
  by_contra! hbad
  have hf {m : ℕ} (hm : 2 ≤ m) (hp : ¬ m.Prime) :
      ∃ a b : ℕ, a < m ∧ b < m ∧ a * b = m := by
    by_contra he
    exact hp (Nat.prime_iff_not_exists_mul_eq.mpr ⟨hm, he⟩)
  obtain ⟨a, b, ha, hb, hab⟩ := hf (by omega) hbad.1
  obtain ⟨c, d, hc, hd, hcd⟩ := hf (by omega) hbad.2
  have hsum := h.2.2 a b ha hb hab
  have ksum := k.2.2 c d hc hd hcd
  have hu := h.2.1
  have hv := k.2.1
  have hs := factor_sum (a := a) (b := b) (hab.symm ▸ h.1) (hab.symm ▸ hu)
  have ht := factor_sum (a := c) (b := d) (hcd.symm ▸ k.1) (hcd.symm ▸ hv)
  rw [hab] at hs
  rw [hcd] at ht
  have am (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
    have hi : (4 : ℤ) * ((x : ℤ) * y) ≤ ((x : ℤ) + y) ^ 2 := by
      nlinarith only [sq_nonneg ((x : ℤ) - y)]
    exact_mod_cast hi
  have hl : 4 * n ≤ (a + b) ^ 2 := by rw [← hab]; exact am a b
  have hr : 4 * (n + 2) ≤ (c + d) ^ 2 := by rw [← hcd]; exact am c d
  have lower {v : ℕ} (he : 4 * n ≤ v ^ 2) : 2 * Nat.sqrt X ≤ v := by
    by_contra! hh
    nlinarith [Nat.sqrt_le' X, Nat.mul_le_mul hh.le hh.le]
  have hor : a + b + 2 ≤ c + d ∨ c + d + 2 ≤ a + b := by omega
  rcases hor with ho | ho
  · have hgap := square_gap (lower hl) ho
    omega
  · have hgap := square_gap (lower (v := c + d) (by omega)) ho
    omega

/-- Explicit moving interval width, asymptotic to sqrt(8) X ^ (1/4). -/
def factorWidth (X : ℕ) := Nat.sqrt (8 * Nat.sqrt X - 8)

theorem width_ok {X : ℕ} (hx : 3 ≤ X) :
    factorWidth X ^ 2 + 8 ≤ 8 * Nat.sqrt X := by
  have hs := Nat.sqrt_pos.mpr (show 0 < X by omega)
  unfold factorWidth
  have h := Nat.sqrt_le' (8 * Nat.sqrt X - 8)
  omega

open scoped Classical in
def narrowMask (B m : ℕ) : ℝ := if Narrow B m then 1 else 0

theorem narrow_exact {X B : ℕ} (hx : 3 ≤ X) (hw : B ^ 2 + 8 ≤ 8 * Nat.sqrt X)
    (Y : ℝ) :
    Hzero X Y + Czero X Y = correction X (narrowMask B) (narrowMask B) := by
  have hz : zeroPair X (primes - narrowMask B) (primes - narrowMask B) = 0 := by
    unfold zeroPair
    rw [sum_eq_zero, mul_zero]
    intro n hn
    have hl := (mem_Ioc.mp hn).1
    by_cases hp : n.Prime
    · simp [primes, narrowMask, hp, prime_narrow (by omega : 3 < n) hp B]
    by_cases hq : (n + 2).Prime
    · simp [primes, narrowMask, hq, prime_narrow (by omega : 3 < n + 2) hq B]
    by_cases h : Narrow B n
    · have he : ¬ Narrow B (n + 2) := fun k =>
        (narrow_dichotomy hx hl hw h k).elim hp hq
      simp [primes, narrowMask, hq, he]
    · simp [primes, narrowMask, hp, h]
  rw [corrected_exact, ← polarized_zero X (narrowMask B) (narrowMask B), hz, zero_add]

open Zeta23 ActualZeroOrdinate SilentPrimeTrace

open scoped Classical in
def screened (X B : ℕ) : Finset ℕ :=
  (sites X).filter fun n => Narrow B n ∧ Narrow B (n + 2)

/-- On this subset every site has a prime endpoint. The energy removed
from the cardinality counts sites with exactly one prime. -/
theorem screened_diagonal {X B : ℕ} (hx : 6 ≤ X) (hw : B ^ 2 + 8 ≤ 8 * Nat.sqrt X) :
    ((screened X B).card : ℝ) - (∑ n ∈ screened X B, imbalance n ^ 2) =
      ((twinSites X).card : ℝ) := by
  have he : (screened X B).filter (fun n => n.Prime ∧ (n + 2).Prime) = twinSites X := by
    ext n
    constructor
    · intro h
      obtain ⟨hs, hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1, hp⟩
    · intro h
      obtain ⟨hl, _, ho, ht⟩ := twin_site_data hx h
      obtain ⟨hi, hp, hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi, by omega⟩,
        prime_narrow (by omega) hp B, prime_narrow (by omega) hq B⟩, hp, hq⟩
  calc
    _ = ∑ n ∈ screened X B, (1 - imbalance n ^ 2) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ n ∈ screened X B, if n.Prime ∧ (n + 2).Prime then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hi, ha, hb⟩ := mem_filter.mp hn
      have hpq := narrow_dichotomy (by omega : 3 ≤ X) (sites_mem hi).1 hw ha hb
      by_cases hp : n.Prime
      · by_cases hq : (n + 2).Prime <;> norm_num [imbalance, CalibratedTwins.indicator, hp, hq]
      · have hq := hpq.resolve_left hp
        norm_num [imbalance, CalibratedTwins.indicator, hp, hq]
    _ = _ := by rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

def screenedTrace (X B : ℕ) (T : ℝ) : ℝ :=
  ((screened X B).card : ℝ) - powerSum (screened X B) imbalance T / (Ncount 0 T : ℝ)

theorem screened_exact {X B : ℕ} (hx : 6 ≤ X) (hw : B ^ 2 + 8 ≤ 8 * Nat.sqrt X)
    {T : ℝ} (hn : 0 < Ncount 0 T) :
    screenedTrace X B T = ((twinSites X).card : ℝ) -
      residual (screened X B) imbalance T / (Ncount 0 T : ℝ) := by
  have hp : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  rw [screenedTrace, power_identity, add_div, mul_div_cancel_left₀ _ hp, ← sub_sub,
    screened_diagonal hx hw]

/-- Every composite false positive is in this explicit short list. -/
def factorBox (X B : ℕ) : Finset ℕ :=
  ((range (Nat.sqrt (2 * X + 2) + 1)) ×ˢ range (B + 1)).image
    (fun v : ℕ × ℕ => v.1 * (v.1 + v.2))

private theorem in_box {X B m : ℕ} (hl : 2 ≤ m) (hu : m ≤ 2 * X + 2)
    (hs : Narrow B m) (hp : ¬ m.Prime) : m ∈ factorBox X B := by
  have he : ∃ a b : ℕ, a < m ∧ b < m ∧ a * b = m := by
    by_contra h
    exact hp (Nat.prime_iff_not_exists_mul_eq.mpr ⟨hl, h⟩)
  have aux (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a * b = m) (hle : a ≤ b) :
      m ∈ factorBox X B := by
    have har : a ≤ Nat.sqrt (2 * X + 2) :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hle).trans (hab.le.trans hu))
    have hsum := hs.2.2 a b ha hb hab
    have hgap : b - a ≤ B := by
      by_contra! ht
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show a + B + 1 ≤ b by omega)
      rw [← hab, hj] at hsum
      nlinarith
    exact mem_image.mpr ⟨(a, b - a), mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le har), mem_range.mpr (Nat.lt_succ_of_le hgap)⟩,
      by change a * (a + (b - a)) = m; rw [Nat.add_sub_of_le hle, hab]⟩
  obtain ⟨a, b, ha, hb, hab⟩ := he
  rcases le_total a b with h | h
  · exact aux a b ha hb hab h
  · exact aux b a hb ha ((Nat.mul_comm b a).trans hab) h

/-- The number of non-twin sites is O(X ^ (3/4)) at factorWidth X,
independently of any prime pair bound. -/
theorem screened_count {X : ℕ} (hx : 6 ≤ X) (B : ℕ) :
    (screened X B).card ≤ (twinSites X).card +
      2 * ((Nat.sqrt (2 * X + 2) + 1) * (B + 1)) := by
  let F := factorBox X B
  have hsub : screened X B ⊆ twinSites X ∪ (F ∪ F.image (fun m => m - 2)) := by
    intro n hn
    obtain ⟨hi, ha, hb⟩ := mem_filter.mp hn
    obtain ⟨hl, hu, _⟩ := sites_mem hi
    by_cases hp : n.Prime
    · by_cases hq : (n + 2).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, hp, hq⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨n + 2, in_box (by omega) (by omega) hb hq, by simp⟩))
    · exact mem_union_right _ (mem_union_left _ (in_box (by omega) (by omega) ha hp))
  have hf : F.card ≤ (Nat.sqrt (2 * X + 2) + 1) * (B + 1) := by
    unfold F factorBox
    refine card_image_le.trans ?_
    rw [card_product, card_range, card_range]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hi : (F.image (fun m => m - 2)).card ≤ F.card := card_image_le
  have hu := card_union_le F (F.image (fun m => m - 2))
  omega

/-- Only the singly occupied sites contribute to the error. This holds
simultaneously for every admissible factor width at the single height X ^ 5. -/
theorem screened_error :
    ∀ᶠ X : ℕ in atTop, ∀ B : ℕ, B ^ 2 + 8 ≤ 8 * Nat.sqrt X →
      |screenedTrace X B (height X) - ((twinSites X).card : ℝ)| ≤
        3 * ((((screened X B).card : ℝ) - (twinSites X).card) / X) ^ 2 := by
  filter_upwards [eventually_ge_atTop 24, eventually_cross_small,
    height_top.eventually eventually_count_pos] with X hx hcross hn
  intro B hw
  let N : ℝ := Ncount 0 (height X)
  have hN : 0 < N := by unfold N; positivity
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hs (n : ℕ) (h : n ∈ screened X B) : n ∈ sites X := (mem_filter.mp h).1
  have ha : ∑ n ∈ screened X B, |imbalance n| =
      ((screened X B).card : ℝ) - (twinSites X).card := by
    rw [← screened_diagonal (by omega : 6 ≤ X) hw, sub_sub_cancel]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;>
      norm_num [imbalance, CalibratedTwins.indicator, hp, hq]
  rw [screened_exact (by omega : 6 ≤ X) hw hn, sub_right_comm, sub_self, zero_sub,
    abs_neg, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  unfold SilentPrimeTrace.residual
  calc
    _ ≤ ∑ n ∈ screened X B, ∑ m ∈ screened X B,
        |imbalance n| * |imbalance m| * (3 * N / (X : ℝ) ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn' =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hcross n (hs n hn') m (hs m hm)) (by positivity)
    _ = (∑ n ∈ screened X B, |imbalance n|) * (∑ n ∈ screened X B, |imbalance n|) *
          (3 * N / (X : ℝ) ^ 2) := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
    _ = _ := by rw [ha]; field_simp <;> ring

/-- A test using the size of the screened set and a single signed packet,
without either the count of twin starts or the sum of prime endpoints. -/
theorem screened_test :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, ∀ B : ℕ, B ^ 2 + 8 ≤ 8 * Nat.sqrt X →
      (Real.log X ^ 2 / (2 * (X : ℝ)) < Hzero X Y + Czero X Y ↔
        3 * (((screened X B).card : ℝ) / X) ^ 2 < screenedTrace X B (height X)) := by
  filter_upwards [eventually_ge_atTop 24, screened_error] with X hx herr
  intro Y B hw
  rw [half_iff (by omega : 1 < X)]
  have he := herr B hw
  constructor
  · intro hp
    have ho : (1 : ℝ) ≤ (twinSites X).card := by
      exact_mod_cast (show 1 ≤ (twinSites X).card from hp)
    have hsub : (screened X B).card ≤ (sites X).card := card_filter_le _ _
    have hc : ((screened X B).card : ℝ) ≤ (X : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast ((Nat.mul_le_mul_left 4 hsub).trans (sites_card hx))
    have hd := screened_diagonal (by omega : 6 ≤ X) hw
    have hnon : 0 ≤ ∑ n ∈ screened X B, imbalance n ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hle : ((twinSites X).card : ℝ) ≤ (screened X B).card := by linarith
    have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hr : ((screened X B).card : ℝ) / X ≤ 1 / 4 := by
      rw [div_le_iff₀ hx0]
      linarith
    have hb : 3 * ((((screened X B).card : ℝ) - (twinSites X).card) / X) ^ 2 ≤
        3 * (((screened X B).card : ℝ) / X) ^ 2 := by
      have hh := sub_nonneg.mpr hle
      gcongr
      exact sub_le_self _ (by positivity)
    have hq : 3 * (((screened X B).card : ℝ) / X) ^ 2 ≤ 3 * (1/4:ℝ) ^ 2 := by gcongr
    linarith [(abs_le.mp he).1]
  · intro h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, sub_zero, sub_zero] at he
    exact (not_lt.mpr (abs_le.mp he).2) h

theorem cofinal_iff_screened (Y : ℕ → ℝ) :
    (∃ᶠ X : ℕ in atTop, Real.log X ^ 2 / (2 * (X : ℝ)) <
      Hzero X (Y X) + Czero X (Y X)) ↔
    ∃ᶠ X : ℕ in atTop, 3 * (((screened X (factorWidth X)).card : ℝ) / X) ^ 2 <
      screenedTrace X (factorWidth X) (height X) := by
  apply frequently_congr
  filter_upwards [screened_test, eventually_ge_atTop 3] with X h hx
  exact h _ _ (width_ok hx)

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.cofinal_iff_twins,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.narrow_exact,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.screened_error,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.cofinal_iff_screened] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
