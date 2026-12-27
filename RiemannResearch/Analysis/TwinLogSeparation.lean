import RiemannResearch.Analysis.TwinLogInversion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# Separation of the logarithmic gap two in a three-halves interval

The right endpoint includes two extra integer positions. The
support condition is applied to an ordered pair with its original sign.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinLogFilter

def degree (X : ℝ) := ⌈3 * Real.logb 2 X⌉₊

def labels (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊3*X/2+2⌋₊
def primes (X : ℝ) := (labels X).filter Nat.Prime
def hits (X : ℝ) := (primes X).filter (fun p => p+2 ∈ primes X)
def offset (X : ℝ) (p q : ℕ) := X*(Real.log q - Real.log p) - 3/2

theorem degree_bounds {X : ℝ} (hx : 16 ≤ X) :
    0 < degree X ∧ X^3 ≤ (2:ℝ)^degree X := by
  have hh := Nat.le_ceil (3 * Real.logb 2 X)
  constructor
  · have hp : 0 < Real.logb 2 X := Real.logb_pos (by norm_num) (by linarith)
    have hu : (0 : ℝ) < (degree X : ℝ) := by unfold degree; linarith
    exact_mod_cast hu
  · have h0 : 0 < X := by linarith
    rw [← Real.rpow_natCast (2:ℝ) (degree X), ← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (pow_pos h0 3), Real.logb_pow]
    simpa only [Nat.cast_ofNat, degree] using hh

theorem mem_primes {X : ℝ} (hx : 16 ≤ X) {p : ℕ} :
    p ∈ primes X ↔ X < p ∧ (p : ℝ) ≤ 3*X/2+2 ∧ p.Prime := by
  simp only [primes, labels, mem_filter, Finset.mem_Ioc, Nat.floor_lt (by linarith : 0 ≤ X),
    Nat.le_floor_iff (by linarith : 0 ≤ 3*X/2+2)]
  tauto

theorem mem_hits {X : ℝ} (hx : 16 ≤ X) {p : ℕ} :
    p ∈ hits X ↔ X < p ∧ (p : ℝ) ≤ 3*X/2 ∧ p.Prime ∧ (p+2).Prime := by
  rw [hits, mem_filter, mem_primes hx, mem_primes hx]
  push_cast
  constructor
  · rintro ⟨⟨h,_,a⟩,_,k,b⟩
    exact ⟨h,by linarith,a,b⟩
  · rintro ⟨h,k,a,b⟩
    exact ⟨⟨h,by linarith,a⟩,by linarith,by linarith,b⟩

theorem card_bound {X : ℝ} (hx : 16 ≤ X) : ((primes X).card : ℝ) ≤ X := by
  have h : (primes X).card ≤ (labels X).card := card_le_card (filter_subset _ _)
  have e : ⌊X⌋₊ ≤ ⌊3*X/2+2⌋₊ := Nat.floor_mono (by linarith : X ≤ 3*X/2+2)
  have h' : ((primes X).card : ℝ) ≤ (↑(labels X).card : ℝ) := by exact_mod_cast h
  rw [labels, Nat.card_Ioc, Nat.cast_sub e] at h'
  linarith [Nat.lt_floor_add_one X, Nat.floor_le (by linarith : 0 ≤ 3*X/2+2)]

private theorem log_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q-p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  linarith [(le_div_iff₀ hp).mp (show 1 + (Real.log q - Real.log p) ≤ q / p by linarith)]

theorem separate {X : ℝ} (hx : 16 ≤ X) {p q : ℕ} (hp : p ∈ primes X)
    (hq : q ∈ primes X) :
    (q = p+2 → |offset X p q| < 1/2) ∧
    (q ≠ p+2 → 3/4 < |offset X p q|) := by
  obtain ⟨ha,_,ap⟩ := (mem_primes hx).mp hp
  obtain ⟨hb,hb',bp⟩ := (mem_primes hx).mp hq
  have a : (0:ℝ) < p := by linarith
  have b : (0:ℝ) < q := by linarith
  have x : 0 < X := by linarith
  have h₁ := log_le a b
  have h₂ := log_le b a
  unfold offset
  constructor
  · intro h
    have eq : (q : ℝ) = p+2 := by exact_mod_cast h
    have hl : 0 < Real.log q - Real.log p := sub_pos.mpr (Real.log_lt_log a (by linarith))
    rw [abs_lt]
    constructor
    · have hu : (q : ℝ) ≤ 7*X/4 := by linarith
      linarith [mul_le_mul_of_nonneg_right hu hl.le]
    · linarith [mul_lt_mul_of_pos_right ha hl]
  · intro ne
    by_cases hs : q ≤ p
    · have h := Real.log_le_log b (show (q:ℝ) ≤ p by exact_mod_cast hs)
      have hn := mul_nonpos_of_nonneg_of_nonpos x.le (sub_nonpos.mpr h)
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith
    have ap' := ap.odd_of_ne_two (by intro h; rw [h] at ha; norm_num at ha; linarith)
    have bp' := bp.odd_of_ne_two (by intro h; rw [h] at hb; norm_num at hb; linarith)
    obtain ⟨i,hi⟩ := ap'
    obtain ⟨j,hj⟩ := bp'
    have hd : (p:ℝ)+4 ≤ q := by exact_mod_cast (show p+4 ≤ q by omega)
    have hl : 0 < Real.log q - Real.log p := sub_pos.mpr (Real.log_lt_log a (by linarith))
    have hu : (q : ℝ) ≤ 7*X/4 := by linarith
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right hu hl.le]

theorem probe_pair {X : ℝ} (hx : 16 ≤ X) {p q : ℕ} (hp : p ∈ primes X)
    (hq : q ∈ primes X) :
    probe (degree X) (offset X p q) = if q = p+2 then 1 else 0 := by
  obtain ⟨h,g⟩ := separate hx hp hq
  split
  · next he => exact probe_eq (degree_bounds hx).1 (.inl ⟨h he,rfl⟩)
  · next he => exact probe_eq (degree_bounds hx).1 (.inr ⟨g he,rfl⟩)

theorem exact_sum {X : ℝ} (hx : 16 ≤ X) :
    (∑ p ∈ primes X, ∑ q ∈ primes X, probe (degree X) (offset X p q)) =
      ((hits X).card : ℝ) := by
  calc
    _ = ∑ p ∈ primes X, ∑ q ∈ primes X, (if q = p+2 then (1:ℝ) else 0) :=
      sum_congr rfl fun _ hp => sum_congr rfl fun _ hq => probe_pair hx hp hq
    _ = _ := by simp [hits, sum_boole]

end RiemannResearch.Analysis.TwinLogFilter
