import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Reciprocal logarithms on separated odd parts

A common divisor obstruction for each window bounds the entire tail
on every family with pairwise bounded common divisors. The first term
is retained separately. Later terms cost only O(1/N) in total.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

def oddLog (r : ℕ) : ℝ := Real.log (2 * (r : ℝ) + 1)

theorem oddLog_pos {r : ℕ} (hr : 0 < r) : 0 < oddLog r := by
  apply Real.log_pos
  linarith [show (0 : ℝ) < r by positivity]

theorem oddLog_mono : Monotone oddLog := by
  intro r s h
  apply Real.log_le_log (by positivity)
  linarith [show (r : ℝ) ≤ s by exact_mod_cast h]

/-- Pairwise, rather than collective, bound on common divisors. -/
def oddSeparated (B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, r < s → ∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * s + 1 → d ≤ B

private theorem tail_double (S : Finset ℕ)
    (hg : ∀ r ∈ S, ∀ s ∈ S, r < s → 2 * oddLog r ≤ oddLog s)
    {a : ℝ} (ha : 0 < a) (hl : ∀ r ∈ S, a ≤ oddLog r) :
    ∑ r ∈ S, 1 / oddLog r ≤ 2 / a := by
  classical
  suffices ∀ T : Finset ℕ, (∀ r ∈ T, ∀ s ∈ T, r < s → 2 * oddLog r ≤ oddLog s) →
      ∀ x : ℝ, 0 < x → (∀ r ∈ T, x ≤ oddLog r) →
      ∑ r ∈ T, 1 / oddLog r ≤ 2 / x from this S hg a ha hl
  intro T
  induction T using Finset.strongInductionOn with
  | _ S ih =>
    intro hg x ha hl
    rcases S.eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty]
      positivity
    let m := S.min' he
    have hm : m ∈ S := S.min'_mem he
    have hp := ha.trans_le (hl m hm)
    have ht : ∑ r ∈ S.erase m, 1 / oddLog r ≤ 2 / (2 * oddLog m) := by
      refine ih _ (Finset.erase_ssubset hm)
        (fun r hr s hs => hg r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs))
        (2 * oddLog m) (by positivity) ?_
      intro s hs
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hs
      exact hg m hm s hmem (lt_of_le_of_ne (S.min'_le s hmem) hne.symm)
    rw [← Finset.add_sum_erase _ _ hm]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha (hl m hm))
    rw [show 2 / (2 * oddLog m) = 1 / oddLog m by field_simp] at ht
    exact (add_le_add (le_refl (1 / oddLog m)) ht).trans_eq (by ring)

/-- The bound is uniform over all finite selections, with no right endpoint. -/
theorem logTail_of_spacing {P : ℕ → Prop} {B : ℕ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ r : ℕ in atTop, P r → ∀ s : ℕ, r < s → P s →
      (∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * s + 1 → d ≤ B) → c * r < oddLog s) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, oddSeparated B S →
      (∀ r ∈ S, N ≤ r ∧ P r) →
      ∑ r ∈ S, 1 / oddLog r ≤ 1 / oddLog N + 2 / (c * N) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (hw.and (odd_index_le_exp (show 0 < c / 2 by positivity)))
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with N hN hn
  intro S hs hh
  have hp := oddLog_pos hn
  have gap (r : ℕ) (hr : r ∈ S) (s : ℕ) (ht : s ∈ S) (hlt : r < s) :
      c * r < oddLog s ∧ 2 * oddLog r ≤ c * r := by
    obtain ⟨hw', hu⟩ := hA r (hN.trans (hh r hr).1)
    have hl : oddLog r ≤ c / 2 * r := (Real.log_le_iff_le_exp (by positivity)).mpr hu
    exact ⟨hw' (hh r hr).2 s hlt (hh s ht).2 (hs r hr s ht hlt), by linarith⟩
  rcases S.eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty]
    positivity
  let m := S.min' he
  have hm : m ∈ S := S.min'_mem he
  rw [← Finset.add_sum_erase _ _ hm]
  refine add_le_add (one_div_le_one_div_of_le hp (oddLog_mono (hh m hm).1))
    (tail_double _ ?_ (by positivity) ?_)
  · intro r hr s ht hlt
    obtain ⟨h1, h2⟩ := gap r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase ht) hlt
    exact h2.trans h1.le
  · intro r hr
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hr
    have hl : m < r := lt_of_le_of_ne (S.min'_le r ht) hne.symm
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh m hm).1) hc.le).trans
      (gap m hm r ht hl).1.le

theorem logTail_of_divisor {P : ℕ → Prop} {B : ℕ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, B < d ∧
      ∀ r : ℕ, inJumpWindow c N r → P r → d ∣ 2 * r + 1) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, oddSeparated B S →
      (∀ r ∈ S, N ≤ r ∧ P r) →
      ∑ r ∈ S, 1 / oddLog r ≤ 1 / oddLog N + 2 / (c * N) := by
  apply logTail_of_spacing hc
  filter_upwards [hw, odd_index_le_exp hc] with r hr hu
  obtain ⟨d, hd, hdv⟩ := hr
  intro hpr s hlt hps hsep
  by_contra! hb
  exact hd.not_ge (hsep d (hdv r ⟨le_rfl, hu⟩ hpr)
    (hdv s ⟨hlt.le, (Real.log_le_iff_le_exp (by positivity)).mp hb⟩ hps))

theorem subcritical_logTail {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset ℕ, oddSeparated B S →
      (∀ r ∈ S, N ≤ r ∧ jumpLog (runIndex (testValuation j k) r) ≤ u) →
      ∑ r ∈ S, 1 / oddLog r ≤ 1 / oddLog N + 2 / (c * N) := by
  obtain ⟨c, hc, h⟩ := subcritical_window_divisor hj hn k hu hp
  exact ⟨c, hc, fun B => logTail_of_divisor hc (h B)⟩

/-- Absolute summability and an explicit infinite-tail estimate at prime odd parts. -/
theorem prime_logTail {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let T := {r : ℕ // N ≤ r ∧ Nat.Prime (2 * r + 1) ∧
        jumpLog (runIndex (testValuation j k) r) ≤ u}
      Summable (fun r : T => 1 / oddLog r.val) ∧
      (∑' r : T, 1 / oddLog r.val) ≤ 1 / oddLog N + 2 / (c * N) := by
  classical
  obtain ⟨c, hc, h⟩ := subcritical_logTail hj hn k hu hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [h 1, eventually_gt_atTop 0] with N hN hn'
  let T := {r : ℕ // N ≤ r ∧ Nat.Prime (2 * r + 1) ∧
    jumpLog (runIndex (testValuation j k) r) ≤ u}
  have hb (S : Finset T) : ∑ r ∈ S, 1 / oddLog r.val ≤ 1 / oddLog N + 2 / (c * N) := by
    let f : T → ℕ := fun r => r.val
    have hi : Function.Injective f := fun _ _ he => Subtype.ext he
    have ht (r : ℕ) (hr : r ∈ S.image f) : N ≤ r ∧ Nat.Prime (2 * r + 1) ∧
        jumpLog (runIndex (testValuation j k) r) ≤ u := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
      exact a.property
    suffices oddSeparated 1 (S.image f) by
      have hsum := hN (S.image f) this (fun r hr => ⟨(ht r hr).1, (ht r hr).2.2⟩)
      rw [Finset.sum_image hi.injOn] at hsum
      exact hsum
    intro r hr s hs hlt d hd he
    rcases (ht r hr).2.1.eq_one_or_self_of_dvd d hd with h1 | h1
    · omega
    rcases (ht s hs).2.1.eq_one_or_self_of_dvd d he with h2 | h2 <;> omega
  have hs : Summable (fun r : T => 1 / oddLog r.val) :=
    summable_of_sum_le (fun r => (one_div_pos.mpr
      (oddLog_pos (hn'.trans_le r.property.1))).le) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

#print axioms subcritical_logTail
#print axioms prime_logTail
end RiemannResearch.Analysis.PrimeRuns
