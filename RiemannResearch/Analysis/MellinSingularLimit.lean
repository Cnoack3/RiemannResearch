import RiemannResearch.Analysis.CompositeMellinWidths
import RiemannResearch.Analysis.MellinLocalFactors
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local factors of Notes 484, 458 and 493 at the actual cutoff

Use the all-integer product for the missing factors. Its telescoping
lower bound is independent of the prime number theorem. We identify
the limiting constant by convergence of the prime products and bound
the error for both normalized densities at the actual moving cutoff.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.MellinLocalFactors
open RiemannResearch.Analysis.CompositeMellinTransfer

def upTo (n : ℕ) := (range (n + 1)).filter Nat.Prime

theorem mem_upTo {p n : ℕ} : p ∈ upTo n ↔ p ≤ n ∧ Nat.Prime p := by
  simp [upTo]

theorem upTo_prime (n : ℕ) : ∀ p ∈ upTo n, Nat.Prime p :=
  fun _ hp => (mem_upTo.mp hp).2

def partialS (n : ℕ) := S (upTo n)

/-- The ordered Euler product 2 times the twin-prime constant. -/
def seriesS := ⨅ n : ℕ, partialS n

theorem partialS_antitone : Antitone partialS := by
  intro n m h
  unfold partialS S
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply product_mono _ (fun _ h => odd_ge_three (upTo_prime m) h)
  intro p hp
  obtain ⟨hne,hh⟩ := mem_erase.mp hp
  obtain ⟨hn,hp'⟩ := mem_upTo.mp hh
  exact mem_erase.mpr ⟨hne, mem_upTo.mpr ⟨hn.trans h,hp'⟩⟩

theorem seriesS_le (n : ℕ) : seriesS ≤ partialS n := by
  have h : BddBelow (Set.range partialS) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m,rfl⟩
    exact S_lower (upTo_prime m)
  exact ciInf_le h n

theorem seriesS_bounds : 1 ≤ seriesS ∧ seriesS ≤ 3/2 :=
  ⟨le_ciInf fun m => S_lower (upTo_prime m),
    (seriesS_le 3).trans (cutoff 3 le_rfl).2.2.2⟩

private theorem full_tail (n : ℕ) (hn : 2 ≤ n) :
    (∏ p ∈ Icc 3 n, singular p) = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, telescope]
  push_cast
  rw [show (m : ℝ) + 2 - 1 = m + 1 by ring]

theorem partialS_lower {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    partialS n * (1 - 1 / n) ≤ partialS m := by
  by_cases h : m ≤ n
  · exact (mul_le_of_le_one_right (zero_le_one.trans (S_lower (upTo_prime n)))
      (sub_le_self 1 (by positivity))).trans (partialS_antitone h)
  have hm : n ≤ m := le_of_not_ge h
  let D := Icc 3 m \ Icc 3 n
  let E := (upTo m).erase 2 \ (upTo n).erase 2
  have hfull : Icc 3 n ⊆ Icc 3 m :=
    fun p hp => mem_Icc.mpr ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2.trans hm⟩
  have hsub : (upTo n).erase 2 ⊆ (upTo m).erase 2 := by
    intro p hp
    obtain ⟨hne,hh⟩ := mem_erase.mp hp
    obtain ⟨hpn,hp'⟩ := mem_upTo.mp hh
    exact mem_erase.mpr ⟨hne, mem_upTo.mpr ⟨hpn.trans hm,hp'⟩⟩
  have hes : E ⊆ D := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hne,hh⟩ := mem_erase.mp h₁
    obtain ⟨hpm,hp'⟩ := mem_upTo.mp hh
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨odd_ge_three (upTo_prime m) h₁,hpm⟩,
      fun h => h₂ (mem_erase.mpr ⟨hne,mem_upTo.mpr ⟨(mem_Icc.mp h).2,hp'⟩⟩)⟩
  have hcomp := product_mono hes fun _ h => (mem_Icc.mp (mem_sdiff.mp h).1).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hn.trans hm
  have hD : 1 - 1 / (n : ℝ) ≤ ∏ p ∈ D, singular p := by
    have e : (∏ p ∈ D, singular p) * (∏ p ∈ Icc 3 n, singular p) =
        ∏ p ∈ Icc 3 m, singular p := prod_sdiff hfull
    rw [full_tail n hn, full_tail m (hn.trans hm)] at e
    have hn0 : 0 < (n : ℝ) := by linarith
    have h1 : 0 < (n : ℝ) - 1 := by linarith
    have h2 : 0 < (m : ℝ) - 1 := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) / (2 * ((n : ℝ) - 1)) by positivity)
    rw [e, show (1 - 1 / (n : ℝ)) * (n / (2 * ((n : ℝ) - 1))) = 1/2 by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_left (hD.trans hcomp)
    (zero_le_one.trans (S_lower (upTo_prime n)))).trans_eq ?_
  unfold partialS S E
  rw [mul_assoc, mul_comm (∏ p ∈ (upTo n).erase 2, singular p), prod_sdiff hsub]

/-- A one-sided elementary bound, with the lower estimate retaining the
partial product itself as its constant. -/
theorem tail_estimate {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ partialS n - seriesS ∧ partialS n - seriesS ≤ (3/2 : ℝ) / n := by
  have h : partialS n * (1 - 1 / n) ≤ seriesS :=
    le_ciInf (partialS_lower (by omega : 2 ≤ n))
  have hu : partialS n ≤ 3/2 := (cutoff n hn).2.2.2
  refine ⟨sub_nonneg.mpr (seriesS_le n), le_trans ?_
    (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (n : ℝ)))⟩
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one] at h
  linarith

theorem partialS_limit : Tendsto partialS atTop (𝓝 seriesS) := by
  have h : BddBelow (Set.range partialS) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m,rfl⟩
    exact S_lower (upTo_prime m)
  exact tendsto_atTop_ciInf partialS_antitone h

theorem wheel_upTo : ∀ᶠ X : ℕ in atTop,
    wheelPrimes X = upTo ⌊zetaCut X⌋₊ ∧ buffer X ≤ (⌊zetaCut X⌋₊ : ℝ) := by
  filter_upwards [large_pos, log_atTop_nat.eventually (eventually_gt_atTop 0),
    small_atTop.eventually (eventually_ge_atTop 6250),
    buffer_atTop.eventually (eventually_ge_atTop 2)] with X hX hl hs hk
  change 0 < Real.log X at hl
  have hz : 0 < zetaCut X := Real.exp_pos _
  have hu : zetaCut X ≤ X := by
    unfold zetaCut
    apply le_trans _ (Real.exp_log hX).le
    rw [Real.exp_le_exp]
    exact div_le_self hl.le (by nlinarith)
  have hs0 : 0 < small X := by linarith
  have hb : buffer X ^ 2 ≤ zetaCut X := by
    unfold buffer zetaCut
    rw [sq, ← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
    calc
      _ = 2 * small X ^ 4 := by ring
      _ ≤ Real.log X := (exp_dom_four hs).trans_eq (Real.exp_log hl)
  refine ⟨?_, by nlinarith [Nat.lt_floor_add_one (zetaCut X)]⟩
  ext p
  simp only [wheelPrimes, mem_filter, mem_range, Nat.lt_succ_iff, mem_upTo,
    Nat.le_floor_iff hz.le]
  constructor
  · exact fun h => ⟨h.2.2,h.2.1⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by exact_mod_cast h₁.trans hu, h₂, h₁⟩

theorem wheel_rapid : Rapid fun X => S (wheelPrimes X) - seriesS := by
  intro a
  have h := (rapid_buffer a).const_mul (3/2 : ℝ)
  rw [mul_zero] at h
  have est : ∀ᶠ X in atTop, 0 ≤ S (wheelPrimes X) - seriesS ∧
      S (wheelPrimes X) - seriesS ≤ (3/2 : ℝ) / buffer X := by
    filter_upwards [wheel_upTo, buffer_atTop.eventually (eventually_ge_atTop 3)]
      with X hX hk
    rw [hX.1]
    have he := tail_estimate (n := ⌊zetaCut X⌋₊) (by exact_mod_cast hk.trans hX.2)
    exact ⟨he.1,he.2.trans (div_le_div_of_nonneg_left
      (by norm_num) (Real.exp_pos _) hX.2)⟩
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [est] with X hX
    exact mul_nonneg (by positivity) hX.1
  · filter_upwards [est] with X hX
    exact (mul_le_mul_of_nonneg_left hX.2 (show 0 ≤ |Real.log X| ^ a by positivity)).trans_eq
      (by ring)

theorem normalized_rapid :
    (Rapid fun X => V₁ (wheelPrimes X) / V (wheelPrimes X) - seriesS) ∧
    (Rapid fun X => V₂ (wheelPrimes X) / V (wheelPrimes X) ^ 2 - seriesS) := by
  have eq : ∀ᶠ X in atTop, V₁ (wheelPrimes X) / V (wheelPrimes X) = S (wheelPrimes X) ∧
      V₂ (wheelPrimes X) / V (wheelPrimes X) ^ 2 = S (wheelPrimes X) := by
    filter_upwards [wheel_upTo, buffer_atTop.eventually (eventually_ge_atTop 3)]
      with X hX hk
    rw [hX.1]
    have e := cutoff ⌊zetaCut X⌋₊ (by exact_mod_cast hk.trans hX.2)
    exact ⟨e.1,e.2.1⟩
  constructor
  · intro a
    apply (wheel_rapid a).congr'
    filter_upwards [eq] with X hX
    simp only [hX.1]
  · intro a
    apply (wheel_rapid a).congr'
    filter_upwards [eq] with X hX
    simp only [hX.2]

end RiemannResearch.Analysis.MellinLocalFactors
