import RiemannResearch.RH.NymanGeneratorModulus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A harmonic lower bound for the Nyman generator modulus

Source: user-provided jump-interval argument.  On the disjoint intervals
`(a/k,b/k]` with `2 * (b-a) * k ≤ a`, crossing an integer forces the squared
generator difference to be at least one quarter.  This proves that the
logarithm in the upper modulus is necessary at every fixed interior parameter.
These finite estimates do not assert saturation of any tail capacity.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- The exact floor identity retains both floor jumps and the normalizing term. -/
theorem realGenerator_sub_eq_floor_difference (a b t : ℝ) :
    realGenerator b t - realGenerator a t =
      (b - a) * (⌊1 / t⌋ : ℝ) - ((⌊b / t⌋ : ℝ) - (⌊a / t⌋ : ℝ)) := by
  unfold realGenerator Int.fract
  simp only [div_eq_mul_inv]
  ring

/-- The half-open interval on which the integer `k` is crossed. -/
def nymanJumpInterval (a b : ℝ) (k : ℕ) : Set ℝ :=
  Ioc (a / (k : ℝ)) (b / (k : ℝ))

theorem nymanJumpInterval_subset_unit {a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : b ≤ 1) (hk : 1 ≤ k) :
    nymanJumpInterval a b k ⊆ Ioc (0 : ℝ) 1 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro t ht
  refine ⟨lt_trans (div_pos ha hk0) ht.1, ?_⟩
  exact ht.2.trans ((div_le_one hk0).2 (by linarith))

/-- A crossing in the low-index range costs at least one quarter pointwise. -/
theorem realGenerator_sub_sq_ge_quarter_on_jump {a b t : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k)
    (hsmall : 2 * (b - a) * (k : ℝ) ≤ a)
    (ht : t ∈ nymanJumpInterval a b k) :
    (1 : ℝ) / 4 ≤ (realGenerator b t - realGenerator a t) ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have ht0 : 0 < t := lt_trans (div_pos ha hk0) ht.1
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hat : a < t * (k : ℝ) := (div_lt_iff₀ hk0).1 ht.1
  have htb : t * (k : ℝ) ≤ b := (le_div_iff₀ hk0).1 ht.2
  have hatk : a / t < (k : ℝ) := (div_lt_iff₀ ht0).2 (by nlinarith)
  have hkbt : (k : ℝ) ≤ b / t := (le_div_iff₀ ht0).2 (by nlinarith)
  have hfA : ⌊a / t⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hatk)
  have hfB : (k : ℤ) ≤ ⌊b / t⌋ := Int.le_floor.mpr (by exact_mod_cast hkbt)
  have hgapZ : (1 : ℤ) ≤ ⌊b / t⌋ - ⌊a / t⌋ := by omega
  have hgap : (1 : ℝ) ≤ (⌊b / t⌋ : ℝ) - (⌊a / t⌋ : ℝ) := by
    exact_mod_cast hgapZ
  have hδt : 2 * (b - a) ≤ t := by
    apply (mul_le_mul_iff_right₀ hk0).1
    nlinarith
  have hδdiv : (b - a) / t ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ ht0).2 (by linarith)
  have hf : (b - a) * (⌊1 / t⌋ : ℝ) ≤ (b - a) / t := by
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (Int.floor_le (1 / t)) hδ.le
  rw [realGenerator_sub_eq_floor_difference]
  have hquarter (x : ℝ) (hx : x ≤ -(1 / 2 : ℝ)) : (1 : ℝ) / 4 ≤ x ^ 2 := by
    nlinarith [sq_nonneg (x + 1 / 2)]
  apply hquarter
  linarith

/-- Ordered low-index jump intervals are disjoint, including their endpoints. -/
theorem nymanJumpInterval_disjoint_of_lt {a b : ℝ} {k l : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) (hkl : k < l)
    (hsmall : 2 * (b - a) * (k : ℝ) ≤ a) :
    Disjoint (nymanJumpInterval a b k) (nymanJumpInterval a b l) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (lt_trans (lt_of_lt_of_le Nat.zero_lt_one hk) hkl)
  have hkl' : (k : ℝ) + 1 ≤ l := by
    exact_mod_cast (Nat.succ_le_iff.mpr hkl)
  have hδk : 0 ≤ (b - a) * (k : ℝ) := mul_nonneg (sub_nonneg.mpr hab) hk0.le
  have hgap : b / (l : ℝ) ≤ a / (k : ℝ) := by
    apply (div_le_div_iff₀ hl0 hk0).2
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ (l : ℝ) - (k : ℝ) - 1)]
  apply Set.disjoint_left.2
  intro t htk htl
  exact (not_lt_of_ge (htl.2.trans hgap)) htk.1

/-- The integral of a constant quarter over one jump interval is explicit. -/
theorem integral_nymanJumpIndicator {a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hk : 1 ≤ k) :
    (∫ t, (nymanJumpInterval a b k).indicator (fun _ => (1 : ℝ) / 4) t
      ∂intervalMeasure) = (b - a) / 4 * (k : ℝ)⁻¹ := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsub : nymanJumpInterval a b k ⊆ Ioc (0 : ℝ) 1 :=
    nymanJumpInterval_subset_unit ha hb hk
  have hmeas : MeasurableSet (nymanJumpInterval a b k) := measurableSet_Ioc
  rw [integral_indicator hmeas, setIntegral_const]
  change (volume.restrict (Ioc (0 : ℝ) 1)).real (nymanJumpInterval a b k) •
    ((1 : ℝ) / 4) = _
  rw [measureReal_restrict_apply hmeas, inter_eq_left.mpr hsub]
  unfold nymanJumpInterval Measure.real
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (div_le_div_of_nonneg_right hab hk0.le))]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- The integral lower bound with an arbitrary finite number of disjoint jumps.
The integrability premise is discharged by `realGenerator_sub_sq_integrable`
in the public theorem below. -/
private theorem integral_realGenerator_sub_sq_lower_of_integrable {a b : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hsmall : 2 * (b - a) * (n : ℝ) ≤ a)
    (hInt : Integrable (fun t => (realGenerator b t - realGenerator a t) ^ 2)
      intervalMeasure) :
    (b - a) / 4 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) ≤
      ∫ t, (realGenerator b t - realGenerator a t) ^ 2 ∂intervalMeasure := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa using (integral_nonneg (fun t => sq_nonneg
      (realGenerator b t - realGenerator a t)) :
        0 ≤ ∫ t, (realGenerator b t - realGenerator a t) ^ 2 ∂intervalMeasure)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hδ : 0 < b - a := sub_pos.mpr hab
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hsmall
  have hsmallk (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      2 * (b - a) * (k : ℝ) ≤ a := by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact (mul_le_mul_of_nonneg_left hkn (by positivity)).trans hsmall
  let F : ℕ → ℝ → ℝ := fun k =>
    (nymanJumpInterval a b k).indicator (fun _ => (1 : ℝ) / 4)
  have hFi (k : ℕ) : Integrable (F k) intervalMeasure :=
    (integrable_const ((1 : ℝ) / 4)).indicator measurableSet_Ioc
  have hsumInt (s : Finset ℕ) : Integrable (fun t => ∑ k ∈ s, F k t)
      intervalMeasure := integrable_finsetSum s (fun k _ => hFi k)
  have hpoint (t : ℝ) :
      (∑ k ∈ Finset.Icc 1 n, F k t) ≤
        (realGenerator b t - realGenerator a t) ^ 2 := by
    by_cases hex : ∃ k ∈ Finset.Icc 1 n, t ∈ nymanJumpInterval a b k
    · obtain ⟨k, hk, htk⟩ := hex
      have hsum : (∑ j ∈ Finset.Icc 1 n, F j t) = F k t := by
        apply Finset.sum_eq_single k
        · intro j hj hjk
          have hd : Disjoint (nymanJumpInterval a b j) (nymanJumpInterval a b k) := by
            rcases lt_or_gt_of_ne hjk with hjk' | hkj'
            · exact nymanJumpInterval_disjoint_of_lt ha hab.le
                (Finset.mem_Icc.mp hj).1 hjk' (hsmallk j hj)
            · exact (nymanJumpInterval_disjoint_of_lt ha hab.le
                (Finset.mem_Icc.mp hk).1 hkj' (hsmallk k hk)).symm
          have htj : t ∉ nymanJumpInterval a b j :=
            fun htj => Set.disjoint_left.mp hd htj htk
          exact Set.indicator_of_notMem htj _
        · exact fun h => False.elim (h hk)
      rw [hsum]
      simpa only [F, Set.indicator_of_mem htk] using
        realGenerator_sub_sq_ge_quarter_on_jump ha0 hab
          (Finset.mem_Icc.mp hk).1 (hsmallk k hk) htk
    · have hsum : (∑ k ∈ Finset.Icc 1 n, F k t) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact Set.indicator_of_notMem (fun htk => hex ⟨k, hk, htk⟩) _
      rw [hsum]
      exact sq_nonneg _
  calc
    (b - a) / 4 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) =
        ∑ k ∈ Finset.Icc 1 n, ∫ t, F k t ∂intervalMeasure := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact (integral_nymanJumpIndicator ha0 hab.le hb
        (Finset.mem_Icc.mp hk).1).symm
    _ = ∫ t, ∑ k ∈ Finset.Icc 1 n, F k t ∂intervalMeasure :=
      (integral_finsetSum _ (fun k _ => hFi k)).symm
    _ ≤ ∫ t, (realGenerator b t - realGenerator a t) ^ 2 ∂intervalMeasure :=
      integral_mono (hsumInt _) hInt hpoint

/-- A matching harmonic lower bound for the actual generator integral. -/
theorem integral_realGenerator_sub_sq_lower {a b : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hsmall : 2 * (b - a) * (n : ℝ) ≤ a) :
    (b - a) / 4 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) ≤
      ∫ t, (realGenerator b t - realGenerator a t) ^ 2 ∂intervalMeasure :=
  integral_realGenerator_sub_sq_lower_of_integrable n ha hab hb hsmall
    (realGenerator_sub_sq_integrable a b)

/-- The harmonic lower bound in the actual complex `L²(0,1)` Hilbert space. -/
theorem generator_sub_norm_sq_lower {a b : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hsmall : 2 * (b - a) * (n : ℝ) ≤ a) :
    (b - a) / 4 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) ≤
      ‖generator b - generator a‖ ^ 2 := by
  rw [generator_sub_norm_sq_eq_integral]
  exact integral_realGenerator_sub_sq_lower n ha hab hb hsmall

/-- The requested cutoff at `a / (2δ)` is a specialization of the finite bound. -/
theorem generator_sub_norm_sq_lower_floor {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (b - a) / 4 *
        (∑ k ∈ Finset.Icc 1 ⌊a / (2 * (b - a))⌋₊, (k : ℝ)⁻¹) ≤
      ‖generator b - generator a‖ ^ 2 := by
  apply generator_sub_norm_sq_lower _ ha hab hb
  have hδ : 0 < 2 * (b - a) := mul_pos (by norm_num) (sub_pos.mpr hab)
  have hfloor := Nat.floor_le (div_nonneg ha hδ.le)
  have hmul := mul_le_mul_of_nonneg_left hfloor hδ.le
  calc
    2 * (b - a) * (⌊a / (2 * (b - a))⌋₊ : ℝ) ≤
        (2 * (b - a)) * (a / (2 * (b - a))) := hmul
    _ = a := by field_simp [ne_of_gt (sub_pos.mpr hab)]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.generator_sub_norm_sq_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_sub_norm_sq_lower

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.generator_sub_norm_sq_lower_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_sub_norm_sq_lower_floor

end RiemannResearch.RH.Burnol.ContinuousNyman
