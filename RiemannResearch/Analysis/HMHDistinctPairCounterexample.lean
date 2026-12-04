import RiemannResearch.Analysis.MontgomeryAllPairWordRounding
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Distinct unfolded arrays with a persistent positive small-gap mass

In the interval [0,2n), place two labels at 2i and 2i + 1/(n+1)
for each i < n. Every ordinate is distinct, the intensity is one and
each interval of length one contains at most two points. Nevertheless
the normalized strictly positive pair count tends to 1/2 at every
fixed width between zero and one. These finite arrays isolate what
a bound on equal-ordinate multiplicity can imply for positive gaps.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.HMHDistinctPairCounterexample
open OrdinateCollisionCertificate MontgomeryAllPairWordRounding MontgomeryPositiveGap

abbrev Label (n : ℕ) := Fin n × Bool

def smallGap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def position (n : ℕ) (j : Label n) : ℝ :=
  2 * (j.1.val : ℝ) + if j.2 then smallGap n else 0

private theorem gap_bounds (n : ℕ) : 0 < smallGap n ∧ smallGap n ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  exact ⟨by unfold smallGap; positivity,
    (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith)⟩

private theorem bounds {n : ℕ} (j : Label n) :
    2 * (j.1.val : ℝ) ≤ position n j ∧ position n j ≤ 2 * (j.1.val : ℝ) + 1 := by
  obtain ⟨i, b⟩ := j
  cases b <;> simp [position, (gap_bounds n).1.le, (gap_bounds n).2]

theorem position_mem {n : ℕ} (j : Label n) :
    position n j ∈ Ico 0 (2 * (n : ℝ)) := by
  have hi : (j.1.val : ℝ) + 1 ≤ n := by exact_mod_cast (show j.1.val + 1 ≤ n from j.1.isLt)
  have hnon : (0 : ℝ) ≤ j.1.val := Nat.cast_nonneg _
  exact ⟨by linarith [(bounds j).1], by linarith [(bounds j).2]⟩

private theorem separated {n : ℕ} {i j : Label n} (h : i.1 < j.1) :
    position n i + 1 ≤ position n j := by
  have hij : (i.1.val : ℝ) + 1 ≤ (j.1.val : ℝ) := by
    exact_mod_cast (show i.1.val + 1 ≤ j.1.val from h)
  linarith [(bounds i).2, (bounds j).1]

theorem position_injective (n : ℕ) : Function.Injective (position n) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  obtain rfl | h := eq_or_ne i j
  · cases b <;> cases c <;> simp_all [position, (gap_bounds n).1.ne']
  rcases lt_or_gt_of_ne h with h | h
  · have hs := separated (i := (i, b)) (j := (j, c)) h
    linarith
  · have hs := separated (i := (j, c)) (j := (i, b)) h
    linarith

theorem ties_and_collision (n : ℕ) :
    occurrenceExcess (position n) = 0 ∧ occurrenceCollision (position n) = 2 * n := by
  classical
  have he : occurrenceExcess (position n) = 0 := by
    simp [occurrenceExcess, (position_injective n).eq_iff]
  refine ⟨he, ?_⟩
  rw [occurrenceCollision_eq_card_add_excess, he]
  simp [Label, Nat.mul_comm]

theorem intensity_one {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Label n) : ℝ) / (2 * (n : ℝ)) = 1 := by
  have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show Fintype.card (Label n) = 2 * n by simp [Label, Nat.mul_comm],
    Nat.cast_mul, Nat.cast_ofNat]
  exact div_self (mul_ne_zero (by norm_num) hpos)

/-- Uniform local control for arbitrary real translates of the unit interval. -/
theorem unit_interval_count (n : ℕ) (x : ℝ) :
    (Finset.univ.filter (fun j : Label n => position n j ∈ Ico x (x + 1))).card ≤ 2 := by
  classical
  let s := Finset.univ.filter (fun j : Label n => position n j ∈ Ico x (x + 1))
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hi' := (Finset.mem_filter.mp hi).2
    have hsub : s ⊆ {i.1} ×ˢ (Finset.univ : Finset Bool) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have he : j.1 = i.1 := by
        rcases lt_trichotomy j.1 i.1 with h | h | h
        · have hg := separated (i := j) (j := i) h
          linarith [hj'.1, hi'.2]
        · exact h
        · have hg := separated (i := i) (j := j) h
          linarith [hi'.1, hj'.2]
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he, Finset.mem_univ _⟩
    change s.card ≤ 2
    simpa only [Finset.card_product, Finset.card_singleton, Finset.card_univ,
      Fintype.card_bool, one_mul]
      using Finset.card_le_card hsub
  · change s.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Strict positive gap count per label, using the repository's pair test. -/
def positiveMass (n : ℕ) (q : ℝ) : ℝ :=
  positiveTestSum (position n) (fun d => if d ≤ q then 1 else 0) / (2 * (n : ℝ))

theorem positiveMass_eq_half {n : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : smallGap n ≤ q) (h1 : q < 1) : positiveMass n q = 1 / 2 := by
  classical
  have hpair (i j : Label n) :
      (if position n j < position n i then
        (if position n i - position n j ≤ q then (1 : ℝ) else 0) else 0) =
        if i.1 = j.1 ∧ i.2 = true ∧ j.2 = false then 1 else 0 := by
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    rcases lt_trichotomy a c with h | h | h
    · have hh := separated (i := (a, b)) (j := (c, d)) h
      have hle : ¬position n (c, d) < position n (a, b) := by linarith
      simp [hle, h.ne]
    · subst c
      cases b <;> cases d <;> simp [position, (gap_bounds n).1, (gap_bounds n).1.le, hq]
    · have hh := separated (i := (c, d)) (j := (a, b)) h
      have hlt : position n (c, d) < position n (a, b) := by linarith
      have hgt : ¬position n (a, b) - position n (c, d) ≤ q := by linarith
      simp [hlt, hgt, h.ne']
  unfold positiveMass positiveTestSum
  simp_rw [hpair]
  have hrow (i : Label n) :
      (∑ j : Label n, if i.1 = j.1 ∧ i.2 = true ∧ j.2 = false then (1 : ℝ) else 0) =
      if i.2 then 1 else 0 := by
    rcases i with ⟨a, b⟩
    cases b
    · simp
    · change (∑ j : Label n,
        if a = j.1 ∧ true = true ∧ j.2 = false then (1 : ℝ) else 0) = 1
      rw [Finset.sum_eq_single (a, false)]
      · simp
      · intro j _ hj
        apply if_neg
        rintro ⟨h₁, _, h₂⟩
        exact hj (Prod.ext h₁.symm h₂)
      · simp
  simp_rw [hrow]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem positiveMass_eventually_half {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    ∀ᶠ n : ℕ in atTop, positiveMass n q = 1 / 2 := by
  have hg : Tendsto smallGap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hg.eventually_le_const hq, eventually_gt_atTop (0 : ℕ)] with n h npos
  exact positiveMass_eq_half npos h h1

theorem positiveMass_mono (n : ℕ) : Monotone (positiveMass n) := by
  intro q r hqr
  unfold positiveMass positiveTestSum
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : position n j < position n i
  · simp only [if_pos hp]
    by_cases hq : position n i - position n j ≤ q
    · simp [hq, hq.trans hqr]
    · simp only [if_neg hq]
      split_ifs <;> norm_num
  · simp [hp]

theorem eventually_half_le_positiveMass {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ positiveMass n q := by
  let r := min q (1 / 2)
  have hr : 0 < r := lt_min hq (by norm_num)
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  filter_upwards [positiveMass_eventually_half hr hr'] with n he
  rw [← he]
  exact positiveMass_mono n (min_le_left _ _)

/-- At a single fixed positive width, these simple unit-intensity arrays
fail the sine-kernel pair prediction. -/
theorem positiveMass_quarter_not_sine :
    ¬ Tendsto (fun n : ℕ => positiveMass n (1 / 4)) atTop (𝓝 (sineGapMass (1 / 4))) := by
  have he := positiveMass_eventually_half (q := 1 / 4) (by norm_num) (by norm_num)
  have hu : Tendsto (fun n : ℕ => positiveMass n (1 / 4)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  have hq : sineGapMass (1 / 4) ≤ 1 / 4 := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1 / 4) (by norm_num)
      ((show Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2) by
        fun_prop).intervalIntegrable _ _)
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (1 / 4))
      (fun x _ => sub_le_self _ (sq_nonneg _))
    simpa [sineGapMass] using h
  intro h
  have := tendsto_nhds_unique hu h
  linarith

end RiemannResearch.Analysis.HMHDistinctPairCounterexample
