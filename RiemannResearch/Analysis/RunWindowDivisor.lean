import RiemannResearch.Analysis.RunOddDivisor
import RiemannResearch.Analysis.RunOddApprox
import RiemannResearch.Analysis.RunSingleLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Divisibility of the odd parts of small - jump indices

The window exponent may depend on the progression and threshold but
works for all divisor cutoffs. The exceptional slopes are unchanged.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

open PrimePhasePassage.SharedArray ActualZeroOrdinate

def inJumpWindow (c : ℝ) (N r : ℕ) : Prop :=
  N ≤ r ∧ 2 * (r : ℝ) + 1 ≤ Real.exp (c * N)

theorem subcritical_window_divisor {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ d : ℕ, B < d ∧ ∀ r : ℕ, inJumpWindow c N r →
        jumpLog (runIndex (testValuation j k) r) ≤ u → d ∣ 2 * r + 1 := by
  obtain ⟨i, hi, z, hz, hz', hno⟩ :
      ∃ i, j < i ∧ ∃ z, FirstLeader j z ∧ FirstLeader i z ∧ ¬ oddResonance j z := by
    by_contra h
    exact hn ⟨hu.trans_lt hp, fun i hi z hz hz' => by
      by_contra hno
      exact h ⟨i, hi, z, hz, hz', hno⟩⟩
  let v := testValuation j k
  let x := stride v * freq j z / Real.pi
  have hx : ¬ ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ) := by
    rintro ⟨q, m, hq, hm, he⟩
    apply hno
    refine ⟨k, q, m, hq, hm, ?_⟩
    have ha : z.im / Real.pi + (z.im * z.re / (2 * Real.pi)) / (j : ℝ) =
        freq j z / Real.pi := by
      have hj' : 0 < j := by omega
      unfold freq
      field_simp
    rw [ha, ← mul_div_assoc]
    exact he
  obtain ⟨hv, hs⟩ := testValuation_spec hj k
  have hlt : u < rate j z := by
    by_contra! h
    exact hp.not_ge (slopeRate_le hu fun w hw => (hz.2.1 w hw).trans h)
  obtain ⟨c, hc, he⟩ := small_jump_phase hv hs hz
    (fun hm eq => first_unique (by omega) hi hz hz' hm eq) hu hlt
  refine ⟨c, hc, ?_⟩
  intro B
  obtain ⟨ε, hε, hd⟩ := common_odd_divisor hx B
  obtain ⟨A, hA⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop A, odd_index_le_exp hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((1 / 4 : ℝ) / ε))]
    with N hN hT hL
  let S := fun q : ℕ => ∃ r : ℕ, q = 2 * r + 1 ∧ inJumpWindow c N r ∧
    jumpLog (runIndex v r) ≤ u
  have hS : ∀ q, S q → 0 < q ∧ Odd (q : ℤ) ∧ (q : ℝ) ≤ Real.exp (c * N) ∧
      ∃ m : ℤ, Odd m ∧ |(q : ℝ) * x - m| < ε ∧
        |(q : ℝ) * x - m| * Real.exp (c * N) < 1 / 4 := by
    rintro _ ⟨r, rfl, ⟨hr, hq⟩, hl⟩
    obtain ⟨m, hm, hm'⟩ := odd_approx_cos ((2 * (r : ℝ) + 1) * x)
    have hid : (2 * (r : ℝ) + 1) * x * Real.pi / 2 =
        ((r : ℝ) + 1 / 2) * (stride v * freq j z) := by
      unfold x
      field_simp
      <;> ring
    rw [hid] at hm'
    have hnr : (N : ℝ) ≤ 2 * (r : ℝ) + 1 := by
      linarith [show (N : ℝ) ≤ r by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r]
    have hsmall := (mul_le_mul hm' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnr hc.le))
      (Real.exp_pos _).le (abs_nonneg _)).trans_lt (hA r (hN.trans hr) hl)
    refine ⟨by omega, ⟨(r : ℤ), by push_cast <;> rfl⟩, by push_cast; exact hq, m, hm, ?_⟩
    push_cast
    refine ⟨?_, hsmall⟩
    by_contra! hb
    have hne : (N : ℝ) ≤ Real.exp (c * N) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact hsmall.not_ge (((div_lt_iff₀ hε).mp hL).le.trans
      ((mul_comm (N : ℝ) ε).le.trans (mul_le_mul hb hne (Nat.cast_nonneg _) (abs_nonneg _))))
  obtain ⟨d, hbd, ht⟩ := hd S _ (Real.one_le_exp_iff.mpr (by positivity)) hS
  exact ⟨d, hbd, fun r hr hl => ht _ ⟨r, rfl, hr, hl⟩⟩

theorem prime_odd_part_unique {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ r s : ℕ,
      inJumpWindow c N r → inJumpWindow c N s →
      Nat.Prime (2 * r + 1) → Nat.Prime (2 * s + 1) →
      jumpLog (runIndex (testValuation j k) r) ≤ u →
      jumpLog (runIndex (testValuation j k) s) ≤ u → r = s := by
  obtain ⟨c, hc, h⟩ := subcritical_window_divisor hj hn k hu hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [h 1] with N hN
  obtain ⟨d, hd, ht⟩ := hN
  intro r s hr hs pr ps h1 h2
  have e := (pr.eq_one_or_self_of_dvd d (ht r hr h1)).resolve_left hd.ne'
  have f := (ps.eq_one_or_self_of_dvd d (ht s hs h2)).resolve_left hd.ne'
  omega

/-- An arbitrary collection in one window may witness the bound.
No fixed gap or positive density is required. -/
def boundedDivisorPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k B : ℕ, ∀ c : ℝ, 0 < c → ∃ᶠ N : ℕ in atTop,
    ∀ d : ℕ, (∀ r : ℕ, inJumpWindow c N r →
      jumpLog (runIndex (testValuation j k) r) ≤ 0 → d ∣ 2 * r + 1) → d ≤ B

theorem boundedDivisorMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass boundedDivisorPass (1 / 2) J) ↔
      RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨A, hA⟩ := eventually_atTop.mp (slopeRate_tendsto.eventually_const_lt hd)
    obtain ⟨C, hC⟩ := leaderException_mass
    obtain ⟨J, hJ⟩ := h (slopeMass boundedDivisorPass (1 / 2) A + C)
    apply hJ.not_ge
    refine le_trans ?_ (add_le_add (le_refl (slopeMass boundedDivisorPass (1 / 2) A)) (hC J))
    unfold slopeMass
    rw [← Finset.sum_union_inter]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg (by intros; positivity)))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hij, hw⟩ := Finset.mem_filter.mp hj
    by_cases hjA : j ≤ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hij).1, hjA⟩, hw⟩)
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hij, ?_⟩
    by_contra he
    obtain ⟨h4, k, B, hk⟩ := hw
    obtain ⟨c, hc, hdv⟩ := subcritical_window_divisor h4 he k le_rfl (hA j (by omega))
    obtain ⟨N, hN, d, hd', ht⟩ := ((hk c hc).and_eventually (hdv B)).exists
    exact hd'.not_ge (hN d ht)
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    obtain ⟨hv, hs⟩ := testValuation_spec hj 0
    obtain ⟨A, hA⟩ := eventually_atTop.mp (unit_jump_eventually_of_RH h hj hv hs)
    refine ⟨hj, 0, 2, ?_⟩
    intro c hc
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop A, odd_index_le_exp (show 0 < c / 2 by positivity),
      eventually_ge_atTop 1] with N hN hq hn
    have hT : 2 * (N : ℝ) + 3 ≤ Real.exp (c * N) := by
      rw [show c * (N : ℝ) = c / 2 * N + c / 2 * N by ring, Real.exp_add]
      have ht : (1 : ℝ) ≤ N := by exact_mod_cast hn
      nlinarith
    intro d hd
    have h1 := hd N ⟨le_rfl, by linarith⟩ (hA N hN)
    have h2 := hd (N + 1) ⟨by omega, by push_cast; linarith⟩ (hA _ (by omega))
    have h3 := Nat.dvd_sub h2 h1
    exact Nat.le_of_dvd (by decide : 0 < 2) (by convert h3 using 1; omega)

#print axioms subcritical_window_divisor
#print axioms prime_odd_part_unique
#print axioms boundedDivisorMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
