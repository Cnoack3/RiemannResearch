import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentOnePair
import RiemannResearch.Analysis.SilentLowerPassage
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.TiltedOneSignArithmetic
import RiemannResearch.Analysis.TiltedWeakSingleton
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Adding the signed prime trace without rounding

Source: the user's question on twin infinitude via the negative silent limit.
Only indices with unequal endpoint indicators contribute to the error.
The ordinary prime number theorem gives a square-summable density along the
dyadic blocks, so the signed trace errors there are absolutely summable.
Divergence of the series of unrounded traces remains open.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SilentPrimeTrace
open ActualZeroOrdinate CalibratedTwins TwinJointGram TiltedPrimeOrdinate

/-- The two sets of endpoints are disjoint modulo six. At most the
right endpoint 2X+1 can fall outside the ordinary singleton block. -/
theorem endpoint_bound (X : ℕ) :
    (∑ n ∈ sites X, |imbalance n|) ≤ ((actual {1} X).card : ℝ) + 1 := by
  let f (n : ℕ) := n + 2
  let U := sites X ∪ (sites X).image f
  have hd : Disjoint (sites X) ((sites X).image f) := by
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨m,hpre,rfl⟩ := mem_image.mp hm
    have h₁ := (sites_mem hn).2.2
    have h₂ := (sites_mem hpre).2.2
    unfold f at h₁
    omega
  have hi : Set.InjOn f (↑(sites X) : Set ℕ) := by
    intro n _ m _ he
    exact Nat.add_right_cancel he
  have hs : U.filter Nat.Prime ⊆ insert (2 * X + 1) (actual {1} X) := by
    intro n hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hn
    have hh : X < n ∧ n ≤ 2 * X + 1 := by
      rcases mem_union.mp hm with ht | ht
      · obtain ⟨hl,hu,_⟩ := sites_mem ht
        omega
      · obtain ⟨m,hpre,rfl⟩ := mem_image.mp ht
        obtain ⟨hl,hu,hr⟩ := sites_mem hpre
        unfold f
        omega
    by_cases h : n = 2 * X + 1
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hh.1,by omega⟩,by simpa using hp⟩))
  calc
    _ ≤ endpoints X := by
      refine sum_le_sum fun n _ => ?_
      by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
        norm_num [imbalance, indicator, hp, hq]
    _ = ∑ n ∈ U, indicator n := by
      unfold U
      rw [endpoints, sum_add_distrib, sum_union hd, sum_image hi]
    _ = ((U.filter Nat.Prime).card : ℝ) := by
      simp only [indicator, sum_boole]
    _ ≤ _ := by
      exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)

private theorem mass_bound :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ sites X, |imbalance n|) ≤ 3 * (X : ℝ) / Real.log X := by
  have hs := OneSign.singleton_rate
  rw [HardyLittlewood, Weak.singleton_series] at hs
  filter_upwards [hs.eventually_lt_const (by norm_num : (1:ℝ) < 2),
    eventually_ge_atTop 2] with X hc hx
  have hx1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hx0 : (0 : ℝ) < X := by linarith
  have hl := Real.log_pos hx1
  simp only [rate, scale, card_singleton, pow_one] at hc
  rw [div_mul_eq_mul_div, div_lt_iff₀ hx0] at hc
  apply (endpoint_bound X).trans
  rw [le_div_iff₀ hl]
  linarith [Real.log_le_sub_one_of_pos hx0]

/-- Error controlled by the actual absolute mass of the signed coefficients. -/
theorem error_by_mass :
    ∀ᶠ X : ℕ in atTop, |deficit X (height X) - 2 * (twinSites X).card| ≤
      3 * (∑ n ∈ sites X, |imbalance n|) ^ 2 / (X : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 6, eventually_cross_small,
    height_top.eventually eventually_count_pos] with X hx hcross hn
  let N : ℝ := Ncount 0 (height X)
  have hN : 0 < N := by unfold N; positivity
  rw [deficit_exact hx hn, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_div, abs_of_pos hN, div_le_iff₀ hN]
  unfold residual
  calc
    _ ≤ ∑ n ∈ sites X, ∑ m ∈ sites X,
        |imbalance n| * |imbalance m| * (3 * N / (X : ℝ) ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn' =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hcross n hn' m hm) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring

theorem error_log :
    ∀ᶠ X : ℕ in atTop, |deficit X (height X) - 2 * (twinSites X).card| ≤
      27 / Real.log X ^ 2 := by
  filter_upwards [error_by_mass, mass_bound, eventually_ge_atTop 2] with X he hm hx
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X from hx))
  refine he.trans (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
      (by norm_num : (0 : ℝ) ≤ 3)) (sq_nonneg _)) ?_)
  exact le_of_eq (by field_simp; ring)

def dyadicDeficit (j : ℕ) : ℝ := deficit (2 ^ j) (height (2 ^ j))

def dyadicError (j : ℕ) : ℝ :=
  dyadicDeficit j - 2 * (twinSites (2 ^ j)).card

theorem sum_exact (J : ℕ) :
    ∑ j ∈ range J, dyadicDeficit j =
      (∑ j ∈ range J, 2 * ((twinSites (2 ^ j)).card : ℝ)) +
        ∑ j ∈ range J, dyadicError j := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold dyadicError; ring

theorem error_summable : Summable dyadicError := by
  have hp := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
    (27 / Real.log 2 ^ 2)
  apply Summable.of_norm_bounded_eventually hp
  rw [Nat.cofinite_eq_atTop]
  have h2 := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  filter_upwards [h2.eventually error_log] with j hj
  rw [Real.norm_eq_abs, dyadicError, dyadicDeficit]
  apply hj.trans
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

theorem cumulative_error :
    Tendsto (fun J => (∑ j ∈ range J, dyadicDeficit j) -
      ∑ j ∈ range J, 2 * ((twinSites (2 ^ j)).card : ℝ)) atTop (𝓝 (∑' j, dyadicError j)) := by
  apply error_summable.hasSum.tendsto_sum_nat.congr
  intro J
  rw [sum_exact]
  ring

private theorem cover {p : ℕ} (hp : 1 < p) :
    ∃ j : ℕ, 2 ^ j < p ∧ p ≤ 2 * 2 ^ j := by
  have h (k : ℕ) (hk : p ≤ 2 ^ k) : ∃ j : ℕ, 2 ^ j < p ∧ p ≤ 2 * 2 ^ j := by
    induction k with
    | zero => simp only [pow_zero] at hk; omega
    | succ k ih =>
      by_cases h : p ≤ 2 ^ k
      · exact ih h
      · exact ⟨k,lt_of_not_ge h,by rwa [pow_succ'] at hk⟩
  exact h p Nat.lt_two_pow_self.le

theorem twins_iff_dyadic :
    Twins ↔ ∃ᶠ j : ℕ in atTop, 0 < (twinSites (2 ^ j)).card := by
  rw [frequently_atTop]
  constructor
  · intro ht J
    obtain ⟨p,hp,ha,hb⟩ := ht (2 ^ J)
    obtain ⟨j,hlo,hhi⟩ := cover ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt hp)
    have hj : J ≤ j := by
      by_contra! h
      have he : 2 * 2 ^ j ≤ (2:ℕ) ^ J := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by decide) h
      exact (not_lt_of_ge (hhi.trans he)) hp
    exact ⟨j,hj,card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,ha,hb⟩⟩⟩
  · intro h N
    obtain ⟨j,hj,hp⟩ := h N
    obtain ⟨p,hm⟩ := card_pos.mp hp
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hm
    exact ⟨p,hj.trans_lt (Nat.lt_two_pow_self.trans (mem_Ioc.mp hi).1),ha,hb⟩

private theorem twins_iff_counts :
    Twins ↔ ¬Summable (fun j : ℕ => 2 * ((twinSites (2 ^ j)).card : ℝ)) := by
  rw [twins_iff_dyadic]
  constructor
  · intro h hs
    obtain ⟨j,hpos,hsmall⟩ := (h.and_eventually
      (hs.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ) < 2))).exists
    have h1 : (1:ℝ) ≤ (twinSites (2 ^ j)).card := by
      exact_mod_cast (show 1 ≤ (twinSites (2 ^ j)).card from hpos)
    linarith
  · intro h
    by_contra hn
    have he : ∀ᶠ j : ℕ in atTop, ¬ 0 < (twinSites (2 ^ j)).card := not_frequently.mp hn
    apply h
    obtain ⟨J,hJ⟩ := eventually_atTop.mp he
    refine summable_of_ne_finset_zero (s := range J) fun j hj => ?_
    have hz := hJ j (le_of_not_gt (mt mem_range.mpr hj))
    simp [show (twinSites (2 ^ j)).card = 0 by omega]

/-- Absolute summability of the signed deficits is equivalent to the
existence of a last twin. No rounding or absolute value enters the trace. -/
theorem twins_iff_nonsummable : Twins ↔ ¬Summable dyadicDeficit := by
  rw [twins_iff_counts]
  apply not_congr
  constructor
  · intro h
    refine (h.add error_summable).congr fun j => ?_
    unfold dyadicError
    ring
  · intro h
    refine (h.sub error_summable).congr fun j => ?_
    unfold dyadicError
    ring

theorem twins_iff_divergence :
    Twins ↔ Tendsto (fun J => ∑ j ∈ range J, dyadicDeficit j) atTop atTop := by
  rw [twins_iff_counts, summable_iff_not_tendsto_nat_atTop_of_nonneg
    (fun j : ℕ => show 0 ≤ 2 * ((twinSites (2 ^ j)).card : ℝ) by positivity), not_not]
  constructor
  · intro h
    exact (h.atTop_add error_summable.hasSum.tendsto_sum_nat).congr fun J => (sum_exact J).symm
  · intro h
    apply (h.atTop_add error_summable.hasSum.tendsto_sum_nat.neg).congr
    intro J
    rw [sum_exact]
    ring

theorem divergence_iff_silent :
    Tendsto (fun J => ∑ j ∈ range J, dyadicDeficit j) atTop atTop ↔
      ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, Silent.lowerExcess X T < 4 - 1 / X :=
  twins_iff_divergence.symm.trans Silent.twins_iff_reciprocal

end RiemannResearch.Analysis.SilentPrimeTrace

run_cmd do
  for decl in [``RiemannResearch.Analysis.SilentPrimeTrace.cumulative_error,
      ``RiemannResearch.Analysis.SilentPrimeTrace.twins_iff_nonsummable,
      ``RiemannResearch.Analysis.SilentPrimeTrace.twins_iff_divergence,
      ``RiemannResearch.Analysis.SilentPrimeTrace.divergence_iff_silent] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
