import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorCenter
import RiemannResearch.Analysis.TwinDivisorSieve
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The entire deficit in the four-limit comparison

Source: The signed correction and the four limits, pp. 2–3, and equation (6)
in the restored paper. The upper sieve gives boundedness of the real sequences,
which is needed to apply the conditionally complete order limit lemmas.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer LogarithmicPrimePairs CalibratedTwins
open RiemannResearch.NumberTheory.GRHProgressions

def pairDensity (X : ℕ) := onePair X * (count (block X) : ℝ)

def comparison (C : ℝ) (V : ℕ → ℝ) (X : ℕ) :=
  (V X - lower C X (cutoff X)) / X

theorem density_nonneg (X : ℕ) : 0 ≤ pairDensity X := by
  unfold pairDensity onePair
  positivity

theorem density_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, pairDensity X ≤ K := by
  obtain ⟨K,hk,h⟩ := raw_linear
  refine ⟨K, hk, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℕ)] with X hu hx
  have hle : primeOnlyBlock X (2 * X) 2 ≤ raw X := by
    have hl := losses X
    unfold leakage at hl
    linarith only [hl.1, hl.2.1, hl.2.2]
  apply (primeOnly_count_squeeze hx).1.trans
  have hx0 : (0:ℝ) < X := by exact_mod_cast (zero_lt_one.trans hx)
  exact (div_le_iff₀ hx0).mpr (hle.trans hu)

theorem weights_vanish :
    Tendsto (fun X : ℕ => primeOnlyBlock X (2 * X) 2 / X - pairDensity X)
      atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := density_bound
  have hl : Tendsto (fun X : ℕ => Real.log 4 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_top
  have hq := ((((tendsto_const_nhds (x := (1 : ℝ))).add hl).pow 2).sub_const 1).mul_const K
  rw [add_zero, one_pow, sub_self, zero_mul] at hq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hq
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    exact sub_nonneg.mpr (primeOnly_count_squeeze hx).1
  · filter_upwards [hk,eventually_gt_atTop (1:ℕ)] with X hX hx
    have hy : 0 ≤ Real.log 4 / Real.log X :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by exact_mod_cast hx.le))
    have ht : 0 ≤ (1 + Real.log 4 / Real.log X)^2 - 1 := by nlinarith
    change primeOnlyBlock X (2 * X) 2 / X - pairDensity X ≤
      ((1 + Real.log 4 / Real.log X)^2 - 1) * K
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX ht)
    rw [sub_mul, one_mul]
    exact sub_le_sub (primeOnly_count_squeeze hx).2 le_rfl

/-- The exact compensation takes place at scale X. -/
theorem compensation (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) {V : ℕ → ℝ}
    (hv : V = properMass ∨ V = compMass) :
    Tendsto (pairDensity + comparison C V) atTop (𝓝 (2 * Real.log 2 - 1)) := by
  have h := ((restore_second_order grh hc).sub (deficit_error grh C hv)).sub weights_vanish
  rw [sub_zero, sub_zero] at h
  refine h.congr fun X => ?_
  simp only [Pi.add_apply, deficit, comparison, sub_div]
  ring

theorem exact_liminf (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) {V : ℕ → ℝ}
    (hv : V = properMass ∨ V = compMass) :
    liminf (comparison C V) atTop = 2 * Real.log 2 - 1 - limsup pairDensity atTop := by
  have hs := compensation grh hc hv
  let b : ℝ := 2 * Real.log 2 - 1
  obtain ⟨K,_,hk⟩ := density_bound
  have pn : IsBoundedUnder (· ≥ ·) atTop pairDensity :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall density_nonneg)
  have pu : IsBoundedUnder (· ≤ ·) atTop pairDensity := isBoundedUnder_of_eventually_le hk
  have fn : IsBoundedUnder (· ≥ ·) atTop (comparison C V) := by
    refine isBoundedUnder_of_eventually_ge (a := b - 1 - K) ?_
    filter_upwards [hk, (tendsto_order.mp hs).1 (b - 1) (sub_lt_self _ zero_lt_one)] with X hp hx
    change b - 1 < pairDensity X + comparison C V X at hx
    linarith only [hp,hx]
  have fu : IsBoundedUnder (· ≤ ·) atTop (comparison C V) := by
    refine isBoundedUnder_of_eventually_le (a := b + 1) ?_
    filter_upwards [(tendsto_order.mp hs).2 (b + 1) (lt_add_one b)] with X hx
    change pairDensity X + comparison C V X < b + 1 at hx
    linarith only [density_nonneg X,hx]
  have h₁ := le_limsup_add pu pn.isCoboundedUnder_le fu fn
  have h₂ := liminf_add_le pn pu fn fu.isCoboundedUnder_ge
  rw [hs.limsup_eq] at h₁
  rw [hs.liminf_eq] at h₂
  linarith only [h₁,h₂]

theorem density_limsup_nonneg : 0 ≤ limsup pairDensity atTop := by
  obtain ⟨_,_,hk⟩ := density_bound
  exact le_limsup_of_frequently_le (Eventually.of_forall density_nonneg).frequently
    (isBoundedUnder_of_eventually_le hk)

theorem positive_density_iff :
    0 < limsup pairDensity atTop ↔
      ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop, a ≤ pairDensity X := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := exists_between h
    have pn : IsBoundedUnder (· ≥ ·) atTop pairDensity :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall density_nonneg)
    exact ⟨a, ha, (frequently_lt_of_lt_limsup pn.isCoboundedUnder_le hb).mono
      fun _ hx => hx.le⟩
  · rintro ⟨a,ha,hh⟩
    obtain ⟨_,_,hk⟩ := density_bound
    exact ha.trans_le (le_limsup_of_frequently_le hh (isBoundedUnder_of_eventually_le hk))

theorem liminf_bound (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    liminf (fun X : ℕ => (properMass X - lower C X (cutoff X)) / X) atTop ≤
      2 * Real.log 2 - 1 := by
  change liminf (comparison C properMass) atTop ≤ _
  rw [exact_liminf grh hc (Or.inl rfl)]
  exact sub_le_self _ density_limsup_nonneg

theorem strict_iff_abundance (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    liminf (comparison C properMass) atTop < 2 * Real.log 2 - 1 ↔
      ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop,
        a ≤ (Real.log X)^2 / X * (count (block X) : ℝ) := by
  change _ ↔ ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop, a ≤ pairDensity X
  rw [exact_liminf grh hc (Or.inl rfl), ← positive_density_iff]
  constructor <;> intro h <;> linarith only [h]

theorem twins_of_strict (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C)
    (h : liminf (comparison C properMass) atTop < 2 * Real.log 2 - 1) :
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨a,ha,hfreq⟩ := (strict_iff_abundance grh hc).mp h
  apply (CalibratedTwins.count_iff block_covers).mp
  refine hfreq.mono fun X hx => Nat.pos_of_ne_zero fun he => ?_
  rw [he, Nat.cast_zero, mul_zero] at hx
  exact ha.not_ge hx

/-- Failure of strictness forces convergence on the full sequence. -/
theorem no_margin_iff (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    ¬ liminf (comparison C properMass) atTop < 2 * Real.log 2 - 1 ↔
      Tendsto pairDensity atTop (𝓝 0) := by
  rw [strict_iff_abundance grh hc]
  change (¬ ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop, a ≤ pairDensity X) ↔ _
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall
      (fun X => hy.trans_le (density_nonneg X)), ?_⟩
    intro y hy
    by_contra hn
    exact h ⟨y, hy, fun he => hn (he.mono fun _ hi => lt_of_not_ge hi)⟩
  · rintro h ⟨a,ha,hf⟩
    obtain ⟨_,hi,hs⟩ := (hf.and_eventually ((tendsto_order.mp h).2 a ha)).exists
    exact (not_lt_of_ge hi) hs

theorem equality_iff_convergence (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    liminf (comparison C properMass) atTop = 2 * Real.log 2 - 1 ↔
      Tendsto (comparison C properMass) atTop (𝓝 (2 * Real.log 2 - 1)) := by
  constructor
  · intro h
    have hd := (no_margin_iff grh hc).mp (not_lt.mpr h.ge)
    have ht := (compensation grh hc (Or.inl rfl)).sub hd
    rw [sub_zero] at ht
    exact ht.congr (fun X => add_sub_cancel_left (pairDensity X) (comparison C properMass X))
  · exact fun h => h.liminf_eq

/-- The actual large-divisor total has the same first-order limit as
the proper-divisor mass, and saturates the threshold at the next order. -/
theorem large_saturates (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (comparison C (fun X => large X (cutoff X))) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  obtain ⟨K,hK,h⟩ := lower_of_GRH grh
  have he : Tendsto (fun X : ℕ => signedError X (cutoff X) / X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (cost_linear_zero hK.le)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
    exact div_le_div_of_nonneg_right (h X _ hx).1 (Nat.cast_nonneg X)
  have ht := (restore_second_order grh hc).sub he
  rw [sub_zero] at ht
  refine ht.congr fun X => ?_
  rw [comparison, large_signed, lower, restore]
  simp only [add_div, sub_div]
  ring

run_cmd do
  for decl in [``density_nonneg, ``density_bound, ``weights_vanish, ``compensation,
      ``exact_liminf, ``density_limsup_nonneg, ``positive_density_iff,
      ``liminf_bound, ``strict_iff_abundance, ``twins_of_strict,
      ``no_margin_iff, ``equality_iff_convergence, ``large_saturates] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
