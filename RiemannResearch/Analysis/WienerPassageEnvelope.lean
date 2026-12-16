import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.FinitePassageConcatenation
import RiemannResearch.Analysis.BrownianPassageBridgeTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of finite Brownian passages by short clock increments

We use the continuous-clock maximal bound in BrownianPassageBridgeTail.
Only a linear number of mesh cells can be crossed by any increasing path,
including the two partial cells on each row. This gives one event for every
endpoint, and then one almost sure bound for every sufficiently large rank.
The target application is the prime Airy grid with rank growing with the mesh.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
open RiemannResearch.Analysis.BrownianFiniteCrossing
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

/-- Extend a bound on each cell to any two physical times. -/
theorem cell_increment {w : ℝ → ℝ} {r : ℕ} (hr : 0 < r) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ i : ℕ, i ≤ 3 * r → ∀ t : ℝ, (i : ℝ) / r ≤ t →
      t ≤ ((i : ℝ) + 1) / r → |w t - w ((i : ℝ) / r)| ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ 3) :
    |w b - w a| ≤ ((r : ℝ) * (b - a) + 3) * B := by
  have hr' : (0 : ℝ) < r := by positivity
  let i := ⌊a * r⌋₊
  let j := ⌊b * r⌋₊
  have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hr'.le)
  have hi : (i : ℝ) ≤ a * r := Nat.floor_le (by positivity)
  have hj : (j : ℝ) ≤ b * r := Nat.floor_le (mul_nonneg (ha.trans hab) hr'.le)
  have ha' : a * r < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb'' : b * r < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj' : j ≤ 3 * r := by
    have h := hj.trans (mul_le_mul_of_nonneg_right hb' hr'.le)
    exact_mod_cast h
  have hleft := hw i (hij.trans hj') a ((div_le_iff₀ hr').mpr hi)
    ((le_div_iff₀ hr').mpr ha'.le)
  have hright := hw j hj' b ((div_le_iff₀ hr').mpr hj) ((le_div_iff₀ hr').mpr hb''.le)
  have hmove (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j) :
      |w ((k : ℝ) / r) - w ((i : ℝ) / r)| ≤ ((k : ℝ) - i) * B := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have step := hw k (by omega) (((k : ℝ) + 1) / r)
        (div_le_div_of_nonneg_right (by linarith) hr'.le) le_rfl
      rw [Nat.cast_succ]
      apply (abs_sub_le _ (w ((k : ℝ) / r)) _).trans
      exact (add_le_add step (ih (by omega))).trans_eq (by ring)
  have htr := abs_sub_le (w b) (w ((j : ℝ) / r)) (w a)
  have htr' := abs_sub_le (w ((j : ℝ) / r)) (w ((i : ℝ) / r)) (w a)
  rw [abs_sub_comm (w ((i : ℝ) / r))] at htr'
  refine (htr.trans (add_le_add hright
    (htr'.trans (add_le_add (hmove j hij le_rfl) hleft)))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hj hb, mul_le_mul_of_nonneg_right ha'.le hb]

/-- A deterministic estimate, uniform over the increasing switching schedule. -/
theorem block_cell_bound {r : ℕ} (hr : 0 < r) (ω : Stack) {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ j < r, ∀ i : ℕ, i ≤ 3 * r → ∀ t : ℝ, (i : ℝ) / r ≤ t →
      t ≤ ((i : ℝ) + 1) / r → |rows ω j t - rows ω j ((i : ℝ) / r)| ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    |block 0 r 0 t ω| ≤ 6 * r * B := by
  obtain ⟨u,⟨hu,hv,hmono⟩,hopt⟩ :=
    optimal_schedule (afterRows (rows ω) 0) (fun i => rows_cont ω _) hr ht.1
  unfold block
  rw [hopt,reward]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range r, ((r : ℝ) * (u (j + 1) - u j) + 3) * B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp only [afterRows, zero_add]
      exact cell_increment hr hb (hw j hj') (hu.ge.trans (hmono 0 j (by omega) (by omega)))
        (hmono _ _ (by omega) (by omega))
        ((hmono (j + 1) r (by omega) le_rfl).trans (hv.le.trans ht.2))
    _ = ((r : ℝ) * t + r * 3) * B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_range_sub, hv, hu, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) r)]) hb

/-- A large increment in one of the first r rows on a cell of length 1/r.
The final cell starting at 3 also covers the right-hand endpoint. -/
def badCells (r : ℕ) (u : ℝ) : Set Stack :=
  ⋃ j ∈ Finset.range r, ⋃ i ∈ Finset.range (3 * r + 1),
    absoluteClockEvent (fun t ω => clock ((i : ℝ≥0) / r) (1 / r) (ω j) t) u

theorem badCells_le {r : ℕ} (hr : 0 < r) (u : ℝ) :
    law.real (badCells r u) ≤ 16 * (r : ℝ)^2 * Real.exp (1 / 2 - u) := by
  have hm : (1 / (r : ℝ≥0)) ≠ 0 := by positivity
  unfold badCells
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range r, ∑ _i ∈ Finset.range (3 * r + 1),
        4 * Real.exp (1 / 2 - u) := by
      apply Finset.sum_le_sum
      intro j _
      apply (measureReal_biUnion_finset_le _ _).trans
      exact Finset.sum_le_sum fun i _ =>
        brownian_absolute_clock (((brownian_row j).shift ((i : ℝ≥0) / r)).smul hm) u
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have he : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hh := mul_le_mul_of_nonneg_right
        (show (r : ℝ) * (3 * r + 1) * 4 ≤ 16 * (r : ℝ)^2 by nlinarith)
        (Real.exp_pos (1 / 2 - u)).le
      linarith only [hh]

theorem good_cell_increment {r : ℕ} (hr : 0 < r) {u : ℝ} {ω : Stack}
    (hgood : ω ∉ badCells r u) {j : ℕ} (hj : j < r) {i : ℕ} (hi : i ≤ 3 * r)
    {t : ℝ} (h₁ : (i : ℝ) / r ≤ t) (h₂ : t ≤ ((i : ℝ) + 1) / r) :
    |rows ω j t - rows ω j ((i : ℝ) / r)| ≤ u / Real.sqrt r := by
  have hr' : (0 : ℝ) < r := by positivity
  have ht : 0 ≤ t := le_trans (by positivity) h₁
  have hx : 0 ≤ t * r - i := sub_nonneg.mpr ((div_le_iff₀ hr').mp h₁)
  have hy := (le_div_iff₀ hr').mp h₂
  let v := (t * r - i).toNNReal
  have hv : v ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hx, NNReal.coe_one]
    linarith
  have hval : |clock ((i : ℝ≥0) / r) (1 / r) (ω j) v| ≤ u := by
    apply le_of_not_gt
    intro h
    apply hgood
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
      mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), v, hv, h⟩⟩
  have eq : (i : ℝ≥0) / r + 1 / r * v = t.toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_one, v, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ ht]
    field_simp
    ring
  have eq' : (i : ℝ≥0) / r = ((i : ℝ) / r).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    simp
  change |(Real.sqrt ((↑(1 / (r : ℝ≥0))) : ℝ))⁻¹ *
    (ω j ((i : ℝ≥0) / r + 1 / r * v) - ω j ((i : ℝ≥0) / r))| ≤ u at hval
  rw [eq,eq',NNReal.coe_div,NNReal.coe_one,NNReal.coe_natCast,one_div,Real.sqrt_inv,
    inv_inv,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hval
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (r : ℝ)), mul_comm]
  exact hval

/-- A sublinear path estimate using only the Wiener clock. -/
theorem passage_envelope {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) {ω : Stack}
    (hgood : ω ∉ badCells r u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    |block 0 r 0 t ω| ≤ 6 * Real.sqrt r * u := by
  refine (block_cell_bound hr ω (B := u / Real.sqrt r) (by positivity)
    (fun _ hj _ hi _ h₁ h₂ => good_cell_increment hr hgood hj hi h₁ h₂) ht).trans_eq ?_
  have hr' : (0 : ℝ) < r := by positivity
  field_simp
  simp [Real.sq_sqrt hr'.le, mul_comm]

/-- The same first rows are reused at different ranks. Summability replaces
any independence assumption between ranks. -/
def level (r : ℕ) : ℝ := 1 / 2 + 4 * Real.log r

theorem eventually_good_cells :
    ∀ᵐ ω ∂law, ∀ᶠ r : ℕ in atTop, ω ∉ badCells r (level r) := by
  have hs : Summable (fun r : ℕ => law.real (badCells r (level r))) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 16)
    intro r
    by_cases hz : r = 0
    · simp [hz,badCells]
    have hr : 0 < r := Nat.pos_of_ne_zero hz
    apply (badCells_le hr (level r)).trans
    rw [show 1 / 2 - level r = -((↑(4 : ℕ) : ℝ) * Real.log r) by unfold level; push_cast; ring,
      Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
    field_simp
    exact le_rfl
  have ht := hs.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  exact ae_eventually_notMem ht

theorem ae_passage_envelope :
    ∀ᵐ ω ∂law, ∀ᶠ r : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 3,
      |block 0 r 0 t ω| ≤ 6 * Real.sqrt r * level r := by
  filter_upwards [eventually_good_cells] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with r hr hr' t ht
  have hp := Real.log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast hr')
  exact passage_envelope hr' (by unfold level; positivity) hr ht

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.cell_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_increment
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.block_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_cell_bound
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.badCells_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badCells_le
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.passage_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_envelope
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.eventually_good_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_good_cells
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.ae_passage_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_passage_envelope

end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
