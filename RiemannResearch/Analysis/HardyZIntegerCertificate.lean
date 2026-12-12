import RiemannResearch.Analysis.HardyZSimpleCertificate
import RiemannResearch.Analysis.HardyZTwoSidedTaylor

/-!
# Integer certificate for a simple critical zero

A sign change must be explained by at least one odd critical root.
Exclude every possible location of a triple root using only endpoint
norms and the third derivative. The conclusion gives one full unit.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

variable {a b r c : ℝ}

def Weight.feasible (W : Weight) (a b r : ℝ) : Prop :=
  2 * ‖W.F a‖ ≤ sideCost W.z a a r ∧ 2 * ‖W.F b‖ ≤ sideCost W.z b r b

open Classical in
def Weight.hit (W : Weight) (a b : ℝ) : ℝ :=
  if pulse a b = 1 ∧ ¬ ∃ r ∈ Ioc a b, W.feasible a b r then 1 else 0

theorem Weight.hit_binary (W : Weight) (a b : ℝ) : W.hit a b = 0 ∨ W.hit a b = 1 := by
  unfold hit
  split <;> simp

theorem Weight.hit_nonneg (W : Weight) (a b : ℝ) : 0 ≤ W.hit a b := by
  rcases W.hit_binary a b with h|h <;> simp [h]

theorem Weight.hit_le (W : Weight) (hab : a ≤ b) :
    W.hit a b ≤ (simpleCriticalCount b : ℝ) - simpleCriticalCount a := by
  unfold hit
  split
  next h =>
    rcases (simple_mono hab).eq_or_lt with he|he
    · obtain ⟨r, hr, hm⟩ := triple_of_pulse hab h.1 he
      obtain ⟨h₀, h₁, h₂⟩ := W.triple hm
      exact False.elim (h.2 ⟨r, hr,
        split_third W.df W.dv W.dw W.continuous hr.1.le hr.2 h₀ h₁ h₂⟩)
    · have hn : (simpleCriticalCount a : ℝ) + 1 ≤ simpleCriticalCount b := by
        exact_mod_cast (show simpleCriticalCount a + 1 ≤ simpleCriticalCount b from he)
      linarith
  next => exact sub_nonneg.mpr (by exact_mod_cast simple_mono hab)

theorem Weight.cost_nonneg (W : Weight) (hab : a ≤ b) : 0 ≤ W.cost a b :=
  mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))

/-- Optimize the unknown split of the total unweighted L¹ budget. -/
theorem Weight.feasible_cubic (W : Weight) {x y : ℝ} (hr : r ∈ Ioc a b)
    (hf : W.feasible a b r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ^ 3 ≤ ‖W.F a‖) (hb : y ^ 3 ≤ ‖W.F b‖) :
    2 * (x + y) ^ 3 ≤ W.cost a b := by
  have hl := hf.1.trans (sideCost_le W.continuous hr.1.le ⟨le_rfl, hr.1.le⟩)
  have hu := hf.2.trans (sideCost_le W.continuous hr.2 ⟨hr.2, le_rfl⟩)
  have he := cubic_budget hx hy (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2)
    (by linarith [hr.1, hr.2])
    (intervalIntegral.integral_nonneg hr.1.le (μ := volume) (fun t _ => norm_nonneg (W.z t)))
    (intervalIntegral.integral_nonneg hr.2 (μ := volume) (fun t _ => norm_nonneg (W.z t)))
    ((mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)).trans hl)
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans hu)
  rw [intervalIntegral.integral_add_adjacent_intervals
    (W.continuous.norm.intervalIntegrable a r) (W.continuous.norm.intervalIntegrable r b),
    show r - a + (b - r) = b - a by ring] at he
  exact he

def root3 (x : ℝ) : ℝ := x ^ ((↑(3 : ℕ) : ℝ)⁻¹)

theorem root3_cube {x : ℝ} (hx : 0 ≤ x) : (root3 x) ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide)

theorem Weight.hit_of_cubic (W : Weight) (hp : pulse a b = 1)
    (hc : W.cost a b < 2 * (root3 ‖W.F a‖ + root3 ‖W.F b‖) ^ 3) :
    W.hit a b = 1 := by
  unfold hit
  apply if_pos
  refine ⟨hp, ?_⟩
  rintro ⟨r, hr, hf⟩
  exact hc.not_ge (W.feasible_cubic hr hf (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _) (root3_cube (norm_nonneg _)).le
    (root3_cube (norm_nonneg _)).le)

theorem Weight.hit_of_sum (W : Weight) (hp : pulse a b = 1)
    (hc : W.cost a b < 2 * (‖W.F a‖ + ‖W.F b‖)) : W.hit a b = 1 := by
  apply W.hit_of_cubic hp
  apply hc.trans_le
  have h (t : ℝ) : 0 ≤ root3 ‖W.F t‖ := Real.rpow_nonneg (norm_nonneg _) _
  have ha := h a
  have hb := h b
  have hz : 0 ≤ 6 * root3 ‖W.F a‖ * root3 ‖W.F b‖ *
      (root3 ‖W.F a‖ + root3 ‖W.F b‖) := by positivity
  linarith only [hz, root3_cube (norm_nonneg (W.F a)), root3_cube (norm_nonneg (W.F b))]

theorem Weight.signal_le (W : Weight) (a b : ℝ) :
    W.signal a b ≤ ‖W.F a‖ ∧ W.signal a b ≤ ‖W.F b‖ := by
  have h (t : ℝ) : |W.value 1 t| = ‖W.F t‖ := by rw [W.value_abs zero_le_one, one_mul]
  rw [← h a, ← h b]
  unfold signal overlap
  have hx : |W.value 1 a| ≤ |W.value 1 a + W.value 1 b| + |W.value 1 b| := by
    simpa using abs_sub_le (W.value 1 a + W.value 1 b) 0 (W.value 1 b)
  have hy : |W.value 1 b| ≤ |W.value 1 a + W.value 1 b| + |W.value 1 a| := by
    simpa [add_comm] using abs_sub_le (W.value 1 b + W.value 1 a) 0 (W.value 1 a)
  constructor <;> linarith only [hx, hy]

theorem Weight.hit_of_signal (W : Weight) (hp : pulse a b = 1)
    (hc : W.cost a b < 16 * W.signal a b) : W.hit a b = 1 := by
  unfold hit
  apply if_pos
  refine ⟨hp, ?_⟩
  rintro ⟨r, hr, hf⟩
  have hd := W.signal_nonneg a b
  have hx : 0 ≤ root3 (W.signal a b) := Real.rpow_nonneg hd _
  have he := W.feasible_cubic hr hf hx hx
    ((root3_cube hd).le.trans (W.signal_le a b).1)
    ((root3_cube hd).le.trans (W.signal_le a b).2)
  linarith only [hc, he, root3_cube hd]

theorem Weight.hit_lower (W : Weight) (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) (hc : 0 ≤ c) :
    max 0 (min 1 (c * W.signal a b) - c * W.cost a b / 16) ≤ W.hit a b := by
  have h₀ := W.hit_nonneg a b
  have h₁ := W.cost_nonneg hab.le
  apply max_le h₀
  rcases pulse_binary a b with hp|hp
  · have hs : score (W.value 1 a) (W.value 1 b) ≤ pulse a b :=
      score_le_pulse ha hab hga hgb (by positivity) (by positivity)
    rw [score_eq, hp] at hs
    have he : W.signal a b ≤ 0 := (min_le_iff.mp hs).resolve_left (by norm_num)
    exact (sub_le_self _ (by positivity)).trans
      ((min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos hc he).trans h₀))
  rcases lt_or_ge (W.cost a b) (16 * W.signal a b) with ht|ht
  · rw [W.hit_of_signal hp ht]
    exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)
  · apply le_trans _ h₀
    apply sub_nonpos.mpr
    apply (min_le_right _ _).trans
    linarith only [mul_le_mul_of_nonneg_left ht hc]

theorem Weight.cell_le_hit (W : Weight) (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) (hc : 0 ≤ c) :
    W.cell c a b ≤ W.hit a b := by
  rw [W.cell_formula hc]
  apply le_trans _ (W.hit_lower ha hab hga hgb hc)
  exact max_le_max le_rfl (sub_le_sub_left
    (by linarith only [mul_nonneg hc (W.cost_nonneg hab.le)]) _)

def Grid.hits {T : ℝ} (G : Grid T) (W : Weight) : ℝ :=
  ∑ i ∈ Finset.range G.n, W.hit (G.t i) (G.t (i + 1))

theorem Grid.hits_le {T : ℝ} (G : Grid T) (W : Weight) :
    G.hits W ≤ (simpleCriticalCount (G.t G.n) : ℝ) - simpleCriticalCount (G.t 0) := by
  unfold hits
  rw [← Finset.sum_range_sub (fun i => (simpleCriticalCount (G.t i) : ℝ))]
  exact Finset.sum_le_sum fun i hi => W.hit_le (G.step i (Finset.mem_range.mp hi)).le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.hit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.hit_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.hit_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.hit_of_cubic

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.hit_of_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.hit_of_signal

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.hit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.hit_lower

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.cell_le_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.cell_le_hit

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.hits_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.hits_le

end RiemannResearch.Analysis.CriticalSignDetector
