import RiemannResearch.Analysis.SimpleCriticalMovingBand
import RiemannResearch.Analysis.OccupiedWindowParity
import RiemannResearch.Analysis.FujiiThirdMomentConsequences

/-! # Exact loss of the critical-line parity detector

We count one sign reversal at each critical root of odd order. We keep the
additional correction for odd orders at least three. All denominators count
analytic copies. Reflection and the Ingham exterior estimate are unconditional.
Only the last moment comparison uses Fujii's input as formalized in
`FujiiThirdMomentConsequences`. No pair correlation law is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector

open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour
open GLSSHorizontalThirdMoment

/-- Odd-order critical zeros, each counted once even when sharing a height. -/
def reversals (T : ℝ) : ℕ :=
  ∑ ρ ∈ cutoff T, if ρ.re = 1 / 2 then zeroMult ρ % 2 else 0

/-- Critical pairs invisible to parity, at all orders including even ones. -/
def criticalPairs (T : ℝ) : ℕ :=
  ∑ ρ ∈ cutoff T, if ρ.re = 1 / 2 then zeroMult ρ / 2 else 0

/-- The remaining false positives of the sign-change test. -/
def oddMultiple (T : ℝ) : ℕ :=
  ∑ ρ ∈ cutoff T, if ρ.re = 1 / 2 ∧ zeroMult ρ ≠ 1 then zeroMult ρ % 2 else 0

theorem prefix_pairs (T : ℝ) :
    criticalPrefix T = reversals T + 2 * criticalPairs T := by
  unfold criticalPrefix reversals criticalPairs
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs <;> omega

theorem reversals_split (T : ℝ) :
    reversals T = simpleCriticalCount T + oddMultiple T := by
  classical
  have hs : (simpleCriticalCount T : ℝ) =
      realSum T (fun ρ => if ρ.re = 1 / 2 ∧ zeroMult ρ = 1 then 1 else 0) := by
    rw [realSum_eq_copies]
    change _ = ∑ i : Copies T, if i.1.1.re = 1 / 2 ∧ zeroMult i.1.1 = 1 then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp [simpleCriticalCount, simpleCriticalCopies]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, hs, realSum, reversals, oddMultiple, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases h : ρ.re = 1 / 2 <;> by_cases hk : zeroMult ρ = 1 <;> simp [h,hk]

theorem oddMultiple_le_pairs (T : ℝ) : oddMultiple T ≤ criticalPairs T := by
  apply Finset.sum_le_sum
  intro ρ _
  by_cases h : ρ.re = 1 / 2
  · simp only [h, true_and, if_true]
    split_ifs <;> omega
  · rw [if_neg (fun he => h he.1), if_neg h]

theorem defect_eq (T : ℝ) :
    (Ncount 0 T : ℝ) - reversals T =
      2 * (rightStrictTail T 0 + criticalPairs T) := by
  have hline : (criticalPrefix T : ℝ) = N0 0 T := by
    rw [onLineCount_eq_realSum, realSum, criticalPrefix, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs <;> simp
  have h := strictTail_zero_add_onLineCount T
  rw [strictTail_eq_twice_right T 0 le_rfl, ← hline, prefix_pairs, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- Exact loss at ANY positive edge, including roots on the boundary. -/
theorem band_defect {T σ : ℝ} (hσ : 1 / 2 < σ) :
    (Ncount 0 T : ℝ) - simpleCriticalCount T =
      2 * (rightOpenBandCount T σ + criticalPairs T) + oddMultiple T +
        2 * rightInclusiveCount T σ := by
  have he := defect_eq T
  rw [← rightOpenBandCount_add_inclusive hσ, reversals_split, Nat.cast_add] at he
  linarith only [he]

/-- Sharp worst-case factors. An order-three root costs two units of
parity deficit but three units of simple-critical deficit. -/
theorem reversal_sandwich (T : ℝ) :
    simpleCriticalCount T ≤ reversals T ∧ reversals T ≤ Ncount 0 T ∧
    2 * (Ncount 0 T - simpleCriticalCount T) ≤ 3 * (Ncount 0 T - reversals T) := by
  have h := prefix_split T
  rw [prefix_pairs T] at h
  have hh := reversals_split T
  have ho := oddMultiple_le_pairs T
  omega

/-- Savings for every pair known to be off the line. -/
theorem corrected_sandwich (T : ℝ) :
    (Ncount 0 T : ℝ) - simpleCriticalCount T ≤
      3 / 2 * ((Ncount 0 T : ℝ) - reversals T) - rightStrictTail T 0 := by
  have he : (reversals T : ℝ) = simpleCriticalCount T + (oddMultiple T : ℝ) := by
    exact_mod_cast reversals_split T
  have ho : (oddMultiple T : ℝ) ≤ criticalPairs T := by exact_mod_cast oddMultiple_le_pairs T
  linarith only [he, ho, defect_eq T]

/-- Residual parity loss strictly inside the right edge. -/
def innerCost (T σ : ℝ) :=
  2 * (rightOpenBandCount T σ + criticalPairs T) / (Ncount 0 T : ℝ)

theorem innerCost_error {T σ : ℝ} (hσ : 1 / 2 < σ) :
    ((Ncount 0 T : ℝ) - reversals T) / (Ncount 0 T : ℝ) - innerCost T σ =
      2 * rightInclusiveCount T σ / (Ncount 0 T : ℝ) := by
  rw [defect_eq, ← rightOpenBandCount_add_inclusive hσ, innerCost, ← sub_div]
  ring

private theorem normalize_edge {T σ C z : ℝ} (hσ : 1 / 2 < σ)
    (hc : 0 ≤ C) (hz : 0 ≤ z)
    (hn : 1 / (16 * Real.pi) * T * Real.log T ≤ (Ncount 0 T : ℝ))
    (hp : 0 < Ncount 0 T) (he : rightInclusiveCount T σ ≤ C * T * Real.log T * z) :
    |((Ncount 0 T : ℝ) - reversals T) / (Ncount 0 T : ℝ) - innerCost T σ| ≤
      (32 * Real.pi * C) * z := by
  have hpos : 0 ≤ rightInclusiveCount T σ :=
    realSum_nonneg T _ (fun ρ _ => by split_ifs <;> norm_num)
  rw [innerCost_error hσ, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp : 0 < (Ncount 0 T : ℝ))).mpr
  calc
    _ ≤ 2 * (C * T * Real.log T * z) := by gcongr
    _ = (32 * Real.pi * C * z) * (1 / (16 * Real.pi) * T * Real.log T) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- Uniform even when the nonnegative margin depends on the cutoff.
This is a first-moment deletion. There is no maximum row or square root loss. -/
theorem ingham_innerCost :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      |((Ncount 0 T : ℝ) - reversals T) / (Ncount 0 T : ℝ) -
        innerCost T (inghamDensityBandEdge T g)| ≤ K * Real.exp (-g) := by
  obtain ⟨C,hC,hb⟩ := ingham_movingBand_count_bound
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  filter_upwards [hb, eventually_count_ge_log, eventually_count_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with T h hn hp hL
  intro g hg
  have hl := zero_lt_one.trans hL
  have hs : 1 / 2 < inghamDensityBandEdge T g := by
    unfold inghamDensityBandEdge
    have := Real.log_pos hL
    exact lt_add_of_pos_right _ (by positivity)
  apply normalize_edge hs hC (Real.exp_pos _).le hn hp
  have hw : 3 * Real.log (Real.log T) + (g - Real.log (Real.log T)) =
      (4 / 3) * Real.log T * (inghamDensityBandEdge T g - 1 / 2) := by
    unfold inghamDensityBandEdge
    field_simp
    ring
  have hh := h _ _ hs.le hw.le
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hl, ← mul_assoc] at hh
  exact hh

/-- With a Selberg profile the full exponent survives, including at the
outer endpoint. The profile is a hypothesis here. -/
theorem selberg_innerCost {a : ℝ} (hd : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 →
      |((Ncount 0 T : ℝ) - reversals T) / (Ncount 0 T : ℝ) - innerCost T σ| ≤
        K * Real.exp (-(a * Real.log T) * (σ - 1 / 2)) := by
  obtain ⟨C,H,hC,hH,hb⟩ := hd
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_count_ge_log, eventually_count_pos]
    with T h hn hp
  intro σ hs hu
  apply normalize_edge hs hC (Real.exp_pos _).le hn hp
  exact (selbergDensityBound_iff_exp T C a (zero_lt_one.trans (hH.trans_le h))).mp
    (hb T h) σ ⟨hs.le,hu⟩

def SimpleDensity : Prop :=
  Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)

def ReversalDensity : Prop :=
  Tendsto (fun T : ℝ => (reversals T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)

theorem simple_iff_reversals : SimpleDensity ↔ ReversalDensity := by
  constructor
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · exact Eventually.of_forall fun T =>
        div_le_div_of_nonneg_right (by exact_mod_cast (reversal_sandwich T).1) (by positivity)
    · filter_upwards [eventually_count_pos] with T hn
      exact (div_le_one (Nat.cast_pos.mpr hn : 0 < (Ncount 0 T : ℝ))).mpr
        (by exact_mod_cast (reversal_sandwich T).2.1)
  · intro h
    unfold ReversalDensity at h
    have hl := ((h.const_mul 3).sub_const 1).div_const 2
    norm_num at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
    · filter_upwards [eventually_count_pos] with T hn
      have hp := (Nat.cast_pos.mpr hn : 0 < (Ncount 0 T : ℝ))
      obtain ⟨h1,h2,h3⟩ := reversal_sandwich T
      have hx : 3 * (reversals T : ℝ) ≤ (Ncount 0 T : ℝ) + 2 * simpleCriticalCount T := by
        exact_mod_cast (show 3 * reversals T ≤ Ncount 0 T + 2 * simpleCriticalCount T by omega)
      field_simp
      linarith only [hx]
    · exact Eventually.of_forall fun T =>
        div_le_div_of_nonneg_right (by exact_mod_cast (reversal_sandwich T).1) (by positivity)

theorem line_of_reversals (h : ReversalDensity) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  (simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical.mp
    (simple_iff_reversals.mpr h)).1

theorem counts_iff_reversals (hF : FujiiThirdMomentAt 2) :
    GLSSCountAsymptotics ↔ ReversalDensity := by
  rw [glss_counts_iff_ties_of_fujii_dyadic hF,
    zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one]
  exact simple_iff_reversals

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.band_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_defect

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.ingham_innerCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ingham_innerCost

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.selberg_innerCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selberg_innerCost

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simple_iff_reversals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_reversals

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.counts_iff_reversals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms counts_iff_reversals

end RiemannResearch.Analysis.CriticalSignDetector
