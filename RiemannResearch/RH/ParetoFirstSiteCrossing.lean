import RiemannResearch.RH.ParetoFirstSiteScalar
import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoProjectedTailUniform
import RiemannResearch.RH.ParetoProjectedTailDrop
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations
import RiemannResearch.RH.ParetoFirstSiteGramConductorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A prescribed rank for the first-site product

Choose the first rank at which the drop to 2N + 1 is bounded by the
cubic window. The weighted hypothesis then reduces to a cofinal rate
for that one rank. Its unconditional growth bound alone does not give
this rate, since the unnormalized error energy could diverge.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine

private theorem crossing_exists (N : ℕ) :
    ∃ k : ℕ, firstSiteDrop k (2 * N + 1) ≤ firstSiteWindow k N := by
  refine ⟨2 * N + 1, ?_⟩
  rw [firstSiteDrop, sub_self, firstSiteWindow]
  positivity

/-- First rank where the remaining drop to the mandatory endpoint is
at most the cubic window. Its definition uses no Möbius error norm. -/
def firstSiteCrossing (N : ℕ) : ℕ :=
  Nat.find (crossing_exists N)

theorem firstSiteCrossing_spec (N : ℕ) :
    firstSiteCrossing N ≤ 2 * N + 1 ∧
    firstSiteDrop (firstSiteCrossing N) (2 * N + 1) ≤ firstSiteWindow (firstSiteCrossing N) N := by
  refine ⟨Nat.find_min' (crossing_exists N) ?_, Nat.find_spec (crossing_exists N)⟩
  rw [firstSiteDrop, sub_self, firstSiteWindow]
  positivity

/-- Below the crossing use the drop at the preceding integer. Above it
use the cubic window. The shift by one is exact. -/
theorem firstSiteCrossing_lower {k N : ℕ} (hk : k ≤ 2 * N + 1) :
    8 * (firstSiteCrossing N : ℝ) ^ 3 / ((N : ℝ) + 1) ≤
      firstSiteWindow k N + firstSiteDrop k (2 * N + 1) := by
  by_cases h : firstSiteCrossing N ≤ k + 1
  · refine le_trans ?_ (le_add_of_nonneg_right (firstSiteDrop_nonneg hk))
    unfold firstSiteWindow
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 3) (by positivity)) (by positivity)
  · let i := firstSiteCrossing N - 1
    have hi : i < firstSiteCrossing N := by unfold i; omega
    have hm : firstSiteWindow i N < firstSiteDrop i (2 * N + 1) :=
      lt_of_not_ge (Nat.find_min (crossing_exists N) hi)
    have hd := firstSiteDrop_nonneg (show k ≤ i by unfold i; omega)
    have he : i + 1 = firstSiteCrossing N := by unfold i; omega
    rw [firstSiteWindow, he] at hm
    have ha : 0 ≤ firstSiteWindow k N := by unfold firstSiteWindow; positivity
    unfold firstSiteDrop at hm hd ⊢
    linarith only [ha, hd, hm]

theorem firstSiteCrossing_upper (N : ℕ) :
    firstSiteProduct (firstSiteCrossing N) (2 * N + 1) N ≤
      32 * ((firstSiteCrossing N : ℝ) + 1) ^ 3 * firstSiteLoadBound N ^ 2 := by
  let k := firstSiteCrossing N
  have h : firstSiteDrop k (2 * N + 1) ≤ firstSiteWindow k N := (firstSiteCrossing_spec N).2
  have ha : 0 ≤ firstSiteWindow k N := by unfold firstSiteWindow; positivity
  have hu : firstSiteIntervalCost k (2 * N + 1) N ≤ 4 * firstSiteWindow k N := by
    unfold firstSiteIntervalCost
    refine (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Real.sqrt_le_sqrt h)) 2).trans_eq ?_
    rw [← two_mul, mul_pow, Real.sq_sqrt ha]
    ring
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg ‖firstSiteMobiusError N‖)).trans_eq ?_
  rw [mul_assoc, firstSiteWindow_mul, Nat.cast_add, Nat.cast_one]
  unfold k
  ring

/-- Unconditional growth control: K_N³ = o(N + 1). -/
theorem firstSiteCrossing_sublinear :
    Tendsto (fun N => (firstSiteCrossing N : ℝ) ^ 3 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (finiteSiteResidual_tendsto.norm.pow 2) ε hε)
  have hw : Tendsto (firstSiteWindow k) atTop (𝓝 0) := by
    unfold firstSiteWindow
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop k, hw.eventually_lt_const hε] with N hN hwN
  have hr : k ≤ 2 * N + 1 := by omega
  have h1 := hk k le_rfl
  have h2 := hk (2 * N + 1) hr
  simp only [Real.dist_eq, abs_lt] at h1 h2
  have hd := firstSiteCrossing_lower hr
  rw [firstSiteDrop, mul_div_assoc] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith only [hd, h1.2, h2.1, hwN, hε]

/-- Necessary rate at the crossing, for any choice of earlier rank. -/
theorem firstSiteCrossing_product_le {k N : ℕ} (hk : k ≤ 2 * N + 1) :
    8 * (firstSiteCrossing N : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 ≤
      firstSiteProduct k (2 * N + 1) N := by
  have hd := mul_le_mul_of_nonneg_right (firstSiteCrossing_lower hk)
    (sq_nonneg ‖firstSiteMobiusError N‖)
  rw [add_mul, firstSiteWindow_mul] at hd
  have he : 8 * (firstSiteCrossing N : ℝ) ^ 3 / ((N : ℝ) + 1) * ‖firstSiteMobiusError N‖ ^ 2 =
      8 * (firstSiteCrossing N : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 := by
    rw [firstSiteLoadBound, Real.sq_sqrt (by positivity)]
    ring
  rw [he] at hd
  have hu := (firstSiteProduct_comparison hk N).2
  unfold firstSiteTwoRankCost at hu
  linarith only [hd, hu]

/-- The sole arithmetic condition, now involving only the cutoff N.
No upper bound on the unnormalized Möbius error energy is assumed. -/
theorem weighted_first_site_iff_crossing :
    (∀ ε : ℝ, 0 < ε → FirstSiteBlockAt ε) ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M,
        (firstSiteCrossing N : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 < ε := by
  constructor
  · intro h ε hε M
    have hs : ∀ t : ℝ, 0 < t → FirstSiteScalarAt t :=
      fun t ht => (weighted_first_site_iff_scalar ht).mp (h t ht)
    obtain ⟨N, hN, _, k, hk, hlt⟩ := firstSiteScalar_cofinal hs M ε hε
    refine ⟨N, hN, ?_⟩
    linarith only [firstSiteCrossing_product_le hk, hlt, hε]
  · intro h ε hε
    have ht : Tendsto (fun N => firstSiteLoadBound N ^ 2) atTop (𝓝 0) := by
      simpa using firstSiteLoadBound_tendsto.pow 2
    have hsmall : 0 < ε / 256 := by positivity
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_lt_const hsmall)
    obtain ⟨N, hN, hlt⟩ := h _ hsmall (M + 1)
    apply (weighted_first_site_iff_scalar hε).mpr
    refine ⟨N, by omega, 2 * N + 1, le_rfl, firstSiteCrossing N, (firstSiteCrossing_spec N).1,
      (firstSiteCrossing_upper N).trans_lt ?_⟩
    have hc : ((firstSiteCrossing N : ℝ) + 1) ^ 3 ≤ 4 * ((firstSiteCrossing N : ℝ) ^ 3 + 1) := by
      nlinarith only [mul_nonneg (sq_nonneg ((firstSiteCrossing N : ℝ)-1))
        (show 0 ≤ (firstSiteCrossing N : ℝ) + 1 by positivity)]
    linarith only [hlt, hM N (by omega), mul_le_mul_of_nonneg_right hc (sq_nonneg (firstSiteLoadBound N))]

/-- Conditional research reduction. Small crossing cost remains open. -/
theorem rh_of_firstSiteCrossing (h : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M,
    (firstSiteCrossing N : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 < ε) : RiemannHypothesis :=
  rh_of_weighted_first_site_blocks (weighted_first_site_iff_crossing.mpr h)

private theorem crossing_floor_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ε ≤ (firstSiteCrossing N : ℝ) ^ 3 * firstSiteLoadBound N ^ 2 := by
  have hn := mt rh_of_firstSiteCrossing h
  push Not at hn
  obtain ⟨ε, hε, M, hM⟩ := hn
  exact ⟨ε, hε, eventually_atTop.2 ⟨M, hM⟩⟩

/-- A bounded subsequence of raw error energies would suffice for RH. -/
theorem firstSiteMobiusError_energy_atTop_of_not_RH (h : ¬ RiemannHypothesis) :
    Tendsto (fun N => ‖firstSiteMobiusError N‖ ^ 2) atTop atTop := by
  obtain ⟨ε, hε, hfloor⟩ := crossing_floor_of_not_RH h
  apply tendsto_atTop.2
  intro B
  have ht := firstSiteCrossing_sublinear.mul_const B
  rw [zero_mul] at ht
  filter_upwards [hfloor, ht.eventually_lt_const hε] with N hn hsmall
  by_contra! hb
  apply hsmall.not_ge
  calc
    ε ≤ _ := hn
    _ = (firstSiteCrossing N : ℝ) ^ 3 / ((N : ℝ) + 1) * ‖firstSiteMobiusError N‖ ^ 2 := by
      rw [firstSiteLoadBound, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.le (by positivity)

/-- Under failure of RH, every stretched exponential with 3b < 2a,
where a is supplied by the proved load estimate, is eventually too small
for the crossing. This comparison uses the squared load. -/
theorem firstSiteCrossing_stretched_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 3 * b < 2 * a → ∀ᶠ N : ℕ in atTop,
      Real.exp (b * firstSiteConductorProfile N) < (firstSiteCrossing N : ℝ) := by
  obtain ⟨a, ha, D, hD, hload⟩ := firstSiteLoadBound_stretched
  obtain ⟨ε, hε, hfloor⟩ := crossing_floor_of_not_RH h
  refine ⟨a, ha, ?_⟩
  intro b hb
  have ht : Tendsto (fun N => Real.exp ((3 * b - 2 * a) * firstSiteConductorProfile N))
      atTop (𝓝 0) := Real.tendsto_exp_comp_nhds_zero.mpr
        (firstSiteConductorProfile_tendsto.const_mul_atTop_of_neg (sub_neg.mpr hb))
  have hu := ht.const_mul (D ^ 2)
  rw [mul_zero] at hu
  filter_upwards [hload, hfloor, hu.eventually_lt_const hε] with N hN hn hsmall
  by_contra! hk
  apply hsmall.not_ge
  calc
    ε ≤ _ := hn
    _ ≤ Real.exp (b * firstSiteConductorProfile N) ^ 3 *
          (D * Real.exp (-a * firstSiteConductorProfile N)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hk 3)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_left_comm, pow_succ _ 2, sq (Real.exp _), sq (Real.exp _),
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteCrossing_sublinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteCrossing_sublinear

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.weighted_first_site_iff_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_first_site_iff_crossing

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_of_firstSiteCrossing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_firstSiteCrossing

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteMobiusError_energy_atTop_of_not_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteMobiusError_energy_atTop_of_not_RH

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteCrossing_stretched_of_not_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteCrossing_stretched_of_not_RH

end RiemannResearch.RH.Pareto.OrdinateCosine
