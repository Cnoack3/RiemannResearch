import RiemannResearch.RH.QMellinFirstSign
import RiemannResearch.RH.QMellinStrictBudget
import RiemannResearch.RH.QFiniteEnergyBounds
import RiemannResearch.RH.QMellinAdaptiveSign
import RiemannResearch.RH.QMellinSampleIncrement
import RiemannResearch.RH.QMellinExponentialBarrier
import RiemannResearch.RH.QMellinHeadProduct
import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.RHFalseEnergyConsequences
import RiemannResearch.RH.ZetaTwoProbability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative increases at adaptive conductor cutoffs

Summability of the relative increases characterizes strict cofinal signs.
Even convergence to zero of the relative increases excludes every fixed
zero in the open right half of the critical strip. These estimates do
not require identifying the closure of the full legal span from RH.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open QFullResidueProjection (conductor)
open ZetaTwoProbability

open QFiniteEnergyBounds

/-- At the same conductor cutoff, exactly this much normalized
determinant is spent by the next sample. -/
theorem normalized_budgetDet {m n : ℕ} (hn : 2 ^ m ≤ n + 1) :
    budgetDet n m / determinantScale n m = 1 - matrixCost (conductor n) m := by
  rw [budgetDet_factorization hn]
  exact mul_div_cancel_left₀ _ (determinantScale_pos hn).ne'

theorem budgetDet_step_iff {m n : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    0 < budgetDet n (m + 1) ↔
      sampleCharge n m < budgetDet n m / determinantScale n m := by
  have hm := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ m)).trans hn
  rw [budgetDet_pos_iff hn, matrixCost_update hn, normalized_budgetDet hm]
  constructor <;> intro h <;> linarith only [h]

theorem budgetDet_one_neg : budgetDet 1 1 < 0 := by
  have hn : (2 : ℕ) ^ 1 ≤ 1 + 1 := by decide
  rw [budgetDet_factorization hn, one_conductor_cost]
  apply mul_neg_of_pos_of_neg (determinantScale_pos hn)
  apply sub_neg.mpr
  rw [lt_div_iff₀ (sq_pos_of_pos zetaTwo_pos)]
  nlinarith [zetaTwo_rational_bounds.2, zetaTwo_pos]

variable {N : ℕ → ℕ}

def baseCost (N : ℕ → ℕ) (m : ℕ) : ℝ :=
  1 + matrixCost (conductor (N m)) m

def relativeCharge (N : ℕ → ℕ) (m : ℕ) : ℝ :=
  charges N m / baseCost N m

theorem legalCost_base (hN : AdmissibleSchedule N) (m : ℕ) :
    1 + legalCost m ≤ baseCost N m :=
  add_le_add le_rfl (legalCost_le_stage
    ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ m)).trans (hN.2 m)))

theorem baseCost_ge_one (hN : AdmissibleSchedule N) (m : ℕ) : 1 ≤ baseCost N m := by
  refine le_trans ?_ (legalCost_base hN m)
  rw [legalCost, cost_eq_optimum (legal_hasDyadics m)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem relativeCharge_nonneg (hN : AdmissibleSchedule N) (m : ℕ) :
    0 ≤ relativeCharge N m :=
  div_nonneg (charges_nonneg hN m) (zero_le_one.trans (baseCost_ge_one hN m))

theorem baseCost_succ (hN : AdmissibleSchedule N) (m : ℕ) :
    baseCost N (m + 1) ≤ baseCost N m * (1 + relativeCharge N m) := by
  have hb := zero_lt_one.trans_le (baseCost_ge_one hN m)
  rw [relativeCharge, mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
  unfold baseCost
  linarith only [schedule_step hN m]

theorem baseCost_le_exp (hN : AdmissibleSchedule N) (m : ℕ) :
    baseCost N m ≤ Real.exp (∑ i ∈ Finset.range m, relativeCharge N i) := by
  induction m with
  | zero => simp [baseCost, matrixCost, dotProduct]
  | succ m ih =>
    rw [Finset.sum_range_succ, Real.exp_add]
    apply (baseCost_succ hN m).trans
    refine mul_le_mul ih ?_ (add_nonneg zero_le_one (relativeCharge_nonneg hN m))
      (Real.exp_pos _).le
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem cofinalSigns_iff_summable_relative :
    CofinalSigns ↔ ∃ N : ℕ → ℕ, AdmissibleSchedule N ∧ Summable (relativeCharge N) := by
  constructor
  · intro h
    obtain ⟨N,hN,hu⟩ := cofinalSigns_iff_summable.mp h
    refine ⟨N,hN,Summable.of_nonneg_of_le (relativeCharge_nonneg hN) ?_ hu⟩
    exact fun m => div_le_self (charges_nonneg hN m) (baseCost_ge_one hN m)
  · rintro ⟨N,hN,hu⟩
    apply cofinalSigns_iff.mpr
    apply legalCost_bdd_iff.mp
    refine ⟨Real.exp (∑' i, relativeCharge N i), ?_⟩
    rintro _ ⟨m,rfl⟩
    have hb := hu.sum_le_tsum (Finset.range m) (fun i _ => relativeCharge_nonneg hN i)
    exact (le_add_of_nonneg_left zero_le_one).trans ((legalCost_base hN m).trans
      ((baseCost_le_exp hN m).trans (Real.exp_le_exp.mpr hb)))

/-- Every threshold strictly below 1 / limitFactor s - 1 must be crossed
infinitely often. The cutoff schedule may have arbitrarily large jumps. -/
theorem relativeCharge_frequently_gt (hN : AdmissibleSchedule N)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1 < b) (hgap : b * limitFactor s < 1) :
    ∃ᶠ m : ℕ in atTop, b - 1 < relativeCharge N m := by
  by_contra hn
  obtain ⟨M,hM⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have hpos (m : ℕ) := zero_le_one.trans (baseCost_ge_one hN m)
  have hup (m : ℕ) (hm : M ≤ m) : baseCost N m ≤ baseCost N M * b ^ m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_mul_of_one_le_right (hpos M) (one_le_pow₀ hb.le)
    | succ m hm ih =>
      have hd : relativeCharge N m ≤ b - 1 := le_of_not_gt (hM m hm)
      rw [pow_succ, ← mul_assoc]
      exact (baseCost_succ hN m).trans (mul_le_mul ih (by linarith only [hd])
        (add_nonneg zero_le_one (relativeCharge_nonneg hN m))
        ((hpos m).trans ih))
  have ht : Tendsto (fun m : ℕ => (2 * zetaTwo * baseCost N M) * (b ^ m * headProduct m s))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (scaled_headProduct_tendsto hs hs1 hb hgap).const_mul (2 * zetaTwo * baseCost N M)
  obtain ⟨m,hm,hlt⟩ :=
    ((eventually_ge_atTop M).and (ht.eventually (gt_mem_nhds (zeroSignal_pos hs)))).exists
  apply not_le_of_gt hlt
  refine (legalCost_product_lower hs hs1 hz m).trans ?_
  calc
    _ ≤ zetaTwo * (2 * (baseCost N M * b ^ m)) * headProduct m s := by
      apply mul_le_mul_of_nonneg_right _ (headProduct_pos hs hs1 m).le
      apply mul_le_mul_of_nonneg_left _ zetaTwo_pos.le
      linarith only [(legalCost_base hN m).trans (hup m hm)]
    _ = _ := by ring

theorem riemannHypothesis_of_relativeCharge_tendsto (hN : AdmissibleSchedule N)
    (hu : Tendsto (relativeCharge N) atTop (𝓝 0)) : RiemannHypothesis := by
  by_contra hn
  obtain ⟨s,hz,hs,hs1⟩ := exists_right_zero_of_not_RH hn
  have hr := limitFactor_lt_one hs
  let b := 2 - limitFactor s
  have hb : 1 < b := by unfold b; linarith
  have hgap : b * limitFactor s < 1 := by
    unfold b
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  obtain ⟨m,hm,hm'⟩ := ((relativeCharge_frequently_gt hN hs hs1 hz hb hgap).and_eventually
    (hu.eventually (gt_mem_nhds (sub_pos.mpr hb)))).exists
  exact not_lt_of_ge hm'.le hm

end RiemannResearch.RH.QRealMellinInterpolation
