import RiemannResearch.RH.QMellinSampleIncrement
import RiemannResearch.RH.QMellinHeadProduct
import RiemannResearch.RH.QMellinExponentialBarrier
import RiemannResearch.RH.QMellinStrictBudget
import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.RHFalseEnergyConsequences
import RiemannResearch.RH.ZetaTwoProbability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A series criterion for cofinal strict determinant signs

A cutoff schedule uses the same conductors on both sides of the single
sample comparison. Increasing the cutoff after the comparison can only
decrease cost. A single monotone schedule approximates all unrestricted
head costs by the partial sums of these nonnegative charges with arbitrarily
small prescribed additive error. Neither branch of the dichotomy is assumed.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open QFullResidueProjection (conductor)
open ZetaTwoProbability

def CofinalSigns : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ n : ℕ, 2 ^ m ≤ n + 1 ∧ 0 < budgetDet n m

theorem cofinalSigns_iff : CofinalSigns ↔ UniformExactBound := by
  constructor
  · intro h
    by_contra hu
    obtain ⟨m,⟨n,hn,hd⟩,hm⟩ := (h.and_eventually (budgetDet_eventually_neg hu)).exists
    exact not_lt_of_ge hd.le (hm n hn)
  · intro hu
    exact (Eventually.of_forall (uniformExactBound_iff_budgetDet.mp hu)).frequently

theorem riemannHypothesis_of_cofinalSigns (h : CofinalSigns) : RiemannHypothesis :=
  riemannHypothesis_of_uniformExactBound (cofinalSigns_iff.mp h)

def AdmissibleSchedule (N : ℕ → ℕ) : Prop :=
  Monotone N ∧ ∀ m, 2 ^ (m + 1) ≤ N m + 1

def charges (N : ℕ → ℕ) (m : ℕ) : ℝ := sampleCharge (N m) m

variable {N : ℕ → ℕ}

theorem charges_nonneg (hN : AdmissibleSchedule N) (m : ℕ) : 0 ≤ charges N m :=
  sampleCharge_nonneg (hN.2 m)

theorem schedule_step (hN : AdmissibleSchedule N) (m : ℕ) :
    matrixCost (conductor (N (m + 1))) (m + 1) ≤
      matrixCost (conductor (N m)) m + charges N m := by
  exact (stage_matrixCost_anti (hN.2 m) (hN.1 (Nat.le_succ m))).trans_eq
    (matrixCost_update (hN.2 m))

theorem charges_lower (hN : AdmissibleSchedule N) (m : ℕ) :
    legalCost m ≤ ∑ i ∈ Finset.range m, charges N i := by
  have hm := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ m)).trans (hN.2 m)
  refine (legalCost_le_stage hm).trans ?_
  clear hm
  induction m with
  | zero => simp [matrixCost, dotProduct]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (schedule_step hN m).trans (add_le_add ih le_rfl)

/-- No uniform bound assumption. One sequence of cutoffs works at every prefix. -/
theorem exists_schedule_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ → ℕ, AdmissibleSchedule N ∧ ∀ m : ℕ,
      (∑ i ∈ Finset.range m, charges N i) ≤ legalCost m + ε - ε / (m + 1 : ℝ) := by
  let t (m : ℕ) : ℝ := ε / (m + 1 : ℝ)
  have ht (m : ℕ) : t (m + 1) < t m := by
    apply div_lt_div_of_pos_left hε (by positivity)
    push_cast
    linarith
  have he (m : ℕ) : ∃ r : ℕ, ∀ n ≥ r,
      matrixCost (conductor n) (m + 1) < legalCost (m + 1) + (t m - t (m + 1)) :=
    eventually_atTop.mp ((stage_matrixCost_tendsto (m + 1)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (sub_pos.mpr (ht m)))))
  choose R hR using he
  let B (m : ℕ) := max (2 ^ (m + 1)) (R m)
  let N (m : ℕ) := (Finset.range (m + 1)).sup B
  have hB (m : ℕ) : B m ≤ N m :=
    Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hN : AdmissibleSchedule N := by
    constructor
    · intro i j hij
      exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))
    · intro m
      exact ((le_max_left _ _).trans (hB m)).trans (Nat.le_succ _)
  refine ⟨N,hN,?_⟩
  intro m
  change _ ≤ _ + ε - t m
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, t, Nat.cast_zero, zero_add,
      div_one, add_sub_cancel_right]
    rw [legalCost, cost_eq_optimum (legal_hasDyadics 0)]
    exact sq_nonneg _
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hu := hR m (N m) ((le_max_right _ _).trans (hB m))
    rw [matrixCost_update (hN.2 m)] at hu
    have hl := legalCost_le_stage
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ m)).trans (hN.2 m))
    change matrixCost (conductor (N m)) m + charges N m < _ at hu
    linarith only [hu, hl, ih]

theorem cofinalSigns_of_summable (hN : AdmissibleSchedule N) (hu : Summable (charges N)) :
    CofinalSigns := by
  apply cofinalSigns_iff.mpr
  apply legalCost_bdd_iff.mp
  refine ⟨∑' i, charges N i, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact (charges_lower hN m).trans (hu.sum_le_tsum _ (fun i _ => charges_nonneg hN i))

theorem total_charges_ge_one (hN : AdmissibleSchedule N) (hu : Summable (charges N)) :
    1 ≤ ∑' i, charges N i := by
  have h := legalCost_tendsto_one_iff.mpr (cofinalSigns_iff.mp (cofinalSigns_of_summable hN hu))
  exact le_of_tendsto h (Eventually.of_forall (fun m =>
    (charges_lower hN m).trans (hu.sum_le_tsum _ (fun i _ => charges_nonneg hN i))))

theorem exists_total_charges_le (h : CofinalSigns) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ → ℕ, AdmissibleSchedule N ∧ Summable (charges N) ∧
      (∑' i, charges N i) ≤ 1 + ε := by
  obtain ⟨N,hN,hs⟩ := exists_schedule_approx hε
  have hb (m : ℕ) : (∑ i ∈ Finset.range m, charges N i) ≤ 1 + ε := by
    have hp : 0 < ε / (m + 1 : ℝ) := by positivity
    linarith only [hs m, hp, legalCost_lt_one (cofinalSigns_iff.mp h) m]
  have hu := summable_of_sum_range_le (charges_nonneg hN) hb
  exact ⟨N, hN, hu, le_of_tendsto hu.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩

theorem cofinalSigns_iff_summable :
    CofinalSigns ↔ ∃ N : ℕ → ℕ, AdmissibleSchedule N ∧ Summable (charges N) := by
  constructor
  · intro h
    obtain ⟨N,hN,hu,_⟩ := exists_total_charges_le h zero_lt_one
    exact ⟨N,hN,hu⟩
  · rintro ⟨N,hN,hu⟩
    exact cofinalSigns_of_summable hN hu

/-- Each fixed right-hand zero forces large single-sample charges infinitely
often, even when the conductor cutoff grows arbitrarily fast. -/
theorem charges_exponential (hN : AdmissibleSchedule N) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1 < b) (hgap : b * limitFactor s < 1) :
    ∃ᶠ m : ℕ in atTop, b ^ m < charges N m := by
  by_contra hn
  obtain ⟨M,hM⟩ := eventually_atTop.mp (not_frequently.mp hn)
  let S (m : ℕ) := ∑ i ∈ Finset.range m, charges N i
  let H := |S M| + 1 / (b - 1)
  have hb' : 0 < b - 1 := sub_pos.mpr hb
  have hH : 1 ≤ H * (b - 1) := by
    unfold H
    rw [add_mul, div_mul_cancel₀ _ hb'.ne']
    exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hb'.le)
  have hup (m : ℕ) (hm : M ≤ m) : S m ≤ H * b ^ m := by
    induction m, hm using Nat.le_induction with
    | base =>
      have h : |S M| ≤ H := le_add_of_nonneg_right (by positivity)
      exact (le_abs_self _).trans (h.trans
        (le_mul_of_one_le_right ((abs_nonneg _).trans h) (one_le_pow₀ hb.le)))
    | succ m hm ih =>
      have hd : charges N m ≤ b ^ m := le_of_not_gt (hM m hm)
      have he : S (m + 1) = S m + charges N m := Finset.sum_range_succ _ _
      rw [he, pow_succ]
      nlinarith only [ih, hd, mul_le_mul_of_nonneg_right hH (zero_le_one.trans (one_le_pow₀ hb.le (n := m)))]
  have ht : Tendsto (fun m : ℕ => (zetaTwo * (2 + 2 * H)) * (b ^ m * headProduct m s))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (scaled_headProduct_tendsto hs hs1 hb hgap).const_mul (zetaTwo * (2 + 2 * H))
  obtain ⟨m,hm,hlt⟩ :=
    ((eventually_ge_atTop M).and (ht.eventually (gt_mem_nhds (zeroSignal_pos hs)))).exists
  apply not_le_of_gt hlt
  refine (legalCost_product_lower hs hs1 hz m).trans ?_
  calc
    _ ≤ zetaTwo * ((2 + 2 * H) * b ^ m) * headProduct m s := by
      apply mul_le_mul_of_nonneg_right _ (headProduct_pos hs hs1 m).le
      apply mul_le_mul_of_nonneg_left _ zetaTwo_pos.le
      linarith only [(charges_lower hN m).trans (hup m hm), one_le_pow₀ hb.le (n := m)]
    _ = _ := by ring

theorem riemannHypothesis_of_subexponential_charges (hN : AdmissibleSchedule N)
    (hu : ∀ b : ℝ, 1 < b → ∀ᶠ m : ℕ in atTop, charges N m ≤ b ^ m) :
    RiemannHypothesis := by
  by_contra hn
  obtain ⟨s,hz,hs,hs1⟩ := exists_right_zero_of_not_RH hn
  have hr := limitFactor_lt_one hs
  let b := 2 - limitFactor s
  have hb : 1 < b := by unfold b; linarith
  have hgap : b * limitFactor s < 1 := by
    unfold b
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  obtain ⟨m,hm,hm'⟩ := ((charges_exponential hN hs hs1 hz hb hgap).and_eventually (hu b hb)).exists
  exact not_lt_of_ge hm' hm

end RiemannResearch.RH.QRealMellinInterpolation
