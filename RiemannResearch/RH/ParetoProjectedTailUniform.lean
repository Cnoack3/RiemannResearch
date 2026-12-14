import RiemannResearch.RH.ParetoProjectedTailDrop
import RiemannResearch.RH.ParetoOrdinatePositiveShare
import RiemannResearch.RH.ParetoOrdinateCosineCompleteness
import RiemannResearch.RH.ParetoOrdinatePairError
import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations
import RiemannResearch.RH.ParetoCompactHead
import RiemannResearch.RH.ParetoCompactCutoffLimits
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ParetoGibbsTailBasis
import RiemannResearch.RH.ParetoHilbertPhysical
import RiemannResearch.RH.ParetoWeights
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.ExactHeadResidualTail
import RiemannResearch.Analysis.ProjectionTailSummability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected Pareto tails with a different ordinate in each rank interval

The moving-input estimate splits the input at an independent head M.
Each head coordinate has a telescoping square budget and the leftover has
mass at most 1/(M+1). All estimates are for complete physical tails.
Source: the projected-tail problem on RH iff. The fixed-input comparison
uses the projection method of ProjectionTailSummability.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis.ProjectionTailSummability

/-- Disjoint rank intervals can have gaps. -/
def RankIntervals (k r : ℕ → ℕ) : Prop :=
  ∀ j, k j ≤ r j ∧ r j ≤ k (j+1)

private def band (k r : ℕ → ℕ) (j : ℕ) :=
  rankResidual (k j) - rankResidual (r j)

private theorem band_drop {k r : ℕ → ℕ} (h : RankIntervals k r)
    (x : ThresholdHilbert) (J : ℕ) :
    (∑ j ∈ Finset.range J, ‖band k r j x‖^2) + ‖rankResidual (k J) x‖^2 ≤
      ‖rankResidual (k 0) x‖^2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, show band k r J x =
      rankResidual (k J) x - rankResidual (r J) x from rfl]
    linarith only [ih, rankResidual_drop (h J).1 x, rankResidual_drop (h J).2 x,
      sq_nonneg ‖rankResidual (r J) x - rankResidual (k (J+1)) x‖]

private theorem band_contraction {k r : ℕ → ℕ} (h : RankIntervals k r)
    (j : ℕ) (x : ThresholdHilbert) :
    ‖band k r j x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖rankResidual (k j) x - rankResidual (r j) x‖^2 ≤ _
  linarith only [rankResidual_drop (h j).1 x, sq_nonneg ‖rankResidual (r j) x‖,
    pow_le_pow_left₀ (norm_nonneg _) (rankResidual_norm_le (k j) x) 2]

private theorem budget_add (J : ℕ) (a b f : ℕ → ℝ) (A B : ℝ)
    (ha : (∑ j ∈ Finset.range J, a j ^ 2) ≤ A ^ 2)
    (hb : (∑ j ∈ Finset.range J, b j ^ 2) ≤ B ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ j < J, 0 ≤ f j ∧ f j ≤ a j + b j) :
    (∑ j ∈ Finset.range J, f j ^ 2) ≤ (A+B)^2 := by
  refine le_trans ?_ ((sum_sq_add_le (Finset.range J) a b).trans ?_)
  · exact Finset.sum_le_sum fun j hj =>
      pow_le_pow_left₀ (hf j (Finset.mem_range.mp hj)).1 (hf j (Finset.mem_range.mp hj)).2 2
  · apply pow_le_pow_left₀ (by positivity)
    exact add_le_add ((Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq hA))
      ((Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq hB))

private theorem cosine_physical (t : ℝ) (n : ℕ) :
    |hilbertGibbsPhysical (cosineRow t) n| ≤ 1 := by
  change |Real.sqrt (paretoWeight n) * Real.cos (Real.log ((n+1:ℕ):ℝ) * t) /
      Real.sqrt (paretoWeight n)| ≤ 1
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (paretoWeight_pos n)).ne']
  exact Real.abs_cos_le_one _

private theorem point_norm_sq (i : ℕ) :
    ‖paretoPointHilbert i‖^2 = paretoWeight i := by
  rw [← real_inner_self_eq_norm_sq, inner_paretoPoint]
  simp

/-- Truncating the inputs to their first M sites costs only the sum of
the norms of those M atoms, even if each test is chosen independently. -/
private theorem band_head_bound {k r : ℕ → ℕ} (h : RankIntervals k r)
    (t : ℕ → ℝ) (J M : ℕ) :
    (∑ j ∈ Finset.range J, ‖band k r j (compactHead M (cosineRow (t j)))‖^2) ≤
      (∑ i ∈ Finset.range M, ‖paretoPointHilbert i‖)^2 := by
  induction M with
  | zero => simp [compactHead]
  | succ M ih =>
    rw [Finset.sum_range_succ (f := fun i => ‖paretoPointHilbert i‖)]
    let e := paretoPointHilbert M
    have hb : (∑ j ∈ Finset.range J, ‖band k r j e‖^2) ≤ ‖e‖^2 := by
      linarith only [band_drop h e J, sq_nonneg ‖rankResidual (k J) e‖,
        pow_le_pow_left₀ (norm_nonneg _) (rankResidual_norm_le (k 0) e) 2]
    refine budget_add J (fun j => ‖band k r j (compactHead M (cosineRow (t j)))‖)
      (fun j => ‖band k r j e‖) _ _ _ ih hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _) ?_
    intro j _
    refine ⟨norm_nonneg _, ?_⟩
    have hs : compactHead (M+1) (cosineRow (t j)) =
        compactHead M (cosineRow (t j)) + hilbertGibbsPhysical (cosineRow (t j)) M • e :=
      Finset.sum_range_succ _ M
    rw [hs, map_add, map_smul]
    apply (norm_add_le _ _).trans
    refine add_le_add le_rfl ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (cosine_physical _ _)

private theorem pareto_column_sum (M : ℕ) :
    (∑ i ∈ Finset.range M, ‖paretoPointHilbert i‖) ≤ 1 + Real.log ((M : ℝ)+1) := by
  have point (i : ℕ) : ‖paretoPointHilbert i‖ ≤ 1 / ((i : ℝ)+1) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [point_norm_sq, paretoWeight, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have aux (m : ℕ) : (∑ i ∈ Finset.range (m+1), ‖paretoPointHilbert i‖) ≤
      1 + Real.log ((m : ℝ)+1) := by
    induction m with
    | zero => simpa using point 0
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hl := Real.log_le_sub_one_of_pos
        (show 0 < ((m:ℝ)+1) / ((m:ℝ)+1+1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at hl
      have he : ((m:ℝ)+1) / ((m:ℝ)+1+1) - 1 =
          -(1 / ((m:ℝ)+1+1)) := by field_simp; ring
      rw [he] at hl
      have hp := point (m+1)
      push_cast at hp ⊢
      linarith only [ih, hl, hp]
  have h := aux M
  rw [Finset.sum_range_succ] at h
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h

/-- Pareto column budget with freely chosen truncation. -/
private theorem band_moving {k r : ℕ → ℕ} (h : RankIntervals k r)
    (t : ℕ → ℝ) (J M : ℕ) :
    (∑ j ∈ Finset.range J, ‖band k r j (cosineRow (t j))‖^2) ≤
      ((∑ i ∈ Finset.range M, ‖paretoPointHilbert i‖) +
        Real.sqrt ((J:ℝ) / ((M:ℝ)+1)))^2 := by
  let x := fun j => cosineRow (t j)
  let y := fun j => compactHead M (x j)
  have hb : (∑ j ∈ Finset.range J, ‖band k r j (x j - y j)‖^2) ≤
      Real.sqrt ((J:ℝ) / ((M:ℝ)+1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _j ∈ Finset.range J, 1/((M:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro j _
        refine (pow_le_pow_left₀ (norm_nonneg _) (band_contraction h j (x j - y j)) 2).trans ?_
        have he : ‖x j - y j‖^2 = ‖hilbertTailShift (x j) M‖^2 := by
          unfold y
          linarith only [compactHead_pythagoras M (x j), head_shift_split M (x j)]
        rw [he, le_div_iff₀ (by positivity), mul_comm]
        exact tailAverage_cosine_le_one M (t j)
      _ = _ := by simp [div_eq_mul_inv]
  refine budget_add J (fun j => ‖band k r j (y j)‖)
    (fun j => ‖band k r j (x j - y j)‖) _ _ _ (band_head_bound h t J M) hb
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) ?_
  intro j _
  refine ⟨norm_nonneg _, ?_⟩
  rw [map_sub]
  have he := norm_add_le (band k r j (y j)) (band k r j (x j) - band k r j (y j))
  rw [show band k r j (y j) + (band k r j (x j) - band k r j (y j)) =
    band k r j (x j) by abel] at he
  exact he

/-- Total cost of discarding early ranks relative to physical cutoffs. -/
def rankWindowCost (k N : ℕ → ℕ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, 25 * ((k j + 1 : ℕ) : ℝ)^3 / ((N j:ℝ)+1)

/-- One common height gives a coefficient-one energy budget, with the
terminal residual retained. -/
theorem fixed_height_budget {k r : ℕ → ℕ} (h : RankIntervals k r)
    (N : ℕ → ℕ) (J : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range J,
        ‖hilbertTailShift (rankResidual (r j) (cosineRow t)) (N j)‖^2) ≤
      (Real.sqrt (rankWindowCost k N J) +
       Real.sqrt (‖rankResidual (k 0) (cosineRow t)‖^2 -
         ‖rankResidual (k J) (cosineRow t)‖^2))^2 := by
  let x := cosineRow t
  have hd := band_drop h x J
  have hn : 0 ≤ ‖rankResidual (k 0) x‖^2 - ‖rankResidual (k J) x‖^2 :=
    (Finset.sum_nonneg fun j _ => sq_nonneg ‖band k r j x‖).trans (le_sub_iff_add_le.mpr hd)
  refine budget_add J (fun j => ‖hilbertTailShift (rankResidual (k j) x) (N j)‖)
    (fun j => ‖band k r j x‖) _ _ _ ?_ ?_ (by positivity) (by positivity) ?_
  · rw [Real.sq_sqrt (show 0 ≤ rankWindowCost k N J from
      Finset.sum_nonneg fun _ _ => by positivity)]
    exact Finset.sum_le_sum fun j _ => earlier_cosine_tail (N j) (k j) t
  · rw [Real.sq_sqrt hn]
    exact le_sub_iff_add_le.mpr hd
  · exact fun j _ => ⟨norm_nonneg _, projected_tail_two_rank (k j) (r j) x (N j)⟩

/-- A different worst height can be used on every disjoint rank interval.
M is an independent physical input cutoff, not a cap on the output tail. -/
theorem moving_height_budget {k r : ℕ → ℕ} (h : RankIntervals k r)
    (N : ℕ → ℕ) (J M : ℕ) (t : ℕ → ℝ) :
    (∑ j ∈ Finset.range J,
        ‖hilbertTailShift (rankResidual (r j) (cosineRow (t j))) (N j)‖^2) ≤
      (Real.sqrt (rankWindowCost k N J) +
        ((∑ i ∈ Finset.range M, ‖paretoPointHilbert i‖) +
         Real.sqrt ((J:ℝ) / ((M:ℝ)+1))))^2 := by
  refine budget_add J (fun j => ‖hilbertTailShift (rankResidual (k j) (cosineRow (t j))) (N j)‖)
    (fun j => ‖band k r j (cosineRow (t j))‖) _ _ _ ?_ (band_moving h t J M)
    (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) ?_
  · rw [Real.sq_sqrt (show 0 ≤ rankWindowCost k N J from
      Finset.sum_nonneg fun _ _ => by positivity)]
    exact Finset.sum_le_sum fun j _ => earlier_cosine_tail (N j) (k j) (t j)
  · exact fun j _ => ⟨norm_nonneg _, projected_tail_two_rank (k j) (r j) _ (N j)⟩

theorem moving_height_log_budget {k r : ℕ → ℕ} (h : RankIntervals k r)
    (N : ℕ → ℕ) (J : ℕ) (t : ℕ → ℝ) :
    (∑ j ∈ Finset.range J,
        ‖hilbertTailShift (rankResidual (r j) (cosineRow (t j))) (N j)‖^2) ≤
      (Real.sqrt (rankWindowCost k N J) + (2 + Real.log ((J:ℝ)+1)))^2 := by
  refine (moving_height_budget h N J J t).trans ?_
  apply pow_le_pow_left₀ (add_nonneg (by positivity)
    (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)))
  have h1 : Real.sqrt ((J:ℝ) / ((J:ℝ)+1)) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by rw [one_pow, div_le_iff₀ (by positivity)]; linarith⟩
  exact add_le_add le_rfl (by linarith only [pareto_column_sum J, h1])


/-- The schedule costs less than one for every window length. -/
theorem rankWindowCost_le_one {k N : ℕ → ℕ}
    (hN : ∀ j, 25 * (k j + 1) ^ 3 * ((j + 1) * (j + 2)) ≤ N j + 1) (J : ℕ) :
    rankWindowCost k N J ≤ 1 := by
  calc
    _ ≤ ∑ j ∈ Finset.range J, paretoWeight j := by
      apply Finset.sum_le_sum
      intro j _
      rw [paretoWeight, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hN j
    _ ≤ 1 := by rw [paretoWeight_partial_sum]; exact sub_le_self _ (by positivity)

/-- A common cutoff works simultaneously for every height and every rank
in the indicated interval. The rank intervals may start at 2*N j+1. -/
theorem simultaneous_projected_tail {k r N : ℕ → ℕ} (h : RankIntervals k r)
    (hN : ∀ j, 25 * (k j + 1) ^ 3 * ((j + 1) * (j + 2)) ≤ N j + 1)
    {J : ℕ} (hJ : 0 < J) :
    ∃ j < J, ∀ m, k j ≤ m → m ≤ r j → ∀ t : ℝ,
      (J:ℝ) * ‖hilbertTailShift (rankResidual m (cosineRow t)) (N j)‖^2 ≤
        (3 + Real.log ((J:ℝ)+1))^2 := by
  classical
  by_contra! hn
  have hex (j : ℕ) : ∃ m, k j ≤ m ∧ m ≤ r j ∧ ∃ t : ℝ, j < J →
      (3 + Real.log ((J:ℝ)+1))^2 <
        (J:ℝ) * ‖hilbertTailShift (rankResidual m (cosineRow t)) (N j)‖^2 := by
    by_cases hj : j < J
    · obtain ⟨m,hm,hr,t,ht⟩ := hn j hj
      exact ⟨m,hm,hr,t,fun _ => ht⟩
    · exact ⟨r j,(h j).1,le_rfl,0,fun hbad => (hj hbad).elim⟩
  choose m hm using hex
  choose t ht using fun j => (hm j).2.2
  have hi : RankIntervals k m := fun j => ⟨(hm j).1, (hm j).2.1.trans (h j).2⟩
  have hs := Finset.sum_lt_sum_of_nonempty (show (Finset.range J).Nonempty from ⟨0,Finset.mem_range.mpr hJ⟩)
    (fun j hj => ht j (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hl : 0 ≤ Real.log ((J:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hc : Real.sqrt (rankWindowCost k N J) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (rankWindowCost_le_one hN J)
  apply (not_lt_of_ge ((moving_height_log_budget hi N J t).trans
    (pow_le_pow_left₀ (by positivity) (show Real.sqrt (rankWindowCost k N J) +
      (2 + Real.log ((J:ℝ)+1)) ≤ 3 + Real.log ((J:ℝ)+1) by linarith only [hc]) 2)))
  exact lt_of_mul_lt_mul_left hs (by positivity)

private theorem shift_add (N : ℕ) (x y : ThresholdHilbert) :
    hilbertTailShift (x+y) N = hilbertTailShift x N + hilbertTailShift y N := by
  ext i
  rfl

private theorem shift_small (x : ThresholdHilbert) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖hilbertTailShift x N‖ < ε := by
  filter_upwards [(hilbertTailShift_energy_tendsto_zero x).eventually_lt_const
    (pow_pos hε 2)] with N hn
  exact lt_of_not_ge fun h => hn.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- Uniformity in *all* legal ranks for a single input. -/
theorem projected_tail_all_ranks (x : ThresholdHilbert) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ‖hilbertTailShift (rankResidual r x) N‖ < ε := by
  let z := x - closedSpace.starProjection x
  have ht : Tendsto (fun r => rankResidual r x) atTop (𝓝 z) := by
    simp only [rankResidual_eq]
    exact tendsto_const_nhds.sub (finiteOptimizer_tendsto x)
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually_lt_const (half_pos hε))
  have hs : ∀ᶠ N : ℕ in atTop, ∀ r ∈ Set.Iio K,
      ‖hilbertTailShift (rankResidual r x) N‖ < ε := by
    exact (eventually_all_finite (Set.finite_Iio K)).mpr fun r _ => shift_small _ hε
  filter_upwards [hs, shift_small z (half_pos hε)] with N ha hb
  intro r
  rcases lt_or_ge r K with hr | hr
  · exact ha r hr
  · have he : rankResidual r x = (rankResidual r x - z) + z := (sub_add_cancel _ _).symm
    rw [he, shift_add]
    apply (norm_add_le _ _).trans_lt
    exact (add_lt_add ((shift_norm_le _ _).trans_lt (hK r hr)) hb).trans_eq (add_halves ε)

private theorem projected_head_all_ranks (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : ℝ),
      ‖hilbertTailShift (rankResidual r (compactHead M (cosineRow t))) N‖ < ε := by
  induction M generalizing ε with
  | zero =>
    refine Eventually.of_forall fun N r t => ?_
    simp only [compactHead, Finset.range_zero, Finset.sum_empty, map_zero]
    exact (shift_norm_le _ _).trans_lt (by simpa using hε)
  | succ M ih =>
    filter_upwards [ih (half_pos hε), projected_tail_all_ranks (paretoPointHilbert M)
      (half_pos hε)] with N ha hb
    intro r t
    have hs : compactHead (M+1) (cosineRow t) = compactHead M (cosineRow t) +
        hilbertGibbsPhysical (cosineRow t) M • paretoPointHilbert M := Finset.sum_range_succ _ M
    rw [hs, map_add, map_smul, shift_add, shift_smul]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Real.norm_eq_abs]
    exact (add_lt_add (ha r t)
      ((mul_le_of_le_one_left (norm_nonneg _) (cosine_physical t M)).trans_lt (hb r))).trans_eq
        (add_halves ε)

/-- Unconditional tightness simultaneously in the ordinate and rank.
The quantifier on N precedes both choices, with no spacing hypothesis. -/
theorem uniform_projected_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : ℝ),
      ‖hilbertTailShift (rankResidual r (cosineRow t)) N‖ < ε := by
  obtain ⟨M,hM⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (pow_pos (half_pos hε) 2)).exists
  filter_upwards [projected_head_all_ranks M (half_pos hε)] with N h
  intro r t
  let x := cosineRow t
  let y := compactHead M x
  have he : ‖x-y‖^2 = ‖hilbertTailShift x M‖^2 := by
    unfold y
    linarith only [compactHead_pythagoras M x, head_shift_split M x]
  have hs : ‖x-y‖ < ε/2 := by
    have ht : ‖x-y‖^2 ≤ 1/((M:ℝ)+1) := by
      rw [he, le_div_iff₀ (by positivity), mul_comm]
      exact tailAverage_cosine_le_one M t
    exact lt_of_not_ge fun hb => (ht.trans_lt hM).not_ge
      (pow_le_pow_left₀ (half_pos hε).le hb 2)
  change ‖hilbertTailShift (rankResidual r x) N‖ < ε
  conv_lhs => rw [show x = (x-y) + y by abel, map_add, shift_add]
  apply (norm_add_le _ _).trans_lt
  exact (add_lt_add (((shift_norm_le _ _).trans (rankResidual_norm_le _ _)).trans_lt hs)
    (h r t)).trans_eq (add_halves ε)

/-- Thus even the worst projected, mass-normalized tail is o(N+1). -/
theorem uniform_tailAverage_sublinear {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : ℝ),
      tailAverage N (rankResidual r (cosineRow t)) < ((N:ℝ)+1)*ε := by
  filter_upwards [uniform_projected_tail (Real.sqrt_pos.mpr hε)] with N h
  intro r t
  unfold tailAverage
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact (pow_lt_pow_left₀ (h r t) (norm_nonneg _) (by decide : 2 ≠ 0)).trans_eq
    (Real.sq_sqrt hε.le)

/-- The first-site block budget retains the terminal residual. A block
may start at any rank and the cutoffs need not have a specified growth rate. -/
def firstSiteBlockCost (k N : ℕ → ℕ) (J : ℕ) : ℝ :=
  (Real.sqrt (∑ j ∈ Finset.range J, 8 * ((k j + 1 : ℕ) : ℝ)^3 / ((N j:ℝ)+1)) +
    Real.sqrt (‖finiteSiteResidual (k 0)‖^2 - ‖finiteSiteResidual (k J)‖^2))^2

theorem first_site_block_budget {k r N : ℕ → ℕ} (h : RankIntervals k r)
    (J : ℕ) (hN : ∀ j < J, 0 < N j) :
    (∑ j ∈ Finset.range J, ‖hilbertTailShift (finiteSiteResidual (r j)) (N j)‖^2) ≤
      firstSiteBlockCost k N J := by
  let e := paretoPointHilbert 0
  have he : ‖e‖^2 = 1/2 := by
    unfold e
    rw [point_norm_sq]
    norm_num [paretoWeight]
  have hd := band_drop h e J
  have hn : 0 ≤ ‖finiteSiteResidual (k 0)‖^2 - ‖finiteSiteResidual (k J)‖^2 :=
    (Finset.sum_nonneg fun j _ => sq_nonneg ‖band k r j e‖).trans (le_sub_iff_add_le.mpr hd)
  unfold firstSiteBlockCost
  refine budget_add J (fun j => ‖hilbertTailShift (finiteSiteResidual (k j)) (N j)‖)
    (fun j => ‖band k r j e‖) _ _ _ ?_ ?_ (by positivity) (by positivity) ?_
  · rw [Real.sq_sqrt (show 0 ≤ ∑ j ∈ Finset.range J, 8 * ((k j + 1 : ℕ) : ℝ)^3 / ((N j:ℝ)+1)
        from Finset.sum_nonneg fun _ _ => by positivity)]
    apply Finset.sum_le_sum
    intro j hj
    have hp := earlier_tail_sq_le (N j) (k j) e
    rw [he] at hp
    rw [first_site_tail_eq (hN j (Finset.mem_range.mp hj)), norm_neg]
    apply hp.trans_eq
    ring
  · rw [Real.sq_sqrt hn]
    exact le_sub_iff_add_le.mpr hd
  · exact fun j _ => ⟨norm_nonneg _, projected_tail_two_rank (k j) (r j) e (N j)⟩

/-- Arbitrary nonnegative weights are allowed up to reciprocal error energy.
There is no division by an error, so vanishing errors cause no singularity. -/
theorem weighted_first_site_bound {k r N : ℕ → ℕ} (h : RankIntervals k r)
    (J : ℕ) (hN : ∀ j < J, 0 < N j) (hr : ∀ j < J, 2 * N j + 1 ≤ r j)
    (w : ℕ → ℝ) (hw : ∀ j < J, 0 ≤ w j ∧ w j * ‖firstSiteMobiusError (N j)‖^2 ≤ 1) :
    ‖firstSiteResidual‖^4 * (∑ j ∈ Finset.range J, w j) ≤ firstSiteBlockCost k N J := by
  refine le_trans ?_ (first_site_block_budget h J hN)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h1 := (first_site_limit_le (r j)).trans (first_site_tail_product (hr j hj'))
  apply (mul_le_mul_of_nonneg_right h1 (hw j hj').1).trans
  rw [mul_assoc, mul_comm _ (w j)]
  exact mul_le_of_le_one_right (sq_nonneg _) (hw j hj').2

/-- A sufficient block criterion. No specific rate, common weight, or
single infinite schedule is required across the successive blocks. -/
theorem rh_of_weighted_first_site_blocks
    (hs : ∀ ε : ℝ, 0 < ε → ∃ (k r N : ℕ → ℕ) (w : ℕ → ℝ) (J : ℕ),
      RankIntervals k r ∧ (∀ j < J, 0 < N j) ∧ (∀ j < J, 2 * N j + 1 ≤ r j) ∧
      (∀ j < J, 0 ≤ w j ∧ w j * ‖firstSiteMobiusError (N j)‖^2 ≤ 1) ∧
      firstSiteBlockCost k N J < ε * (∑ j ∈ Finset.range J, w j)) : RiemannHypothesis := by
  by_contra hn
  have hd := pow_pos (norm_pos_iff.mpr (mt firstSiteResidual_zero_iff.mp hn)) 4
  obtain ⟨k,r,N,w,J,h,hN,hr,hw,hlt⟩ := hs _ hd
  exact (weighted_first_site_bound h J hN hr w hw).not_gt hlt

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.fixed_height_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_height_budget

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.moving_height_log_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_height_log_budget

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.simultaneous_projected_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneous_projected_tail

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.uniform_tailAverage_sublinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_tailAverage_sublinear

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.weighted_first_site_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_first_site_bound

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_of_weighted_first_site_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_weighted_first_site_blocks

end RiemannResearch.RH.Pareto.OrdinateCosine
