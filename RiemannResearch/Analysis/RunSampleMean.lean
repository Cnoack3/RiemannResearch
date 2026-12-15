import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega


/-!
# Uniform recovery from pairs on a fixed stride

Source: user-provided residue-class argument for quadratic samples.
The cutoffs for the finitely many offsets can be maximized before
choosing the start or the retained subset. The criterion below isolates
the separate arithmetic question of unbounded mass of passing slopes.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- A fixed lag recovers the rate if both observations lie in a common
jump window eventually and their odd parts have bounded common divisors. -/
theorem sample_pair_limit {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j) (k : ℕ)
    {F : ℕ → ℕ} (hq : Tendsto F atTop atTop) {h B : ℕ}
    (hwin : ∀ t : ℝ, 0 < t → ∀ᶠ r : ℕ in atTop, inJumpWindow t (F r) (F (r+h)))
    (hbound : ∀ r d : ℕ, d ∣ 2 * F r + 1 → d ∣ 2 * F (r+h) + 1 → d ≤ B) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) (F r)))
      (jumpLog (runIndex (testValuation j k) (F (r+h)))))
      atTop (𝓝 (slopeRate j)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases h₀ : 0 ≤ u
    · obtain ⟨t, ht, hw⟩ := subcritical_window_divisor hj hn k h₀ hu
      filter_upwards [hq.eventually (hw B), hwin t ht] with r hr he
      obtain ⟨d, hd', hdiv⟩ := hr
      apply lt_of_not_ge
      intro hl
      obtain ⟨h1,h2⟩ := max_le_iff.mp hl
      have hle : (F r : ℝ) ≤ (F (r+h) : ℝ) := by
        exact_mod_cast he.1
      have hs := hdiv _ ⟨le_rfl, le_trans (by linarith only [hle]) he.2⟩ h1
      exact hd'.not_ge (hbound r d hs (hdiv _ he h2))
    · exact Eventually.of_forall fun r =>
        (lt_of_not_ge h₀).trans_le ((jumpLog_nonneg _).trans (le_max_left _ _))
  · intro u hu
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hq.eventually (jumpLog_upper hv hs hu))
    filter_upwards [eventually_ge_atTop N] with r hr
    exact max_lt (hN r hr) (hN (r+h) (by omega))

/-- An exact decomposition into the H columns of a rectangle of L rows. -/
private theorem sum_stride_rectangle (f : ℕ → ℝ) (m H L : ℕ) :
    ∑ r ∈ Finset.range (L*H), f (m+r) =
      ∑ i ∈ Finset.range H, ∑ r ∈ Finset.range L, f (m+H*r+i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := L), Finset.sum_add_distrib]
    simp only [Nat.mul_comm L H, Nat.add_assoc]

/-- Source: user-provided residue-class argument. Fixed positive multiples
of a single stride suffice. The start can move with the data, so we use the
finitely many offsets `m % H + i < 2*H` and start each column at `m / H`. -/
theorem logJumpError_uniform_stride {j : ℕ} (hj : 4 ≤ j) (k : ℕ)
    {F : ℕ → ℕ} (hF : Tendsto F atTop atTop) {H : ℕ} (hH : 0 < H)
    (hpairs : ∀ h : ℕ, 0 < h → Tendsto (fun r =>
      max (jumpLog (runIndex (testValuation j k) (F r)))
        (jumpLog (runIndex (testValuation j k) (F (r+H*h))))) atTop (nhds (slopeRate j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ,
      ∑ r ∈ Finset.range L, logJumpError j k (F (m+r)) < L * ε := by
  let f := fun r => logJumpError j k (F r)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hcols : ∀ᶠ L : ℕ in atTop, ∀ t : Fin (2*H), ∀ a : ℕ,
      ∑ r ∈ Finset.range L, f (H*(a+r)+t.val) < L * (ε / H) := by
    apply Filter.eventually_all.mpr
    intro t
    have ht : Tendsto (fun r => H*r+t.val) atTop atTop := by
      apply tendsto_atTop.2
      intro N
      filter_upwards [eventually_ge_atTop N] with r hr
      exact hr.trans ((le_mul_of_one_le_left (Nat.zero_le _) hH).trans (Nat.le_add_right _ _))
    refine logJumpError_uniform_along hj k (F := fun r => F (H*r+t.val))
      (hF.comp ht) ?_ (div_pos hε hH')
    intro h hh
    simpa only [Function.comp_def, Nat.mul_add, Nat.add_right_comm _ (H*h) t.val] using
      (hpairs h hh).comp ht
  filter_upwards [hcols] with L hL
  intro m
  change ∑ r ∈ Finset.range L, f (m+r) < _
  have hsub : Finset.range L ⊆ Finset.range (L*H) :=
    Finset.range_mono (le_mul_of_one_le_right (Nat.zero_le L) hH)
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun r _ _ => show 0 ≤ f (m+r) from abs_nonneg _)) ?_
  rw [sum_stride_rectangle]
  calc
    _ < ∑ _i ∈ Finset.range H, (L : ℝ) * (ε / H) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hH⟩ ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hm := Nat.mod_lt m hH
      have h := hL ⟨m%H+i, by omega⟩ (m/H)
      have he (r : ℕ) : H*(m/H+r)+(m%H+i) = m+H*r+i := by
        rw [Nat.mul_add]
        have := Nat.div_add_mod m H
        omega
      simpa only [he] using h
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Deleting observations after inspection preserves convergence at any
fixed positive retained fraction. No individual column density is needed. -/
theorem logJumpError_selected_stride {j : ℕ} (hj : 4 ≤ j) (k : ℕ)
    {F : ℕ → ℕ} (hF : Tendsto F atTop atTop) {H : ℕ} (hH : 0 < H)
    (hpairs : ∀ h : ℕ, 0 < h → Tendsto (fun r =>
      max (jumpLog (runIndex (testValuation j k) (F r)))
        (jumpLog (runIndex (testValuation j k) (F (r+H*h))))) atTop (nhds (slopeRate j)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
      L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (F (m+r)) < S.card * ε := by
  filter_upwards [logJumpError_uniform_stride hj k hF hH hpairs (mul_pos hδ hε)] with L h
  intro m S hs hc
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => show 0 ≤ logJumpError j k (F (m+i)) from abs_nonneg _)) ?_
  exact (h m).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hε.le)

/-- A positive fraction of arbitrarily long parameter intervals has
average normalized log jump at most `1/j` along a fixed sample. -/
def sampleMeanWitness (j k : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ L : ℕ in atTop, ∃ m : ℕ, ∃ S : Finset ℕ,
    S ⊆ Finset.range L ∧ L * δ ≤ (S.card : ℝ) ∧
    ∑ r ∈ S, jumpLog (runIndex (testValuation j k) (F (m+r))) ≤
      S.card * (1 / (j : ℝ))

theorem sampleMeanWitness_rate {j k : ℕ} {F : ℕ → ℕ}
    (h : sampleMeanWitness j k F)
    (herr : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
        L * δ ≤ (S.card : ℝ) →
        ∑ r ∈ S, logJumpError j k (F (m+r)) < S.card * ε) :
    slopeRate j ≤ 1 / (j : ℝ) := by
  obtain ⟨δ,hδ,hf⟩ := h
  by_contra! ht
  obtain ⟨L,⟨m,S,hs,hc,hu⟩,hl⟩ :=
    (hf.and_eventually (herr hδ (sub_pos.mpr ht))).exists
  have hs₀ := hl m S hs hc
  have hlow : ∑ r ∈ S, (slopeRate j -
      jumpLog (runIndex (testValuation j k) (F (m+r)))) ≤
      ∑ r ∈ S, logJumpError j k (F (m+r)) := by
    refine Finset.sum_le_sum fun r _ => ?_
    unfold logJumpError
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlow
  linarith only [hlow, hu, hs₀]

theorem sampleMeanWitness_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    (k : ℕ) {F : ℕ → ℕ} (hF : Tendsto F atTop atTop) :
    sampleMeanWitness j k F := by
  obtain ⟨hv, hs⟩ := testValuation_spec hj k
  have hj' : 0 < j := by omega
  have hr := (slopeRate_le_displacement hj).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hF.eventually
    (jumpLog_upper hv hs (hr.trans_lt (by positivity : (0:ℝ) < 1 / (j:ℝ)))))
  refine ⟨1,one_pos,Eventually.frequently ?_⟩
  refine Eventually.of_forall fun L => ⟨M,Finset.range L,Finset.Subset.refl _,by simp,?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun r _ => (hM (M+r) (by omega)).le

/-- A passing rule giving the slope bound away from the summable
exceptional set has the mass criterion if RH supplies all large slopes. -/
theorem sampleMeanMass_iff_RH {P : ℕ → Prop}
    (rate : ∀ {j : ℕ}, ¬ leaderException j → P j → slopeRate j ≤ 1 / (j : ℝ))
    (pass : RiemannHypothesis → ∀ j : ℕ, 4 ≤ j → P j) :
    (∀ C : ℝ, ∃ J, C < slopeMass P (1 / 2) J) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨u, hu, hu'⟩ := exists_between hd
    have hz : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨A, hA⟩ := eventually_atTop.mp
      ((hz.eventually_lt_const hu).and (slopeRate_tendsto.eventually_const_lt hu'))
    obtain ⟨C, hC⟩ := leaderException_mass
    obtain ⟨J, hJ⟩ := h (slopeMass P (1 / 2) A + C)
    apply hJ.not_ge
    refine le_trans ?_ (add_le_add (le_refl (slopeMass P (1 / 2) A)) (hC J))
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
    obtain ⟨hlo, hhi⟩ := hA j (by omega)
    exact (hlo.trans hhi).not_ge (rate he hw)
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    exact pass h j hj

#print axioms logJumpError_uniform_stride
#print axioms logJumpError_selected_stride
#print axioms sampleMeanMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
