import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Upward prime jumps sampled along quadratics

A common divisor of two odd parts at a fixed parameter lag divides an
explicit constant. The parameter lag stays fixed while the distance
between the actual observations tends to infinity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def quadIndex (a b c r : ℕ) : ℕ := a * r ^ 2 + b * r + c

theorem quadIndex_tendsto {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Tendsto (quadIndex a b c) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  have h : r ^ 2 ≤ a * r ^ 2 := le_mul_of_one_le_left (Nat.zero_le _) ha
  have hh : r ≤ r ^ 2 := by simpa [sq] using (le_mul_of_one_le_left (Nat.zero_le r) (show 1 ≤ r by omega))
  unfold quadIndex
  omega

/-- Eliminate the linear difference of the two quadratic values. -/
theorem quad_odd_dvd {a b c h r d : ℕ}
    (h₁ : d ∣ 2 * quadIndex a b c r + 1)
    (h₂ : d ∣ 2 * quadIndex a b c (r+h) + 1) :
    d ∣ 2*h*((a*h)^2 + 2*a*(2*c+1)) - 2*h*b^2 := by
  let x := 2*a*r + b + a*h
  have hl : d ∣ 2*h*x := by
    have he : 2 * quadIndex a b c (r+h) + 1 =
        2 * quadIndex a b c r + 1 + 2*h*x := by unfold quadIndex x; ring
    rw [he] at h₂
    have ht := Nat.dvd_sub h₂ h₁
    rw [Nat.add_sub_cancel_left] at ht
    exact ht
  have ht : d ∣ 2*h*(2*a*(2 * quadIndex a b c r + 1)) + 2*a*h*(2*h*x) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ _) _)
      (dvd_mul_of_dvd_right hl _)
  have he : 2*h*(2*a*(2 * quadIndex a b c r + 1)) + 2*a*h*(2*h*x) + 2*h*b^2 =
      2*h*x*x + 2*h*((a*h)^2 + 2*a*(2*c+1)) := by unfold quadIndex x; ring
  have hs := Nat.dvd_sub ht (dvd_mul_of_dvd_left hl x)
  convert hs using 1
  omega

private theorem quad_window {a b c : ℕ} (ha : 0 < a) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ r : ℕ in atTop, inJumpWindow t (quadIndex a b c r) (quadIndex a b c (r+h)) := by
  have hq := quadIndex_tendsto ha b c
  filter_upwards [eventually_ge_atTop h, hq.eventually (eventually_ge_atTop 2),
    hq.eventually (odd_index_le_exp (half_pos ht))] with r hr h₂ he
  have hle : quadIndex a b c r ≤ quadIndex a b c (r+h) := by
    unfold quadIndex
    gcongr <;> omega
  have hub : quadIndex a b c (r+h) ≤ 4 * quadIndex a b c r := by
    calc
      _ ≤ quadIndex a b c (2*r) := by unfold quadIndex; gcongr <;> omega
      _ ≤ _ := by unfold quadIndex; nlinarith
  refine ⟨hle, ?_⟩
  let N := quadIndex a b c r
  have hl : (2 : ℝ) ≤ N := by exact_mod_cast h₂
  have hu : (quadIndex a b c (r+h) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hub
  change 2 * (quadIndex a b c (r+h) : ℝ) + 1 ≤ Real.exp (t * (N : ℝ))
  rw [show t * (N : ℝ) = t/2*N + t/2*N by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_pos _).le)
  change _ ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)
  nlinarith only [hu, hl]

theorem quad_pair_limit {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {a b c h : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hd : b^2 < (a*h)^2 + 2*a*(2*c+1)) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) (quadIndex a b c r)))
      (jumpLog (runIndex (testValuation j k) (quadIndex a b c (r+h)))))
      atTop (𝓝 (slopeRate j)) := by
  have hq := quadIndex_tendsto ha b c
  apply tendsto_order.mpr
  constructor
  · intro u hu
    by_cases h₀ : 0 ≤ u
    · obtain ⟨t, ht, hw⟩ := subcritical_window_divisor hj hn k h₀ hu
      let B := 2*h*((a*h)^2 + 2*a*(2*c+1)) - 2*h*b^2
      have hb : 0 < B := Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hd (by positivity))
      filter_upwards [hq.eventually (hw B), quad_window (b := b) (c := c) ha h ht] with r hr he
      obtain ⟨d, hd', hdiv⟩ := hr
      apply lt_of_not_ge
      intro hl
      obtain ⟨h1,h2⟩ := max_le_iff.mp hl
      have hle : (quadIndex a b c r : ℝ) ≤ (quadIndex a b c (r+h) : ℝ) := by
        exact_mod_cast he.1
      have hs := hdiv _ ⟨le_rfl, le_trans (by linarith only [hle]) he.2⟩ h1
      exact hd'.not_ge (Nat.le_of_dvd hb (quad_odd_dvd hs (hdiv _ he h2)))
    · exact Eventually.of_forall fun r =>
        (lt_of_not_ge h₀).trans_le ((jumpLog_nonneg _).trans (le_max_left _ _))
  · intro u hu
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hq.eventually (jumpLog_upper hv hs hu))
    filter_upwards [eventually_ge_atTop N] with r hr
    exact max_lt (hN r hr) (hN (r+h) (by omega))

/-- Uniform in the start and in observations retained after seeing the data. -/
theorem quad_selected_error {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {a b c : ℕ} (ha : 0 < a) (hd : b^2 < a^2 + 2*a*(2*c+1))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
      L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (quadIndex a b c (m+r)) < S.card * ε := by
  have hp (h : ℕ) (hh : 0 < h) : b^2 < (a*h)^2 + 2*a*(2*c+1) := by
    have hm : a ≤ a*h := le_mul_of_one_le_right (Nat.zero_le _) hh
    exact hd.trans_le (Nat.add_le_add_right (Nat.pow_le_pow_left hm 2) _)
  filter_upwards [logJumpError_uniform_along hj k (quadIndex_tendsto ha b c)
    (fun h hh => quad_pair_limit hj hn k ha hh (hp h hh)) (mul_pos hδ hε)] with L h
  intro m S hs hc
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => show 0 ≤ logJumpError j k (quadIndex a b c (m+i)) from abs_nonneg _)) ?_
  exact (h m).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hε.le)

/-- One quadratic and one progression per slope. Only a positive
fraction of a long block of parameters needs to be retained. -/
def quadMeanPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k a b c : ℕ, 0 < a ∧ b^2 < a^2 + 2*a*(2*c+1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ L : ℕ in atTop, ∃ m : ℕ, ∃ S : Finset ℕ,
      S ⊆ Finset.range L ∧ L * δ ≤ (S.card : ℝ) ∧
      ∑ r ∈ S, jumpLog (runIndex (testValuation j k) (quadIndex a b c (m+r))) ≤
        S.card * (1 / (j : ℝ))

theorem quadMeanPass_rate {j : ℕ} (hn : ¬ leaderException j) (h : quadMeanPass j) :
    slopeRate j ≤ 1 / (j : ℝ) := by
  obtain ⟨hj,k,a,b,c,ha,hd,δ,hδ,hf⟩ := h
  by_contra! ht
  obtain ⟨L,⟨m,S,hs,hc,hu⟩,hl⟩ :=
    (hf.and_eventually (quad_selected_error hj hn k ha hd hδ (sub_pos.mpr ht))).exists
  have herr := hl m S hs hc
  have hlow : ∑ r ∈ S, (slopeRate j -
      jumpLog (runIndex (testValuation j k) (quadIndex a b c (m+r)))) ≤
      ∑ r ∈ S, logJumpError j k (quadIndex a b c (m+r)) := by
    refine Finset.sum_le_sum fun r _ => ?_
    unfold logJumpError
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlow
  linarith only [hlow, hu, herr]

theorem quadMeanMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass quadMeanPass (1 / 2) J) ↔
      RiemannHypothesis := by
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
    obtain ⟨J, hJ⟩ := h (slopeMass quadMeanPass (1 / 2) A + C)
    apply hJ.not_ge
    refine le_trans ?_ (add_le_add (le_refl (slopeMass quadMeanPass (1 / 2) A)) (hC J))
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
    exact (hlo.trans hhi).not_ge (quadMeanPass_rate he hw)
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    obtain ⟨hv, hs⟩ := testValuation_spec hj 0
    have hj' : 0 < j := by omega
    have hr := (slopeRate_le_displacement hj).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h)
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((quadIndex_tendsto (by decide : 0 < 1) 0 0).eventually
      (jumpLog_upper hv hs (hr.trans_lt (by positivity : (0:ℝ) < 1 / (j:ℝ)))))
    refine ⟨hj,0,1,0,0,by decide,by decide,1,one_pos,Eventually.frequently ?_⟩
    refine Eventually.of_forall fun L => ⟨M,Finset.range L,Finset.Subset.refl _,by simp,?_⟩
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r _ => (hM (M+r) (by omega)).le

#print axioms quad_pair_limit
#print axioms quad_selected_error
#print axioms quadMeanMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
