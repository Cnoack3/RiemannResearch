import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.CompanionCountBound
import RiemannResearch.Analysis.VerticalWindowShells
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Poisson overlap of ξ and ξ' at q = 1 / 2

The integral is the original overlap of logarithmic derivatives. For each
ordinate the ratio min(A,B)/A has a radial limit, and the moving Cauchy
averages have a summable majorant. The resulting excess is nonnegative.
The theorem gives a criterion, leaving vanishing for the actual zeros open.
-/
noncomputable section
open Filter MeasureTheory Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.XiOverlap
open CompanionEndpoint CompanionPoisson

/-- Both signs included. K is π times the normalized Poisson kernel. -/
def overlap (h : ℝ) : ℝ :=
  (∫ t : ℝ, K (1 / 2-h) t * min (A h t) (B h t)) / (2 * Real.pi)

def part (f : ℝ → ℝ → ℝ) (h : ℝ) (ρ : NontrivialZero) (t : ℝ) :=
  (zeroMult ρ.val : ℝ) * row f h ρ.val.im t

def average (f : ℝ → ℝ → ℝ) (h : ℝ) :=
  (∫ t : ℝ, K (1 / 2-h) t * A h t * f h t) / (2 * Real.pi)

structure Test (f : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ h, 0 < h → Continuous (f h)
  bounds : ∀ h, 0 < h → ∀ t, 0 ≤ f h t ∧ f h t ≤ 1

variable {f : ℝ → ℝ → ℝ}

private theorem partition (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasSum (fun ρ => part f h ρ t) (K (1 / 2-h) t * A h t * f h t) := by
  have hx : xi (point h t) ≠ 0 := fun e =>
    (right hh t).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
  have ha : HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * K h (t-ρ.val.im)) (A h t) := by
    rw [A,re_logDeriv_xi_eq_tsum hx]
    refine (summable_re_one_div hx).hasSum.congr_fun ?_
    intro ρ
    simp [point,Complex.normSq_apply,RH_implies_on_line rh ρ.property,K,pow_two]
  have hs := (ha.mul_left (K (1 / 2-h) t)).mul_right (f h t)
  refine hs.congr_fun fun ρ => ?_
  unfold part row
  ring

private def major (ρ : NontrivialZero) :=
  (4 * Real.pi) * ((zeroMult ρ.val : ℝ) * W ρ.val.im)

private theorem major_sum (rh : RiemannHypothesis) : Summable major :=
  (full_sum rh (q:=1 / 2) le_rfl).summable.mul_left (4 * Real.pi)

private theorem majorizes (hf : Test f) {h : ℝ} (hh : 0 < h)
    (ha : h < 1 / 2) (ρ : NontrivialZero) :
    Integrable (part f h ρ) ∧ (∫ t, ‖part f h ρ t‖) ≤ major ρ := by
  obtain ⟨hi,hb⟩ := row_bound (f:=f) hh ha (hf.cont h hh)
    (hf.bounds h hh) ρ.val.im
  refine ⟨hi.const_mul _,?_⟩
  simp only [part,norm_mul,Real.norm_eq_abs,Nat.abs_cast,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
    (le_of_eq (by unfold major; ring))

theorem integral_split (rh : RiemannHypothesis) (hf : Test f) {h : ℝ}
    (hh : 0 < h) (ha : h < 1 / 2) :
    average f h = (∑' ρ, ∫ t, part f h ρ t) / (2 * Real.pi) := by
  have hi := majorizes hf hh ha
  have hs : Summable (fun ρ => ∫ t, ‖part f h ρ t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun ρ => (hi ρ).2) (major_sum rh)
  have he := hasSum_integral_of_summable_integral_norm (F:=part f h) (fun ρ => (hi ρ).1) hs
  unfold average
  rw [he.tsum_eq]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    (partition (f:=f) rh hh t).tsum_eq.symm)

private theorem part_limit (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    Tendsto (fun h => ∫ t, part fraction h ρ t) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * miss (1 / 2) ρ)) := by
  have hl := row_limit (f:=fraction) (fun _ hh => fraction_continuous rh hh)
    (fun _ hh => fraction_bounds rh hh) ρ.val.im _ (fraction_profile rh ρ)
  have hm : 0 < (zeroMult ρ.val:ℝ) := lt_of_lt_of_le zero_lt_one (mult_ge_one ρ)
  have he : (zeroMult ρ.val:ℝ) * (2 * Real.pi * W ρ.val.im *
      (((zeroMult ρ.val:ℝ)-1)/(zeroMult ρ.val:ℝ))) = 2 * Real.pi * miss (1 / 2) ρ := by
    change _ = 2 * Real.pi * (((zeroMult ρ.val:ℝ)-1) * W ρ.val.im)
    field_simp
  have hm' := hl.const_mul (zeroMult ρ.val:ℝ)
  rw [he] at hm'
  simpa only [part,integral_const_mul] using hm'

theorem average_limit (rh : RiemannHypothesis) (hf : Test f)
    (g : NontrivialZero → ℝ) (d : ℝ) (hs : HasSum g (2 * Real.pi * d))
    (hl : ∀ ρ, Tendsto (fun h => ∫ t, part f h ρ t) (𝓝[>] 0) (𝓝 (g ρ))) :
    Tendsto (average f) (𝓝[>] 0) (𝓝 d) := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 / 2 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)
  have ht := tendsto_tsum_of_dominated_convergence
    (f:=fun h ρ => ∫ t, part f h ρ t) (g:=g)
    (major_sum rh) hl (by
      filter_upwards [he] with h hh
      intro ρ
      exact (norm_integral_le_integral_norm _).trans (majorizes hf hh.1 hh.2 ρ).2)
  rw [hs.tsum_eq] at ht
  have hd := ht.div_const (2 * Real.pi)
  rw [mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)] at hd
  apply hd.congr'
  filter_upwards [he] with h hh
  exact (integral_split rh hf hh.1 hh.2).symm

/-- Exact half-scale overlap of the actual two logarithmic derivatives. -/
theorem overlap_limit (rh : RiemannHypothesis) :
    Tendsto overlap (𝓝[>] 0) (𝓝 (deficit / 4)) := by
  have hf : Test fraction :=
    ⟨fun _ hh => fraction_continuous rh hh, fun _ hh => fraction_bounds rh hh⟩
  have hs := (miss_sum rh (q:=1 / 2) le_rfl).mul_left (2 * Real.pi)
  rw [endpoint rh] at hs
  apply (average_limit rh hf _ _ hs (part_limit rh)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  unfold average overlap
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold fraction
  field_simp [(A_pos rh (show 0 < h from hh) t).ne']

/-- Replacing the pointwise minimum by any subcritical cap kills its
entire limiting mass, even when the cap tends to infinity. -/
def capped (c : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∫ t : ℝ, K (1 / 2-h) t * min (min (A h t) (B h t)) (c h)) / (2 * Real.pi)

theorem capped_vanishes (rh : RiemannHypothesis) (c : ℝ → ℝ)
    (hc : ∀ h, 0 < h → 0 ≤ c h)
    (hl : Tendsto (fun h => h * c h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (capped c) (𝓝[>] 0) (𝓝 0) := by
  let f := fun h t => min (fraction h t) (c h / A h t)
  have hf : Test f := by
    constructor
    · intro h hh
      exact (fraction_continuous rh hh).min
        (continuous_const.div (A_continuous rh hh) (fun t => (A_pos rh hh t).ne'))
    · intro h hh t
      have hv := fraction_bounds rh hh t
      exact ⟨le_min hv.1 (div_nonneg (hc h hh) (A_pos rh hh t).le),
        (min_le_left _ _).trans hv.2⟩
  have hrow (ρ : NontrivialZero) :
      Tendsto (fun h => ∫ t, part f h ρ t) (𝓝[>] 0) (𝓝 0) := by
    have hu (u : ℝ) : Tendsto (fun h => f h (ρ.val.im+h*u)) (𝓝[>] 0) (𝓝 0) := by
      have hm : 0 < (zeroMult ρ.val:ℝ) :=
        lt_of_lt_of_le zero_lt_one (mult_ge_one ρ)
      have ha := A_profile rh ρ u
      have hd := hl.div ha (div_pos hm (by positivity)).ne'
      rw [zero_div] at hd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact (hf.bounds h hh _).1
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Pi.div_apply]
        rw [mul_div_mul_left _ _ (ne_of_gt (show 0 < h from hh))]
        exact min_le_right _ _
    have hr := row_limit (f:=f) hf.cont hf.bounds ρ.val.im 0 hu
    simpa only [part,integral_const_mul,mul_zero] using hr.const_mul (zeroMult ρ.val:ℝ)
  have hs : HasSum (fun _ : NontrivialZero => (0:ℝ)) (2 * Real.pi * 0) := by
    rw [mul_zero]; exact hasSum_zero
  apply (average_limit rh hf _ 0 hs hrow).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  unfold average capped
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have hp := A_pos rh (show 0 < h from hh) t
  dsimp only [f,fraction]
  rw [mul_assoc, mul_min_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne']

/-- RH alone, using the first two certified ordinates. -/
theorem half_upper (rh : RiemannHypothesis) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, overlap h <
      ActualZeroReciprocalConstant.reciprocalConstant / 4 - 43444975 / 12611068517 := by
  refine (overlap_limit rh).eventually (gt_mem_nhds ?_)
  unfold deficit
  linarith only [log_lower rh]

theorem vanishing_iff (rh : RiemannHypothesis) :
    Tendsto overlap (𝓝[>] 0) (𝓝 0) ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← deficit_zero_iff]
  constructor
  · intro ht
    linarith only [tendsto_nhds_unique (overlap_limit rh) ht]
  · intro hz
    simpa [hz] using overlap_limit rh

/-- A strict upper bound, using the same two explicit external inputs as
CompanionCountBound. Neither input entails simplicity in the infinite tail. -/
theorem eventually_small (rh : RiemannHypothesis)
    (pt : VerticalWindows.PlattTrudgianInput) (bw : BellottiWongInput) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, overlap h < 689423 / 10^18 := by
  obtain ⟨ha,hb,hc⟩ := tail_bounds
  exact (overlap_limit rh).eventually (gt_mem_nhds
    (by linarith only [deficit_of_counts rh pt bw,ha,hb,hc]))

/-- info: 'RiemannResearch.Analysis.XiOverlap.overlap_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overlap_limit

/-- info: 'RiemannResearch.Analysis.XiOverlap.capped_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_vanishes

/-- info: 'RiemannResearch.Analysis.XiOverlap.vanishing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vanishing_iff

/-- info: 'RiemannResearch.Analysis.XiOverlap.half_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_upper

/-- info: 'RiemannResearch.Analysis.XiOverlap.eventually_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_small

end RiemannResearch.Analysis.XiOverlap
