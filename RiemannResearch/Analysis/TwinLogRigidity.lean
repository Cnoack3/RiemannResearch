import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinLogOrdinate
import RiemannResearch.Analysis.TwinLogSeparation
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rigidity at the paired Mellin frequencies

This proves uniqueness for real analytic functions on the entire real
axis, including real and imaginary parts of entire transforms. For
finitely many twin starts a nonzero polynomial witnesses failure.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinLogFilter
open CalibratedTwins

def freq (n : ℕ) : ℝ := Real.log (1+2/(n:ℝ))

def Rigid : Prop := ∀ F : ℝ → ℝ, AnalyticOnNhd ℝ F Set.univ →
    (∀ p : ℕ, p.Prime → (p+2).Prime → F (freq p) = 0) → ∀ x, F x = 0

theorem freq_limit : Tendsto freq atTop (𝓝[≠] 0) := by
  have h : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he := (tendsto_const_nhds (x := (1:ℝ))).add h
    unfold freq
    simpa only [add_zero, Real.log_one] using he.log (by norm_num)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (Real.log_pos (show 1 < 1+2/(n:ℝ) by
      have hh : (0:ℝ) < 2/n := by positivity
      linarith)).ne'

theorem rigid_iff : Rigid ↔ Twins := by
  constructor
  · intro hr N
    by_contra h
    let F := fun x : ℝ => ∏ n ∈ range (N+1), (x - freq n)
    have ha : AnalyticOnNhd ℝ F Set.univ :=
      (range (N+1)).analyticOnNhd_fun_prod (f := fun n x => x - freq n)
        (fun _ _ => fun _ _ => analyticAt_id.sub analyticAt_const)
    have hz (p : ℕ) (hp : p.Prime) (hq : (p+2).Prime) : F (freq p) = 0 := by
      have hle : p ≤ N := le_of_not_gt (fun hg => h ⟨p,hg,hp,hq⟩)
      exact prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hle)) (sub_self _)
    have hn : F (-1) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro n _
      have hn : 0 ≤ freq n := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      linarith
    exact hn (hr F ha hz (-1))
  · intro h F ha hz x
    have hf : ∃ᶠ z in 𝓝[≠] (0:ℝ), F z = 0 := by
      intro he
      obtain ⟨N,hN⟩ := eventually_atTop.mp (freq_limit.eventually he)
      obtain ⟨p,hp,hq,hr⟩ := h N
      exact hN p hp.le (hz p hq hr)
    exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) hf (Set.mem_univ x)

/-- Even annihilating whole nonempty blocks with positive coefficients
forces a real analytic transform to vanish. No growth rate is needed. -/
theorem block_unique {F : ℝ → ℝ} (ha : AnalyticOnNhd ℝ F Set.univ)
    (w : ℝ → ℕ → ℝ) (hw : ∀ X, ∀ p ∈ hits X, 0 < w X p)
    (h : ∃ᶠ X in atTop, (hits X).Nonempty ∧
      ∑ p ∈ hits X, w X p * F (freq p) = 0) (x : ℝ) : F x = 0 := by
  by_contra hx
  have hne : ¬∀ᶠ z in 𝓝 (0:ℝ), F z = 0 := by
    intro he
    exact hx (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) he (Set.mem_univ x))
  obtain ⟨n,g,hg,h0,he⟩ :=
    (ha 0 (Set.mem_univ _)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have ht : Tendsto freq atTop (𝓝 0) := freq_limit.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ z in 𝓝 (0:ℝ), 0 < g z * g 0 :=
    (hg.continuousAt.mul_const (g 0)).eventually (lt_mem_nhds (mul_self_pos.mpr h0))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (he.and hp))
  obtain ⟨X,⟨hne',hs⟩,h16,hX⟩ := (h.and_eventually
    ((eventually_ge_atTop (16:ℝ)).and (eventually_ge_atTop (N:ℝ)))).exists
  have hpos : 0 < ∑ p ∈ hits X, w X p * F (freq p) * g 0 := by
    refine sum_pos ?_ hne'
    intro p hmem
    obtain ⟨hl,_,hpr,_⟩ := (mem_hits h16).mp hmem
    obtain ⟨he',hp'⟩ := hN p (by exact_mod_cast (hX.trans_lt hl).le)
    have hf : 0 < freq p := by
      have hpp := hpr.pos
      exact Real.log_pos (lt_add_of_pos_right _ (by positivity))
    rw [he', sub_zero, smul_eq_mul, mul_assoc, mul_assoc]
    exact mul_pos (hw X p hmem) (mul_pos (pow_pos hf _) hp')
  rw [← sum_mul, hs, zero_mul] at hpos
  exact lt_irrefl _ hpos

theorem rigidity_iff_limsup : Rigid ↔ ((1/2 : ℝ) : EReal) < upper J :=
  rigid_iff.trans limsup_iff.symm

end RiemannResearch.Analysis.TwinLogFilter

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinLogFilter.weight_neg,
      ``RiemannResearch.Analysis.TwinLogFilter.weight_bd,
      ``RiemannResearch.Analysis.TwinLogFilter.weight_integrable,
      ``RiemannResearch.Analysis.TwinLogFilter.weight_tail,
      ``RiemannResearch.Analysis.TwinLogFilter.box_int,
      ``RiemannResearch.Analysis.TwinLogFilter.box_fourier,
      ``RiemannResearch.Analysis.TwinLogFilter.smooth_int,
      ``RiemannResearch.Analysis.TwinLogFilter.smooth_fourier,
      ``RiemannResearch.Analysis.TwinLogFilter.smooth_constant,
      ``RiemannResearch.Analysis.TwinLogFilter.probe_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.degree_bounds,
      ``RiemannResearch.Analysis.TwinLogFilter.mem_primes,
      ``RiemannResearch.Analysis.TwinLogFilter.mem_hits,
      ``RiemannResearch.Analysis.TwinLogFilter.card_bound,
      ``RiemannResearch.Analysis.TwinLogFilter.separate,
      ``RiemannResearch.Analysis.TwinLogFilter.probe_pair,
      ``RiemannResearch.Analysis.TwinLogFilter.exact_sum,
      ``RiemannResearch.Analysis.TwinLogFilter.energy_expand,
      ``RiemannResearch.Analysis.TwinLogFilter.energy_abs,
      ``RiemannResearch.Analysis.TwinLogFilter.full,
      ``RiemannResearch.Analysis.TwinLogFilter.truncation,
      ``RiemannResearch.Analysis.TwinLogFilter.margin,
      ``RiemannResearch.Analysis.TwinLogFilter.crossing,
      ``RiemannResearch.Analysis.TwinLogFilter.pick,
      ``RiemannResearch.Analysis.TwinLogFilter.picked_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.fixed_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.lineReading_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.moving_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.often_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.limsup_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.threshold_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.positive_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.profile_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.ordinate_budget_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.ordinate_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.freq_limit,
      ``RiemannResearch.Analysis.TwinLogFilter.rigid_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.block_unique,
      ``RiemannResearch.Analysis.TwinLogFilter.rigidity_iff_limsup] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected axiom for {decl}: {ax}"
