import RiemannResearch.Analysis.RunOddApprox
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Single small jumps in subexponential windows

An isolated leader gives exponential phase accuracy at a subcritical
jump. One such observation in every sufficiently late window, for
every exponential window rate, forces an exact odd resonance.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- One witness at or after each large start. Its choice can depend on c. -/
def windowHits (P : ℕ → Prop) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, N ≤ r ∧
    2 * (r : ℝ) + 1 ≤ Real.exp (c*N) ∧ P r

private theorem isolate {j : ℕ} {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z)
    {u : ℝ} (hp : u < rate j z) :
    ∃ b : ℝ, u < b ∧ b < rate j z ∧ ∀ w ∈ (modes j).erase z, rate j w < b := by
  classical
  let S := (modes j).erase z
  by_cases h : S.Nonempty
  · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S (rate j) h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hw
    have ht := lt_of_le_of_ne (hz.2.1 w hm) (fun he => hne (hu hm he))
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hp ht)
    exact ⟨b,(max_lt_iff.mp hb).1,hb',fun y hy =>
      (hmax y hy).trans_lt (max_lt_iff.mp hb).2⟩
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  exact ⟨b,hb,hb',fun w hw => (h ⟨w,hw⟩).elim⟩

private theorem isolate_limit {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {z : ℂ} (hz : z ∈ modes j)
    {b : ℝ} (hb : 0 < b) (hm : ∀ w ∈ (modes j).erase z, rate j w < b) :
    Tendsto (fun r =>
      let t := runCenter (runIndex v r)
      Real.exp (-(t*b)) * riseAt v r + Real.exp (t*(rate j z-b)) * wave j t z)
      atTop (𝓝 0) := by
  classical
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const hb)).mul (rise_trace_limit hv hs)
  rw [zero_mul] at he
  have hlim := tendsto_finsetSum ((modes j).erase z) (fun w hw => mode_decay j w (hm w hw))
  simp only [Finset.sum_const_zero] at hlim
  have h := he.sub (hlim.comp ht)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with r
  simp only [Function.comp_apply, mul_add, runTrace_scaled,
    ← Finset.add_sum_erase _ _ hz, add_sub_cancel_right, add_assoc]
  <;> ring

theorem small_jump_phase {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z)
    {u : ℝ} (hu₀ : 0 ≤ u) (hp : u < rate j z) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop, jumpLog (runIndex v r) ≤ u →
      |Real.cos (((r : ℝ) + 1/2) * (stride v * freq j z))| *
        Real.exp (c * (2 * (r : ℝ) + 1)) < 1/4 := by
  obtain ⟨b,hb,hb',hm⟩ := isolate hz hu hp
  have hc := sub_pos.mpr hb'
  refine ⟨rate j z - b, hc, ?_⟩
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  have hlim := (isolate_limit hv hs hz.1 (hu₀.trans_lt hb) hm).abs
  rw [abs_zero] at hlim
  have hd := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const (sub_pos.mpr hb))).mul_const 2
  rw [zero_mul] at hd
  have hε : (0 : ℝ) < 1/8 := by norm_num
  filter_upwards [hlim.eventually_lt_const hε, hd.eventually_lt_const hε,
    ht.eventually (eventually_gt_atTop (0 : ℝ)), eventually_odd_difference hv]
    with r hr hd' hn ho
  intro h
  let n := runIndex v r
  let t := runCenter n
  change 0 < t at hn
  change Real.exp (-(t * (b-u))) * 2 < 1/8 at hd'
  change |Real.exp (-(t*b)) * riseAt v r +
    Real.exp (t*(rate j z-b)) * wave j t z| < 1/8 at hr
  change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at ho
  have hm' := incident_le_exp_of_jumpLog_le hn h
  have hb₀ : |riseAt v r| ≤ Real.exp (t*u) * 2 := by
    change |sampled runReading (n+1) - sampled runReading n| ≤ _
    have h1 := Real.one_le_exp_iff.mpr (mul_nonneg hn.le hu₀)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ho).1,hm'.1,hm'.2]
  have hs' : |Real.exp (-(t*b)) * riseAt v r| < 1/8 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hb₀ (Real.exp_pos _).le).trans_lt ?_
    rw [← mul_assoc, ← Real.exp_add, show -(t*b) + t*u = -(t*(b-u)) by ring]
    exact hd'
  have hw : |Real.exp (t*(rate j z-b)) * wave j t z| < 1/4 := by
    rw [abs_lt] at hs' hr ⊢
    constructor <;> linarith
  have hmult : (1 : ℝ) ≤ (zeroMult z : ℝ) := by exact_mod_cast multiplicity_pos hz.1
  rw [abs_mul,abs_of_pos (Real.exp_pos _),wave,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (zeroMult z : ℝ))] at hw
  have ht' : t * freq j z = ((r : ℝ) + 1/2) * (stride v * freq j z) := by
    unfold t n
    rw [runCenter_on]
    ring
  rw [ht'] at hw
  have hlow : 2 * (r : ℝ) + 1 ≤ t := by
    refine le_trans ?_ (le_runCenter n)
    exact_mod_cast runIndex_lower v r
  rw [mul_comm]
  refine lt_of_le_of_lt (mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le) hw
  · rw [mul_comm t]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlow hc.le)
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

/-- An isolated dominant frequency must be odd-rational if a subcritical
jump is observed at least once in every sufficiently late window. -/
theorem windowHits.resonance {j d k : ℕ} (hj : 4 ≤ j) (hjd : j < d)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader d z)
    {u : ℝ} (h₀ : 0 ≤ u) (hp : u < slopeRate j)
    (hw : windowHits (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u)) :
    oddResonance j z := by
  have hu := fun {w} (hm : w ∈ modes j) (he : rate j w = rate j z) =>
    first_unique (by omega) hjd hz hz' hm he
  have hp' : u < rate j z := by
    by_contra! hn
    exact hp.not_ge (slopeRate_le h₀ fun w hm => (hz.2.1 w hm).trans hn)
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨c,hc,hc'⟩ := small_jump_phase hv hs hz hu h₀ hp'
  let v := testValuation j k
  let x := stride v * freq j z / Real.pi
  have hrat : ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ) := by
    apply odd_ratio_of_windows hc
    obtain ⟨A,hA⟩ := eventually_atTop.mp hc'
    filter_upwards [hw c hc,eventually_ge_atTop A] with N hN ha
    obtain ⟨r,hr,hq,hl⟩ := hN
    have he := hA r (ha.trans hr) hl
    obtain ⟨m,hm,hm'⟩ := odd_approx_cos ((2*(r : ℝ)+1)*x)
    have hid : (2*(r : ℝ)+1)*x*Real.pi/2 =
        ((r : ℝ)+1/2)*(stride v * freq j z) := by
      unfold x
      field_simp
      <;> ring
    rw [hid] at hm'
    refine ⟨2 * (r : ℤ) + 1, m, ⟨(r : ℤ),rfl⟩, hm, ?_, ?_, ?_⟩
    · push_cast
      linarith [show (N : ℝ) ≤ r by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r]
    · push_cast
      exact hq
    · push_cast
      have hn : (N : ℝ) + 1 ≤ 2*(r : ℝ)+1 := by
        linarith [show (N : ℝ) ≤ r by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r]
      exact (mul_le_mul hm' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hc.le))
        (Real.exp_pos _).le (abs_nonneg _)).trans_lt he
  obtain ⟨q,m,hq,hm,he⟩ := hrat
  refine ⟨k,q,m,hq,hm,?_⟩
  have ha : z.im / Real.pi + (z.im * z.re / (2 * Real.pi)) / (j : ℝ) =
      freq j z / Real.pi := by
    have hj' : 0 < j := by omega
    unfold freq
    field_simp
    <;> ring
  rw [ha, ← mul_div_assoc]
  exact he

#print axioms small_jump_phase
#print axioms windowHits.resonance
end RiemannResearch.Analysis.PrimeRuns
