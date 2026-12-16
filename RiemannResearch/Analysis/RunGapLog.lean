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
# Two upward-jump observations with an arbitrary fixed gap

If both observations are exponentially small relative to the unique
leading mode, the phase step times the gap must be a multiple of π.
Then the absolute cosine is periodic, so it must vanish exactly at
some odd half-step. This allows odd denominators in the alias relation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

theorem cos_pair_floor (θ : ℝ) {h : ℕ} (hh : 0 < h)
    (hn : ∀ r : ℕ, Real.cos (((r : ℝ) + 1/2) * θ) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ |Real.cos (((r : ℝ) + 1/2) * θ)| +
      |Real.cos ((((r+h : ℕ) : ℝ) + 1/2) * θ)| := by
  let f (r : ℕ) := |Real.cos (((r : ℝ) + 1/2) * θ)|
  by_cases hs : Real.sin (h * θ) = 0
  · have hc : |Real.cos (h * θ)| = 1 := by
      have ht := Real.sin_sq_add_cos_sq (h * θ)
      rw [hs] at ht
      nlinarith [sq_abs (Real.cos (h * θ)), abs_nonneg (Real.cos (h * θ))]
    have hper (r : ℕ) : f (r+h) = f r := by
      unfold f
      rw [Nat.cast_add, show ((r : ℝ) + h + 1/2) * θ =
        ((r : ℝ) + 1/2) * θ + h * θ by ring, Real.cos_add, hs, mul_zero, sub_zero,
        abs_mul, hc, mul_one]
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.range h) f
      ⟨0, Finset.mem_range.mpr hh⟩
    have hl (r : ℕ) : f m ≤ f r := by
      induction r using Nat.strong_induction_on with
      | h r ih =>
        by_cases hr : r < h
        · exact hm r (Finset.mem_range.mpr hr)
        have he := hper (r-h)
        rw [Nat.sub_add_cancel (le_of_not_gt hr)] at he
        exact (ih (r-h) (by omega)).trans_eq he.symm
    exact ⟨f m, abs_pos.mpr (hn m), fun r => (hl r).trans (le_add_of_nonneg_right
      (abs_nonneg _))⟩
  refine ⟨_, abs_pos.mpr hs, ?_⟩
  intro r
  let x := ((r : ℝ) + 1/2) * θ
  let y := (((r+h : ℕ) : ℝ) + 1/2) * θ
  have he : (h : ℝ) * θ = y - x := by unfold x y; push_cast; ring
  change |Real.sin (h * θ)| ≤ |Real.cos x| + |Real.cos y|
  rw [he, Real.sin_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- A common exceptional set, allowing every positive fixed separation. -/
def gapMiss (j : ℕ) : Prop :=
  ∃ k h : ℕ, 0 < h ∧ ∃ u : ℝ, 0 ≤ u ∧ u < slopeRate j ∧
    ∃ᶠ r : ℕ in atTop, jumpLog (runIndex (testValuation j k) r) ≤ u ∧
      jumpLog (runIndex (testValuation j k) (r+h)) ≤ u

/-- The step frequency is an odd integer divided by an odd integer. -/
def oddResonance (j : ℕ) (z : ℂ) : Prop :=
  ∃ k : ℕ, ∃ n m : ℤ, Odd n ∧ Odd m ∧
    stride (testValuation j k) * (z.im / Real.pi +
      (z.im * z.re / (2 * Real.pi)) / (j : ℝ)) * n = (m : ℝ)

/-- A missed jump at a subleading exponent forces a small leading wave,
regardless of the number or multiplicities of the maximizers. -/
theorem leadingWave_small_of_jumpLog_le {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {d : ℝ} (hmx : ∀ w ∈ modes j, rate j w ≤ d)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, jumpLog (runIndex v r) ≤ b →
      |leadingWave j d (runCenter (runIndex v r))| < ε := by
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  have hlim := (rise_leaders hv hs (hb.trans hp.le) hmx).abs
  rw [abs_zero] at hlim
  have hd := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const (sub_pos.mpr hp))).mul_const 2
  rw [zero_mul] at hd
  have hε := half_pos he
  filter_upwards [hlim.eventually_lt_const hε, hd.eventually_lt_const hε,
    ht.eventually (eventually_gt_atTop (0 : ℝ)), eventually_odd_difference hv]
    with r hr hd' hn ho
  intro h
  let n := runIndex v r
  let t := runCenter n
  change 0 < t at hn
  change Real.exp (-(t * (d - b))) * 2 < ε / 2 at hd'
  change |Real.exp (-(t * d)) * riseAt v r + leadingWave j (d) t| < ε/2 at hr
  change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at ho
  have hm := incident_le_exp_of_jumpLog_le hn h
  have hb' : |riseAt v r| ≤ Real.exp (t*b) * 2 := by
    change |sampled runReading (n+1) - sampled runReading n| ≤ _
    have h1 := Real.one_le_exp_iff.mpr (mul_nonneg hn.le hb)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ho).1,hm.1,hm.2]
  have hs' : |Real.exp (-(t * d)) * riseAt v r| < ε/2 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans_lt ?_
    rw [← mul_assoc, ← Real.exp_add, show -(t * d) + t*b =
      -(t * (d - b)) by ring]
    exact hd'
  rw [abs_lt] at hs' hr ⊢
  constructor <;> linarith

private theorem cos_small {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < rate j z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, jumpLog (runIndex v r) ≤ b →
      |Real.cos (((r : ℝ) + 1/2) * (stride v * freq j z))| < ε := by
  have hlead : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu h.1 h.2, by rintro rfl; exact ⟨hz.1,rfl⟩⟩
  filter_upwards [leadingWave_small_of_jumpLog_le hv hs hz.2.1 hb hp he] with r hr
  intro h
  have hw := hr h
  rw [leadingWave, hlead, Finset.sum_singleton] at hw
  let n := runIndex v r
  let t := runCenter n
  have hm' : (1 : ℝ) ≤ (zeroMult z : ℝ) := by exact_mod_cast multiplicity_pos hz.1
  rw [wave, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (zeroMult z : ℝ))] at hw
  have ht' : t * freq j z = ((r : ℝ) + 1/2) * (stride v * freq j z) := by
    unfold t n
    rw [runCenter_on]
    ring
  rw [ht'] at hw
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤
    2 * (zeroMult z : ℝ))) hw

/-- If a leader recurs later, a fixed-gap miss forces exact resonance. -/
theorem gapMiss.resonance {j d : ℕ} (hj : 4 ≤ j) (hjd : j < d)
    {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader d z)
    (hm : gapMiss j) : oddResonance j z := by
  obtain ⟨k,h,hh,b,hb,hp,hf⟩ := hm
  have hu := fun {w} (hw : w ∈ modes j) (he : rate j w = rate j z) =>
    first_unique (by omega) hjd hz hz' hw he
  have hp' : b < rate j z := by
    by_contra! hn
    exact hp.not_ge (slopeRate_le hb fun w hw => (hz.2.1 w hw).trans hn)
  let v := testValuation j k
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨r,hr⟩ : ∃ r : ℕ, Real.cos (((r : ℝ) + 1/2) * (stride v * freq j z)) = 0 := by
    by_contra! hn
    obtain ⟨c,hc,hl⟩ := cos_pair_floor _ hh hn
    obtain ⟨N,hN⟩ := eventually_atTop.mp (cos_small hv hs hz hu hb hp' (half_pos hc))
    obtain ⟨r,⟨h₀,h₁⟩,h₂⟩ := (hf.and_eventually (eventually_ge_atTop N)).exists
    have hlt := add_lt_add (hN r h₂ h₀) (hN (r+h) (by omega) h₁)
    rw [add_halves] at hlt
    exact hlt.not_ge (hl r)
  obtain ⟨m,he⟩ := Real.cos_eq_zero_iff.mp hr
  refine ⟨k, 2 * (r : ℤ) + 1, 2 * m + 1, ⟨(r : ℤ),rfl⟩, ⟨m,rfl⟩, ?_⟩
  have ha : z.im / Real.pi + (z.im * z.re / (2 * Real.pi)) / (j : ℝ) =
      freq j z / Real.pi := by
    have hj' : 0 < j := by omega
    unfold freq
    field_simp
    <;> ring
  rw [ha]
  push_cast
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff Real.pi_ne_zero]
  unfold v at he
  linarith only [he]

/-- At every remaining slope, all fixed gaps recover the same growth rate. -/
theorem gapLog_tendsto {j : ℕ} (hj : 4 ≤ j) (hm : ¬ gapMiss j) (k : ℕ)
    {h : ℕ} (hh : 0 < h) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) r))
      (jumpLog (runIndex (testValuation j k) (r+h)))) atTop (𝓝 (slopeRate j)) := by
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h₀ : 0 ≤ b
    · by_contra hn
      apply hm
      refine ⟨k,h,hh,b,h₀,hb,?_⟩
      intro he
      apply hn
      filter_upwards [he] with r hr
      exact lt_of_not_ge fun hle => hr (max_le_iff.mp hle)
    · exact Eventually.of_forall fun _ =>
        (lt_of_not_ge h₀).trans_le ((jumpLog_nonneg _).trans (le_max_left _ _))
  · intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hb)
    filter_upwards [eventually_ge_atTop N] with r hr
    exact max_lt (hN r hr) (hN (r+h) (by omega))

/-- On any progression with a unique leader whose cosine never vanishes,
two observations at a fixed positive separation cannot both miss its rate. -/
theorem jumpLog_gap_of_cos {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z)
    (hn : ∀ r : ℕ, Real.cos (((r : ℝ) + 1/2) * (stride v * freq j z)) ≠ 0)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < rate j z) {h : ℕ} (hh : 0 < h) :
    ∀ᶠ r : ℕ in atTop, b < jumpLog (runIndex v r) ∨ b < jumpLog (runIndex v (r+h)) := by
  obtain ⟨c,hc,hl⟩ := cos_pair_floor _ hh hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cos_small hv hs hz hu hb hp (half_pos hc))
  filter_upwards [eventually_ge_atTop N] with r hr
  by_contra! hbad
  have hlt := add_lt_add (hN r hr hbad.1) (hN (r+h) (by omega) hbad.2)
  rw [add_halves] at hlt
  exact hlt.not_ge (hl r)

#print axioms cos_pair_floor
#print axioms leadingWave_small_of_jumpLog_le
#print axioms jumpLog_gap_of_cos

#print axioms gapMiss.resonance
#print axioms gapLog_tendsto
end RiemannResearch.Analysis.PrimeRuns
