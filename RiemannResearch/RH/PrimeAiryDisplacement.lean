import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.IntegratedThetaActualDisplacement
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.PrimeMomentBlocks

/-!
# The exact outer limit in the prime Airy test

Source: Christian Noack, Prime phases and the Airy sheet, equations (13)-(14)
and Theorem 10 (user manuscript, December 2026). The outer estimate is
deterministic. The CDF applications explicitly quantify their process inputs.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.Analysis.IntegratedThetaHeatTrace
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- A uniform upper estimate that does not pay a factor two in the limit. -/
theorem outer_upper {s : ℕ} (hs : 3 ≤ s) :
    ((s : ℝ) - 1) * Real.log (growth s) ≤ maximalDisplacement := by
  have h3 : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp : 0 < (s : ℝ) - 1 := by linarith
  have hq : growth s ∈ ratios s := Finset.max'_mem _ _
  unfold ratios at hq
  rcases Finset.mem_insert.mp hq with he|he
  · simpa [he] using maximalDisplacement_nonneg
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp he
  have hzero := ((mem_poles _ _ _).mp hz).1
  let d := dist z (s : ℂ)
  have hd : (s : ℝ) - z.re ≤ d := by
    unfold d
    rw [dist_comm, dist_eq_norm]
    simpa using (Complex.re_le_norm ((s : ℂ) - z))
  have hd' : (s : ℝ) - 1 ≤ d := by linarith [hzero.2.2]
  have hdp := hp.trans_le hd'
  have hub : z.re - 1 / 2 ≤ maximalDisplacement :=
    actual_displacement_le ⟨z,hzero⟩
  have hR : testRadius s < (s : ℝ) - 1 / 2 :=
    (Real.sqrt_lt (by nlinarith : 0 ≤ (s:ℝ)^2-s) (by linarith)).mpr (by nlinarith)
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (growth_ge_one s))
  change testRadius s / d = growth s at he
  have hgoal : d * (growth s - 1) ≤ maximalDisplacement := by
    rw [← he, mul_sub, mul_div_cancel₀ _ hdp.ne', mul_one]
    linarith
  exact (mul_le_mul_of_nonneg_left hlog hp.le).trans
    ((mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr (growth_ge_one s))).trans hgoal)

/-- Every positive displacement beats every strictly smaller positive
slope at all sufficiently large centers. -/
theorem outer_lower {z : ℂ} (hz : IsNontrivialZero z) {q : ℝ} (hq : 0 < q)
    (h : q < z.re - 1 / 2) :
    ∀ᶠ s : ℕ in atTop, q < (s : ℝ) * Real.log (growth s) := by
  have ha : 0 < 2 * z.re - 1 - 2*q := by linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (‖z‖ ^ 2 / (2 * z.re - 1 - 2*q))
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop M] with s hs hMs
  have h3 : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hsp : 0 < (s : ℝ) := by linarith
  have large := (div_lt_iff₀ ha).mp (hM.trans_le (Nat.cast_le.mpr hMs))
  let R := testRadius s
  let d := dist z (s : ℂ)
  have hr : 0 < R := Real.sqrt_pos.mpr (by nlinarith : 0 < (s:ℝ)^2-s)
  have hd : 0 < d := by
    apply dist_pos.mpr
    intro he
    have hh := hz.2.2
    rw [he,Complex.natCast_re] at hh
    linarith
  have hR : R ^ 2 = (s : ℝ) ^ 2 - s := Real.sq_sqrt (by nlinarith)
  have hid : R ^ 2 - d ^ 2 = (s : ℝ) * (2 * z.re - 1) - ‖z‖ ^ 2 := by
    unfold d
    rw [hR, dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.natCast_re,Complex.natCast_im,sub_zero]
    ring
  have gain : 2 * q * s < R ^ 2 - d ^ 2 := by linarith only [large,hid]
  have hlt : d < R := by nlinarith only [gain,hr,hd,mul_pos hq hsp]
  have hg : R / d ≤ growth s := by
    have hm : z ∈ poles s (testRadius s) := (mem_poles _ _ _).mpr ⟨hz,hlt.le⟩
    exact Finset.le_max' (ratios s) _ (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image_of_mem (fun z => R / dist z (s : ℂ)) hm)))
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (d / R) ^ 2)
  rw [Real.log_pow, Real.log_div hd.ne' hr.ne', div_pow] at hlog
  have hl := Real.log_le_log (by positivity) hg
  rw [Real.log_div hr.ne' hd.ne'] at hl
  have hdiv : d ^ 2 / R ^ 2 < 1 - 2 * q / s := by
    rw [div_lt_iff₀ (by positivity : 0 < R ^ 2), sub_mul, one_mul, div_mul_eq_mul_div,
      lt_sub_comm, div_lt_iff₀ hsp]
    have ht := mul_lt_mul_of_pos_right gain hsp
    rw [hR] at ht ⊢
    nlinarith only [ht,mul_pos hq hsp]
  norm_num at hlog
  have hbound : 2 * q / s < 2 * Real.log (growth s) := by linarith only [hdiv,hl,hlog]
  linarith only [(div_lt_iff₀ hsp).mp hbound]

/-- No critical-line input and no assertion that a rightmost zero exists. -/
theorem outer_limit :
    Tendsto (fun s : ℕ => (s : ℝ) * Real.log (growth s)) atTop
      (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : b < 0
    · exact Eventually.of_forall fun s =>
        h.trans_le (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (growth_ge_one s)))
    obtain ⟨q,hbq,hq⟩ := exists_between hb
    have hq' := (not_lt.mp h).trans_lt hbq
    obtain ⟨z,hz⟩ := exists_right_displacement hq'.le hq
    filter_upwards [outer_lower z.property hq' hz] with s hs using hbq.trans hs
  · intro b hb
    have ha := sub_pos.mpr hb
    obtain ⟨M,hM⟩ := exists_nat_gt (b / (b - maximalDisplacement))
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop M] with s hs hMs
    have h3 : 3 ≤ (s : ℝ) := by exact_mod_cast hs
    have large := (div_lt_iff₀ ha).mp (hM.trans_le (Nat.cast_le.mpr hMs))
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s : ℝ) - 1 by linarith)
    have hu := mul_le_mul_of_nonneg_left (outer_upper hs) (Nat.cast_nonneg s)
    linarith only [large,hu]


/-- A strict strip is equivalent to small-deficit runs at unbounded
centers along any prescribed escaping sequence, including powers of two.
No rate of escape or uniform window length is required. -/
theorem strict_strip_iff_moment_runs {S : ℕ → ℕ} (hS : Tendsto S atTop atTop)
    (d : ℝ) :
    maximalDisplacement < d ↔ ∃ b : ℝ, 0 < b ∧ b < d ∧
      ∃ᶠ n in atTop, MomentRuns (S n) (b / ((S n : ℝ) - 1)) := by
  constructor
  · intro hd
    obtain ⟨b,hb,hbd⟩ := exists_between hd
    refine ⟨b,maximalDisplacement_nonneg.trans_lt hb,hbd,Eventually.frequently ?_⟩
    filter_upwards [hS.eventually (eventually_ge_atTop 3)] with n hn
    have h3 : (3 : ℝ) ≤ S n := by exact_mod_cast hn
    apply runs_of_log_growth_lt hn
    rw [lt_div_iff₀ (by linarith : 0 < (S n : ℝ) - 1),mul_comm]
    exact (outer_upper hn).trans_lt hb
  · rintro ⟨b,hb,hbd,hf⟩
    by_contra! hd
    obtain ⟨c,hbc,hcd⟩ := exists_between hbd
    obtain ⟨M,hM⟩ := exists_nat_gt (c / (c-b))
    have hh : ∀ᶠ n in atTop, c < (S n : ℝ) * Real.log (growth (S n)) :=
      (outer_limit.comp hS).eventually (lt_mem_nhds (hcd.trans_le hd))
    obtain ⟨n,hr,hn,hm,hg⟩ := (hf.and_eventually
      ((hS.eventually (eventually_ge_atTop 3)).and
      ((hS.eventually (eventually_ge_atTop M)).and hh))).exists
    have h3 : (3 : ℝ) ≤ S n := by exact_mod_cast hn
    have hs : 0 < (S n : ℝ) - 1 := by linarith
    have hu := (le_div_iff₀ hs).mp (log_growth_le_of_runs hn (div_nonneg hb.le hs.le) hr)
    have hl := (div_lt_iff₀ (sub_pos.mpr hbc)).mp (hM.trans_le (Nat.cast_le.mpr hm))
    linarith only [hl,mul_lt_mul_of_pos_right hg hs,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (S n))]

theorem moment_runs_iff_RH {S : ℕ → ℕ} (hS : Tendsto S atTop atTop) :
    (∀ d : ℝ, 0 < d → ∃ b : ℝ, 0 < b ∧ b < d ∧
      ∃ᶠ n in atTop, MomentRuns (S n) (b / ((S n : ℝ) - 1))) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  constructor
  · intro h
    refine le_antisymm ?_ maximalDisplacement_nonneg
    by_contra! hp
    exact (lt_irrefl _) ((strict_strip_iff_moment_runs hS _).mpr (h _ hp))
  · intro h d hd
    exact (strict_strip_iff_moment_runs hS d).mp (by rwa [h])

#print axioms strict_strip_iff_moment_runs
#print axioms moment_runs_iff_RH

theorem cubic_outer_limit :
    Tendsto (fun s : ℕ => (s : ℝ)^3 * Real.log (growth s)^3) atTop
      (𝓝 (maximalDisplacement ^ 3)) := by
  simpa only [mul_pow] using outer_limit.pow 3

theorem outer_zero_iff_RH :
    Tendsto (fun s : ℕ => (s : ℝ) * Real.log (growth s)) atTop (𝓝 0) ↔
      RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => tendsto_nhds_unique outer_limit h, fun h => h ▸ outer_limit⟩

/-- Finite, formally established range of the CDF pinning step. -/
theorem cdf_through_481 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) {a : ℝ} (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ a)
    {s : ℕ} (hs : 3 ≤ s) (hu : s ≤ 481) :
    Tendsto (fun n => cdf μ A s n a) atTop (𝓝 (μ.real {ω | A ω 0 ≤ a})) :=
  cdf_pinned μ A hm ha hc hs (by decide : 0 < 1)
    (blocks_through_481 hs hu (by decide))

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.outer_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_upper
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.outer_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_lower
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.outer_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubic_outer_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_outer_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.outer_zero_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_zero_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_through_481' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_through_481

end RiemannResearch.RH.Burnol.PrimeAiryGrid
