import RiemannResearch.Analysis.PrimePassageSpectralEdge
import RiemannResearch.Analysis.PrimePassageCDFResolution
import RiemannResearch.Analysis.PrimePassageUniformRate
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.PrimePhasePassageSchedules
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The size of an atom and the resolution needed to detect repeated heights

Apply the finite jump bound to the one-ordinate passage statistic. A
continuous CDF incurs at least half a jump on a nonempty sample. The
cubic mesh error scale times the sample size diverges. Thus the available
upper bound cannot by itself resolve a single repeated ordinate.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate Cells SparseCells GUEHermite.SoftEdge

/-- Even a sample of distinct scores forces a uniform error at least
half the reciprocal sample size against any continuous target. -/
theorem copyCDF_error_floor {T : ℝ} (hN : 0 < Ncount 0 T) (f : Copies T → ℝ)
    {F : ℝ → ℝ} (hc : Continuous F) {e : ℝ}
    (he : ∀ s, |copyCDF T f s - F s| ≤ e) :
    1 / (2 * (Ncount 0 T : ℝ)) ≤ e := by
  classical
  obtain ⟨c⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  have ha := copyCDF_atom_le f hc (u := e) (v := e)
    (fun s => by linarith only [(abs_le.mp (he s)).2])
    (fun s => by linarith only [(abs_le.mp (he s)).1]) (f c)
  have h1 : (1 : ℝ) ≤ ∑ a : Copies T, if f a = f c then (1 : ℝ) else 0 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun a => if f a = f c then (1 : ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ c)
    simpa only [if_true] using h
  have h2 := (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans ha
  rw [show 1 / (2 * (Ncount 0 T : ℝ)) = 1 / (Ncount 0 T : ℝ) / 2 by ring]
  linarith

/-- The gap between the cubic error scale and the reciprocal height count
diverges independently of KMT, Brownian last passage or Hermite asymptotics. -/
theorem count_mul_cubicRate_atTop :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) * cubicRate (rows T)) atTop atTop := by
  have hr := cubic_schedule_limits.rows_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hr
  apply tendsto_atTop_mono' _ _ hcast
  filter_upwards [eventually_count_ge_log, eventually_ge_atTop (16 * Real.pi),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
    hr.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1]
      with T hn ht hl hx h1 hlog
  let n := rows T
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  have hnpos := zero_lt_one.trans_le hp
  have h5 : (n : ℝ) ^ 5 ≤ Real.log (Real.log T) := by
    have hv : (n : ℝ) ≤ Real.log (Real.log T) ^ (1 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hx _)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg n) hv 5).trans
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ Real.log (Real.log T) from hx)]
    norm_num
  have hN : (n : ℝ)^2 ≤ (Ncount 0 T : ℝ) := by
    apply (pow_le_pow_right₀ hp (by decide : 2 ≤ 5)).trans
    apply h5.trans
    apply (Real.log_le_self hl.le).trans
    apply le_trans _ hn
    apply le_mul_of_one_le_left hl.le
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    exact ht
  have hi : 1 / (n : ℝ) ≤ cubicRate n := by
    rw [one_div, ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (-1 : ℝ) ≤ -1 / 3)).trans
      (le_mul_of_one_le_right (by positivity)
        ((show 1 ≤ Real.log n from hlog).trans (Real.log_le_log hnpos (by linarith))))
  calc
    (n : ℝ) = (n : ℝ)^2 * (1 / (n : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul hN hi (by positivity) (by positivity)

/-- A uniform bound on every level set, including collisions between
different ordinates. The statement is simultaneous in all scores y. -/
theorem occurrence_atom_rate
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (hK : (0, 0) ∈ K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) (hGUE : WienerOriginGUE K hK)
    (e : EdgeSpectra) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ y : ℝ,
      (∑ a : Copies T, if originScore T a.1.1.im = y then (1 : ℝ) else 0) /
        (Ncount 0 T : ℝ) ≤ C * cubicRate (rows T) := by
  obtain ⟨C, hC, h⟩ := occurrenceCDF_uniform_rate K hK μ hKMT hGUE e.toMovingEdge
  refine ⟨C + C, by positivity, ?_⟩
  filter_upwards [h] with T hT y
  rw [add_mul]
  apply copyCDF_atom_le (fun a : Copies T => originScore T a.1.1.im)
    e.toClassicalSoftEdge.continuous
  · intro x
    change occurrenceCDF T x ≤ _
    linarith only [(abs_le.mp (hT x)).2]
  · intro x
    change _ ≤ occurrenceCDF T x + _
    linarith only [(abs_le.mp (hT x)).1]

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.occurrence_atom_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occurrence_atom_rate

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.count_mul_cubicRate_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_mul_cubicRate_atTop

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.copyCDF_error_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms copyCDF_error_floor

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
