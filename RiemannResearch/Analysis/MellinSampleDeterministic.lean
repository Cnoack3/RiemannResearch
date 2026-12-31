import RiemannResearch.Analysis.MellinSampleRadius
import RiemannResearch.Analysis.MellinSampleContour

/-!
# The deterministic sublevel estimate and oscillation for labelled fields

Source: *Mellin sampling at zeta ordinates*, pp. 3–4. Both alternatives
use the same exponent and impose no spacing or simplicity condition.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

theorem pole_lower : PoleLower 1200010 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8)]
    with L hL hl ι inst A S ha _ hs hc hn
  obtain ⟨i₀,hi⟩ := hn
  have hk : 1 ≤ cutoff L := le_trans (by norm_num) (scale_bounds hL hl).1
  obtain ⟨r,hr,h⟩ := circle_clearing A S i₀ hk hc
  have hit := circle_witness (C := 1200000) hs ha hi hk hr.1 hr.2 h
  rw [show (1200000:ℝ) + 10 = 1200010 by norm_num] at hit
  exact hit

theorem pole_witness : PoleWitness 1200010 :=
  pole_lower.witness (by norm_num)

theorem Labelled.oscillation_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : MellinSampleDecay.Field Ω} (hx : Labelled X) :
    ∃ β : ℝ, 0 < β ∧
      ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
        ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
          |shifted (X.H T ω) u| ≤ 602 * MellinSampleDecay.oscillation β (log u) :=
  (hx.withWitness pole_witness).oscillation_bound (by norm_num)


theorem deterministic_flat :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/24 ∧ ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) (A : ι → ℝ),
      Summable (fun i => atom (A i) 0) → potential A 0 ≤ cutoff L →
      (∃ i, |A i| ≤ radius L) →
      volume.real {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ exp (-L / 4)} ≤
        exp (-β * (L / cutoff L)) := by
  classical
  let B : ℝ := 3 + 6 * 1200010
  let β := 1 / (16 * (B + 1))
  have hB : 3 ≤ B := by unfold B; norm_num
  have hb : β ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨β, by unfold β B; positivity, hb, ?_⟩
  filter_upwards [pole_witness, eventually_ge_atTop (4000 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (160 * (B + 1) ^ 2))]
    with L hp hL hl ι A ha hk hw
  by_cases hn : ∃ i, |A i| ≤ 2
  · obtain ⟨S,hS,hcard⟩ := near_labels ha hk
    exact near_flat (fun _ h => h.1) (by linarith) hl (by norm_num) hB
      (by unfold B; norm_num) (hp ι A S ha hk hS hcard hn)
  push Not at hn
  refine (far_flat ha (R := radius L) (by unfold radius; positivity)
    (Real.exp_pos _).le hn hw).trans ?_
  have hπ : 100 * π ≤ exp (L / 8) := by
    linarith [Real.add_one_le_exp (L / 8), Real.pi_lt_four]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ
    (show 0 ≤ radius L ^ 4 by positivity)) (Real.exp_pos _).le).trans
  unfold radius
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hk' := (scale_bounds (by linarith : 1 < L) (by nlinarith)).1
  have ht : 0 ≤ L / cutoff L := div_nonneg (by linarith) (by linarith)
  have hh : L / cutoff L ≤ L := div_le_self (by linarith) (by linarith)
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hb ht]

theorem deterministic_shift :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ u : ℝ in atTop, ∀ (ι : Type) (A : ι → ℝ),
      Summable (fun i => atom (A i) 0) → potential A 0 ≤ cutoff (log u) →
      (∃ i, |A i| ≤ radius (log u)) →
      |shifted (potential A) u| ≤ 602 * MellinSampleDecay.oscillation β (log u) := by
  obtain ⟨β,hβ,hb,hf⟩ := deterministic_flat
  refine ⟨β,hβ,?_⟩
  have hlog : Tendsto (fun u => log (log u)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually hf, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop 8), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((24 * 24) ^ 2 + 48 * log (1 + exp (4 * π))))] with
    u hu h0 h1 h2 h3 ι A ha hk hw
  rw [show (602:ℝ) = 2 + 24 + 24 ^ 2 by norm_num]
  exact poisson_good_event ha h0 h1 h2 hb h3 hk (hu ι A ha hk hw)

end RiemannResearch.Analysis.MellinSampleOscillation
