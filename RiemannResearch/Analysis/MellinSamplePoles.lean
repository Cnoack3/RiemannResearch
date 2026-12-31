import RiemannResearch.Analysis.MellinSampleNear

/-!
# Bounding the number of factors in the pole-clearing polynomial

Count labels, including repetitions. The same deterministic estimate
applies to the two random fields after discarding the crowd event.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

theorem near_labels {ι : Type*} {A : ι → ℝ} {K : ℝ}
    (ha : Summable (fun i => atom (A i) 0)) (hk : potential A 0 ≤ K) :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ |A i| ≤ 32) ∧ (S.card : ℝ) ≤ 4100 * K := by
  classical
  have hl (i : ι) (hi : |A i| ≤ 32) : 1 / 4100 ≤ atom (A i) 0 := by
    unfold atom
    apply one_div_le_one_div_of_le (by positivity)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hs
    rw [zero_sub, neg_sq]
    exact (mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity)).trans (by linarith)
  have he : ∀ᶠ i in cofinite, atom (A i) 0 < 1 / 4100 :=
    ha.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
  have hf : {i | |A i| ≤ 32}.Finite :=
    (mem_cofinite.mp he).subset (fun i hi h => (hl i hi).not_gt h)
  let S := hf.toFinset
  have hS (i : ι) : i ∈ S ↔ |A i| ≤ 32 := hf.mem_toFinset
  refine ⟨S,hS,?_⟩
  have h : ∑ _i ∈ S, (1/4100 : ℝ) ≤ K :=
    (Finset.sum_le_sum (fun i hi => hl i ((hS i).mp hi))).trans
      ((ha.sum_le_tsum S (fun i _ => by unfold atom; positivity)).trans hk)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

def PoleWitness (C : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) (A : ι → ℝ) (S : Finset ι),
    Summable (fun i => atom (A i) 0) → potential A 0 ≤ cutoff L →
    (∀ i, i ∈ S ↔ |A i| ≤ 32) → (S.card : ℝ) ≤ 4100 * cutoff L →
    (∃ i, |A i| ≤ 2) →
    Witness {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ exp (-L / 4)} C (cutoff L) L

variable {Ω : Type*} [MeasurableSpace Ω]

def Labelled (X : MellinSampleDecay.Field Ω) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
    ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
      ∃ (ι : Type) (A : ι → ℝ), X.H T ω = potential A ∧
        Summable (fun i => atom (A i) 0) ∧ (∃ i, |A i| ≤ radius (log u))

theorem Labelled.withWitness {C : ℝ} {X : MellinSampleDecay.Field Ω}
    (hx : Labelled X) (hp : PoleWitness C) : WithWitness X C := by
  filter_upwards [hx, Real.tendsto_log_atTop.eventually hp] with u hX hu
  filter_upwards [hX] with T hT
  filter_upwards [hT] with ω hω hc hh
  obtain ⟨ι,A,he,hs,hw⟩ := hω hc hh
  have hk : potential A 0 ≤ cutoff (log u) := by
    rw [← he]
    exact not_lt.mp hc
  obtain ⟨S, hS, hsize⟩ := near_labels hs hk
  exact ⟨ι,A,he,hs,hw,hu ι A S hs hk hS hsize⟩

end RiemannResearch.Analysis.MellinSampleOscillation
