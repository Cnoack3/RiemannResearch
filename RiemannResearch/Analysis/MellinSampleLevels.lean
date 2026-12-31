import RiemannResearch.Analysis.LiCriterionImport.Hadamard.OrderOne.ZeroCountingBounds
import RiemannResearch.Analysis.OrdinateFourierRigidity
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSampleUniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on the number of level contacts

Source: *Mellin sampling at zeta ordinates*, p. 7. Adapt the zero-counting
argument of OrdinateRigidity.positive_zero_bound, keeping the lower bound
at the Jensen center uniform as the level moves.
-/

noncomputable section
open Filter Set Metric
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open Hadamard

theorem level_count {C L δ : ℝ} {a : ℂ} (hC : 1 ≤ C) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ z, ‖f z‖ ≤ C * Real.exp (L * ‖z‖)) → δ ≤ ‖f a‖ →
      ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Ioo 0 T ∧ f x = 0) ∧ (S.card : ℝ) ≤ B * T := by
  classical
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by linarith
  let B := |Real.log C - Real.log δ| + 5*L
  refine ⟨max 1 (B / Real.log 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 + ‖a‖)] with T hTH f hf hg ha
  let g := fun z : ℂ => f (z + a)
  have hd : Differentiable ℂ g := hf.comp (differentiable_id.add_const a)
  have hm : δ ≤ ‖g 0‖ := by simpa [g] using ha
  have h0 : g 0 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hm)
  have hT : 1 ≤ T := by linarith [norm_nonneg a]
  have haT : ‖a‖ ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hR : 0 < 4*T := by positivity
  let D := MeromorphicOn.divisor g (closedBall (0 : ℂ) |4*T|)
  let Z : Set ℂ := {z | z ∈ D.support ∧ ‖z‖ ≤ 4*T/2}
  have hfin : Z.Finite :=
    (D.finiteSupport (isCompact_closedBall (0 : ℂ) |4*T|)).subset (fun _ h => h.1)
  let v : ℝ → ℂ := fun γ => (γ : ℂ) - a
  have hv : Function.Injective v := fun _ _ h => Complex.ofReal_injective (sub_left_inj.mp h)
  let A := {x : ℝ | x ∈ Ioo 0 T ∧ f x = 0}
  have him : v '' A ⊆ Z := by
    rintro _ ⟨γ, ⟨⟨hl, hu⟩, hz⟩, rfl⟩
    have ht' : ‖(γ : ℂ)‖ ≤ T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      exact hu.le
    have hv' : ‖v γ‖ ≤ 4*T/2 := (norm_sub_le _ _).trans (by linarith)
    refine ⟨OrderOne.mem_divisor_support_of_zero hd ?_ h0 ?_, hv'⟩
    · rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR]
      linarith
    · simp only [g, v, sub_add_cancel]
      exact hz
  have hfA : A.Finite := (hfin.preimage hv.injOn).subset (fun x hx => him ⟨x, hx, rfl⟩)
  let S := hfA.toFinset
  refine ⟨S, fun x => hfA.mem_toFinset, ?_⟩
  have him' : v '' (S : Set ℝ) ⊆ Z := by simpa only [S, Set.Finite.coe_toFinset] using him
  have hn := Set.ncard_le_ncard him' hfin
  rw [Set.ncard_image_of_injective _ hv, Set.ncard_coe_finset] at hn
  have hj := ZeroCounting.card_zeros_le_of_max_one_maxModulus g hR hd h0
  have hmax : max 1 (maxModulus g (4*T)) ≤ C * Real.exp (L * (5*T)) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by positivity))
    apply maxModulus_le_of_forall_norm_le g hd.continuous hR.le
    intro z hz'
    exact (hg _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [norm_add_le z a]) hL)) hc.le)
  have he := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at he
  have hu : (S.card : ℝ) ≤ (B / Real.log 2) * T := by
    have hZ : (S.card : ℝ) ≤ (Z.ncard : ℝ) := by exact_mod_cast hn
    refine (hZ.trans hj).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    unfold B
    have hx := le_abs_self (Real.log C - Real.log δ)
    have hy := Real.log_le_log hδ hm
    nlinarith [mul_le_mul_of_nonneg_left hT (abs_nonneg (Real.log C - Real.log δ))]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)

theorem gap_levels {P Q : Law} (hne : P ≠ Q) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, |c| ≤ δ →
      ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioo 0 T ∧ gap P Q t = c) ∧
        (S.card : ℝ) ≤ B*T := by
  obtain ⟨a, ha⟩ := gap_nonzero hne
  let δ := |gap P Q a|/2
  have hp : 0 < δ := half_pos (abs_pos.mpr ha)
  let K := max 1 (2 * ‖liftMean P - liftMean Q‖)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨B,hB,h⟩ := level_count (a := (a:ℂ)) (C := K + 2*δ)
    (by linarith) (norm_nonneg logShift) hp
  refine ⟨B,δ,hB,hp,?_⟩
  filter_upwards [h] with T hT c hc
  let f := fun z => extension P Q z - 2 * (c:ℂ)
  have he (t : ℝ) : ‖f t‖ = 2 * |gap P Q t - c| := by
    unfold f
    rw [extension_real, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by simpa using Complex.norm_real (2:ℝ),
      Complex.norm_real, Real.norm_eq_abs]
  have hd : δ ≤ ‖f a‖ := by
    rw [he]
    have h₁ : |gap P Q a| ≤ |gap P Q a - c| + |c| := by
      simpa using abs_sub_le (gap P Q a) c 0
    unfold δ at *
    linarith
  have hu (z : ℂ) : ‖f z‖ ≤ (K + 2 * δ) * Real.exp (‖logShift‖ * ‖z‖) := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by simpa using Complex.norm_real (2:ℝ),
      Complex.norm_real, Real.norm_eq_abs]
    refine add_le_add (extension_bound P Q z) ?_
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  obtain ⟨S,hs,hc'⟩ := hT f ((entire_extension P Q).sub_const _) hu hd
  refine ⟨S, fun t => ?_, hc'⟩
  rw [hs, ← norm_eq_zero, he]
  simp [sub_eq_zero]

end RiemannResearch.Analysis.UnitProbe.MellinSampling
