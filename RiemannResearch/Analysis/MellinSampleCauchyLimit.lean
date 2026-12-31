import RiemannResearch.Analysis.MellinSampleCauchy
import RiemannResearch.Analysis.MellinSampleResolvents
import RiemannResearch.Analysis.MellinSampleMajorant
import RiemannResearch.Analysis.XiPoissonInversion
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.XiOverlapProfiles
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# From fixed Cauchy readings to sharp interval majorants

Source: *Mellin sampling at zeta ordinates*, p. 7. We use RH and the
log derivative strictly to the right of the critical strip. For any fixed
interval the width is chosen before the height tends to infinity.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleCauchy
open XiOverlap

def test (f : C(unitInterval, ℝ)) (x : ℝ) := K 1 x * f (compactCoord x)

theorem test_int (f : C(unitInterval, ℝ)) : Integrable (test f) := by
  have hc : Continuous compactCoord := (K_cont one_pos).subtype_mk _
  have h : Continuous (test f) := (K_cont one_pos).mul (f.continuous.comp hc)
  refine ((K_int one_pos).mul_const ‖f‖).mono' h.aestronglyMeasurable ?_
  filter_upwards with x
  rw [test, norm_mul, Real.norm_eq_abs, abs_of_pos (K_pos one_pos x)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (K_pos one_pos x).le

def Realized (f : C(unitInterval, ℝ)) : Prop :=
  ∃ F : ℝ → ℝ, (∀ t, HasSum (fun ρ : NontrivialZero =>
    (zeroMult ρ.val : ℝ) * test f (t-ρ.val.im)) (F t)) ∧
    Tendsto (fun t => F t / (Real.log t / (2 * Real.pi))) atTop (𝓝 (∫ x, test f x))

theorem realizes_basis (rh : RiemannHypothesis) (s : unitInterval) :
    Realized (resolvent s) := by
  let a := Real.sqrt (1 + s.val)
  have hs := s.property.1
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = 1 + s.val := Real.sq_sqrt (by positivity)
  have hal : 1 ≤ a := by nlinarith
  have hau : a ≤ 3/2 := by nlinarith [s.property.2]
  have ht : test (resolvent s) = fun x => K a x / a := by
    funext x
    change K 1 x * (1 / (1 + s.val * K 1 x)) = _
    unfold K
    have hd : 0 < 1 + s.val * (1 / ((1:ℝ)^2 + x^2)) := by positivity
    field_simp
    <;> nlinarith
  unfold Realized
  rw [ht]
  refine ⟨fun t => (logDeriv xi (point a t)).re / a, fun t => ?_, ?_⟩
  · have h := ((xi_scaled rh one_pos ha t 0).mul_right Real.pi).div_const a
    simp only [div_one, add_zero, zero_sub, one_mul, mul_one, div_mul_cancel₀ _
      Real.pi_ne_zero] at h
    refine h.congr_fun fun ρ => ?_
    rw [neg_sub, ← mul_div_assoc]
  · rw [integral_div, K_mass ha]
    apply ((cauchy_limit hal hau).div_const a).congr
    intro t
    dsimp
    ring

theorem realized_of_mem (rh : RiemannHypothesis) {f : C(unitInterval, ℝ)}
    (hf : f ∈ basisSpace) : Realized f := by
  change f ∈ Submodule.span ℝ (range resolvent) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,rfl⟩ := hf
    exact realizes_basis rh s
  | zero =>
    refine ⟨fun _ => 0, fun t => ?_, ?_⟩
    · simp [test]
    · simp [test]
  | add f g _ _ hf hg =>
    obtain ⟨F,hF,hF'⟩ := hf
    obtain ⟨G,hG,hG'⟩ := hg
    have he : test (f + g) = fun x => test f x + test g x := by
      ext x
      simp [test, mul_add]
    refine ⟨fun t => F t + G t, fun t => ?_, ?_⟩
    · rw [he]
      exact ((hF t).add (hG t)).congr_fun (fun ρ => mul_add _ _ _)
    · rw [he, integral_add (test_int f) (test_int g)]
      simp only [add_div]
      exact hF'.add hG'
  | smul c f _ hf =>
    obtain ⟨F,hF,hF'⟩ := hf
    have he : test (c • f) = fun x => c * test f x := by
      ext x
      simp [test, mul_left_comm]
    refine ⟨fun t => c * F t, fun t => ?_, ?_⟩
    · rw [he]
      exact ((hF t).mul_left c).congr_fun (fun ρ => mul_left_comm _ _ _)
    · rw [he, integral_const_mul]
      simp only [mul_div_assoc]
      exact hF'.const_mul _

theorem majorant_in_span {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ g ∈ basisSpace, (∀ x, 0 ≤ test g x) ∧ (∀ x, |x| ≤ δ → 1 ≤ test g x) ∧
      (∫ x, test g x) < 2*δ + ε := by
  obtain ⟨f,h0,h1,hi⟩ := majorant hd (half_pos he)
  let η := ε / (8 * Real.pi)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp,hp'⟩ := Metric.mem_closure_iff.mp (resolvent_dense f) η hη
  let g := p + η • (1 : C(unitInterval, ℝ))
  have hg : g ∈ basisSpace := basisSpace.add_mem hp (basisSpace.smul_mem η basis_one)
  have hb (x : ℝ) : test f x ≤ test g x ∧ test g x ≤ test f x + (2*η)*K 1 x := by
    rw [dist_eq_norm] at hp'
    have hl := ((f-p).norm_coe_le_norm (compactCoord x)).trans hp'.le
    change ‖f (compactCoord x) - p (compactCoord x)‖ ≤ η at hl
    rw [Real.norm_eq_abs, abs_le] at hl
    simp only [test, g, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.one_apply, mul_one]
    constructor <;> nlinarith [K_pos one_pos x]
  refine ⟨g,hg,fun x => (h0 x).trans (hb x).1,
    fun x hx => (h1 x hx).trans (hb x).1, ?_⟩
  have hu := integral_mono (test_int g) ((test_int f).add ((K_int one_pos).const_mul (2*η)))
    (fun x => (hb x).2)
  simp only [Pi.add_apply, integral_add (test_int f) ((K_int one_pos).const_mul (2*η)),
    integral_const_mul, K_mass one_pos] at hu
  have hmul : 2 * η * Real.pi = ε / 4 := by unfold η; field_simp; ring
  change (∫ x, test f x) ≤ _ at hi
  linarith

end RiemannResearch.Analysis.MellinSampleCauchy
