import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FunProp

/-!
# The two positive fields in the Poisson overlap

For the second field we use a finite displacement in the direction 1/(ξ'/ξ).
This avoids a zero expansion of ξ' and requires no spacing or simplicity input.
The standard zero location result for ξ' is discussed in Farmer and Gonek,
arXiv:0803.0425, §1. The argument here uses only the ξ expansion.
-/
noncomputable section
open Filter Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.XiOverlap

private theorem off (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) : xi s ≠ 0 :=
  fun h => hs.ne' (RH_implies_on_line rh ((xi_eq_zero_iff s).mp h))

private def ray (s : ℂ) (ρ : NontrivialZero) :=
  (s.re - 1 / 2) / Complex.normSq (s - ρ.val)

private theorem rays (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * ray s ρ)
      (logDeriv xi s).re := by
  have hx := off rh hs
  rw [re_logDeriv_xi_eq_tsum hx]
  refine (summable_re_one_div hx).hasSum.congr_fun ?_
  intro ρ
  rw [RH_implies_on_line rh ρ.property]
  rfl

private theorem dist_pos (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (ρ : NontrivialZero) : 0 < Complex.normSq (s - ρ.val) := by
  apply Complex.normSq_pos.mpr
  apply sub_ne_zero.mpr
  intro e
  exact hs.ne' (by rw [e, RH_implies_on_line rh ρ.property])

private theorem ray_le (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (ρ : NontrivialZero) : ray s ρ ≤ (logDeriv xi s).re := by
  have hp (τ : NontrivialZero) : 0 ≤ ray s τ :=
    (div_pos (sub_pos.mpr hs) (dist_pos rh hs τ)).le
  have h := rays rh hs
  rw [← h.tsum_eq]
  exact (le_mul_of_one_le_left (hp ρ) (CompanionPoisson.mult_ge_one ρ)).trans
    (h.summable.le_tsum ρ (fun τ _ => mul_nonneg (Nat.cast_nonneg _) (hp τ)))

theorem first_pos (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    0 < (logDeriv xi s).re := by
  obtain ⟨z,hz⟩ := exists_isNontrivialZero
  let ρ : NontrivialZero := ⟨z,hz⟩
  exact (div_pos (sub_pos.mpr hs) (dist_pos rh hs ρ)).trans_le (ray_le rh hs ρ)

private theorem log_ne (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    logDeriv xi s ≠ 0 := by
  intro he
  have h := first_pos rh hs
  simp [he] at h

theorem deriv_ne (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    xiDeriv s ≠ 0 := by
  intro he
  apply log_ne rh hs
  change xiDeriv s / xi s = 0
  rw [he,zero_div]

private theorem norm_chord (u v : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    Complex.normSq (u + (r:ℂ)*v) ≤ (1+r)*(Complex.normSq u + r * Complex.normSq v) := by
  have h := mul_nonneg hr (Complex.normSq_nonneg (u-v))
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at *
  linarith only [h]

/-- A one-sided inequality for a complex displacement. -/
theorem displacement (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (r : ℝ) (hr : 0 ≤ r) :
    (logDeriv xi s).re ≤ (1+r)*(logDeriv xi (s + (r:ℂ)*(logDeriv xi s)⁻¹)).re := by
  let v := (logDeriv xi s)⁻¹
  let z := s + (r:ℂ)*v
  have vp : 0 < v.re := by
    dsimp only [v]
    rw [Complex.inv_re]
    exact div_pos (first_pos rh hs) (Complex.normSq_pos.mpr (log_ne rh hs))
  have ez : z.re = s.re + r*v.re := by simp [z]
  have hz : 1 / 2 < z.re := by rw [ez]; linarith [mul_nonneg hr vp.le]
  have h := rays rh hs
  have k := (rays rh hz).mul_left (1+r)
  change (logDeriv xi s).re ≤ (1+r)*(logDeriv xi z).re
  rw [← h.tsum_eq, ← k.tsum_eq]
  apply h.summable.tsum_le_tsum _ k.summable
  intro ρ
  rw [mul_left_comm (1+r)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hb : (s.re - 1 / 2) * Complex.normSq v ≤ v.re * Complex.normSq (s - ρ.val) := by
    have hu := (div_le_iff₀ (dist_pos rh hs ρ)).mp (ray_le rh hs ρ)
    dsimp only [v]
    rw [Complex.inv_re, Complex.normSq_inv, ← div_eq_mul_inv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu (Complex.normSq_nonneg _)
  unfold ray
  rw [← mul_div_assoc, div_le_div_iff₀ (dist_pos rh hs ρ) (dist_pos rh hz ρ), ez]
  have ht : Complex.normSq (z - ρ.val) ≤
      (1+r)*(Complex.normSq (s-ρ.val) + r*Complex.normSq v) := by
    rw [show z - ρ.val = s-ρ.val+(r:ℂ)*v by dsimp [z]; ring]
    exact norm_chord _ _ r hr
  refine (mul_le_mul_of_nonneg_left ht (sub_pos.mpr hs).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ r*(1+r) by positivity)]

/-- Positivity for the derivative field, including in the open half-strip. -/
theorem second_nonneg (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    0 ≤ (logDeriv xiDeriv s).re := by
  let L := logDeriv xi
  have hx := off rh hs
  have hL : DifferentiableAt ℂ L s :=
    (xiDeriv_analyticAt s).differentiableAt.div (xi_analyticAt s).differentiableAt hx
  have eq : xiDeriv =ᶠ[𝓝 s] (fun z => xi z * L z) := by
    filter_upwards [(xi_analyticAt s).continuousAt.eventually_ne hx] with z hz
    change deriv xi z = xi z * (deriv xi z / xi z)
    field_simp
  have hd : logDeriv xiDeriv s = L s + deriv L s * (L s)⁻¹ := by
    have he : logDeriv xiDeriv s = logDeriv (fun z => xi z * L z) s := by
      simp only [logDeriv_apply, eq.deriv_eq, eq.self_of_nhds]
    rw [he,logDeriv_mul (f := xi) (g := L) s hx (log_ne rh hs)
      (xi_analyticAt s).differentiableAt hL, ← div_eq_mul_inv]
    rfl
  let f : ℂ → ℂ := fun z => (1+z)*L (s+z*(L s)⁻¹)
  have hd₁ : HasDerivAt (fun z : ℂ => s + z*(L s)⁻¹) ((L s)⁻¹) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (L s)⁻¹).const_add s)
  have hd₂ : HasDerivAt (fun z : ℂ => L (s + z*(L s)⁻¹)) (deriv L s * (L s)⁻¹) 0 := by
    have hw : HasDerivAt L (deriv L s) (s + (0:ℂ)*(L s)⁻¹) := by simpa using hL.hasDerivAt
    exact hw.comp 0 hd₁
  have hf : HasDerivAt f (logDeriv xiDeriv s) ((0:ℝ):ℂ) := by
    rw [hd]
    simpa [f, Pi.mul_def] using! (((hasDerivAt_id' (0:ℂ)).const_add 1).mul hd₂)
  apply ge_of_tendsto hf.real_of_complex.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [smul_eq_mul]
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  simpa [f,L,Complex.mul_re] using displacement rh hs r hr'.le

end RiemannResearch.Analysis.XiOverlap
