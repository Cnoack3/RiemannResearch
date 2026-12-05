import RiemannResearch.Analysis.FiniteDirichletTaylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Quantitative Taylor remainder and Cauchy derivative estimates for the
radius-six disks used by the four-edge finite readings. The disk estimate
for zeta is an explicit hypothesis in this module. -/

noncomputable section

open scoped BigOperators
namespace RiemannResearch.Analysis.FourEdgeTaylorBounds

open RiemannResearch.Analysis.FiniteDirichletTaylor

def d0 : ℝ := Real.sqrt 34
def ratio : ℝ := d0 / 6
def margin : ℝ := 6 - d0
def majorant (H : ℝ) : ℝ := 20 * (H + 20)^7

def DiskMajorant (H : ℝ) (s : ℂ) : Prop :=
  ∀ w ∈ Metric.closedBall (center s) 6, ‖riemannZeta w‖ ≤ majorant H

def term (q : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ • (s-center s)^k • iteratedDeriv (k + q) riemannZeta (center s)

def exactReading (q J : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range J, term q s k

theorem d0_nonneg : 0 ≤ d0 := Real.sqrt_nonneg _
theorem d0_sq : d0^2 = 34 := Real.sq_sqrt (by norm_num)
theorem d0_lt : d0 < 6 := by nlinarith [d0_nonneg, d0_sq]
theorem margin_pos : 0 < margin := by unfold margin; linarith [d0_lt]
theorem ratio_nonneg : 0 ≤ ratio := div_nonneg d0_nonneg (by norm_num)
theorem ratio_lt : ratio < 1 := by unfold ratio; linarith [d0_lt]

theorem dist_center_le {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) :
    dist s (center s) ≤ d0 := by
  rw [dist_eq_norm]
  have hsq : ‖s-center s‖^2 = (s.re-2)^2 + 25 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, center]
    ring
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hsq, mul_nonneg (show 0 ≤ s.re+1 by linarith) (show 0 ≤ 5-s.re by linarith)]

theorem differentiableOn_closedDisk {s : ℂ} (him : 1 ≤ s.im) :
    DifferentiableOn ℂ riemannZeta (Metric.closedBall (center s) 6) := by
  intro w hw
  apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
  intro he
  subst w
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hsq : ‖1-center s‖^2 = 1 + (s.im+5)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, center]
    ring
  have hupper := pow_le_pow_left₀ (norm_nonneg (1-center s)) hw 2
  nlinarith [sq_nonneg (s.im-1)]

private theorem small_closed_subset {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) :
    Metric.closedBall s margin ⊆ Metric.closedBall (center s) 6 := by
  intro w hw
  rw [Metric.mem_closedBall] at hw ⊢
  have hd := dist_center_le hlo hhi
  have ht := dist_triangle w s (center s)
  unfold margin at hw
  linarith

/-- Both Cauchy derivative constants used on the contour. -/
theorem derivatives_le_of_disk {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) :
    ‖deriv riemannZeta s‖ ≤ majorant H / margin ∧
    ‖deriv (deriv riemannZeta) s‖ ≤ 2 * majorant H / margin^2 := by
  have hsub := small_closed_subset hlo hhi
  have hf := (differentiableOn_closedDisk him).diffContOnCl_ball hsub
  have hb : ∀ w ∈ Metric.sphere s margin, ‖riemannZeta w‖ ≤ majorant H := by
    intro w hw
    exact hB w (hsub (Metric.sphere_subset_closedBall hw))
  constructor
  · simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 margin_pos hf hb
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 margin_pos hf hb
    norm_num [iteratedDeriv_succ, Nat.factorial_succ] at h
    exact h

theorem center_deriv_le_of_disk {s : ℂ} {H : ℝ}
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) (k : ℕ) :
    ‖iteratedDeriv k riemannZeta (center s)‖ ≤ k.factorial * majorant H / 6^k :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    ((differentiableOn_closedDisk him).diffContOnCl_ball (Set.Subset.rfl))
    (fun z hz => hB z (Metric.sphere_subset_closedBall hz))

private theorem term_zero_le {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) (k : ℕ) :
    ‖term 0 s k‖ ≤ majorant H * ratio^k := by
  have hpow := pow_le_pow_left₀ (norm_nonneg (s-center s))
    (show ‖s-center s‖ ≤ d0 by simpa [dist_eq_norm] using dist_center_le hlo hhi) k
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hval := center_deriv_le_of_disk him hB k
  simp only [term, Nat.add_zero, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (d0^k * (k.factorial * majorant H / 6^k)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hval (norm_nonneg _) (pow_nonneg d0_nonneg k))
        (inv_nonneg.mpr hfac.le)
    _ = _ := by unfold ratio; rw [div_pow]; field_simp [hfac.ne'] <;> ring

private theorem term_one_le {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) (k : ℕ) :
    ‖term 1 s k‖ ≤ (majorant H/6) * ((k:ℝ)+1) * ratio^k := by
  have hpow := pow_le_pow_left₀ (norm_nonneg (s-center s))
    (show ‖s-center s‖ ≤ d0 by simpa [dist_eq_norm] using dist_center_le hlo hhi) k
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hval := center_deriv_le_of_disk him hB (k+1)
  simp only [term, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (d0^k * ((k+1).factorial * majorant H / 6^(k+1))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hval (norm_nonneg _) (pow_nonneg d0_nonneg k))
        (inv_nonneg.mpr hfac.le)
    _ = _ := by
      unfold ratio
      rw [div_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfac.ne'] <;> ring

private theorem hasSum_zero {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) (him : 1 ≤ s.im) :
    HasSum (term 0 s) (riemannZeta s) := by
  change HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (s-center s)^k •
    iteratedDeriv (k+0) riemannZeta (center s)) (riemannZeta s)
  simpa only [Nat.add_zero] using!
    Complex.hasSum_taylorSeries_on_ball (zeta_differentiableOn him) (mem_ball hlo hhi)

private theorem hasSum_one {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) (him : 1 ≤ s.im) :
    HasSum (term 1 s) (deriv riemannZeta s) := by
  have hd : DifferentiableOn ℂ (deriv riemannZeta) (Metric.ball (center s) 6) := by
    intro w hw
    exact ((zeta_differentiableOn him).analyticOnNhd Metric.isOpen_ball w hw).deriv.differentiableAt.differentiableWithinAt
  change HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (s-center s)^k •
    iteratedDeriv (k+1) riemannZeta (center s)) (deriv riemannZeta s)
  simpa only [iteratedDeriv_succ'] using!
    Complex.hasSum_taylorSeries_on_ball hd (mem_ball hlo hhi)

theorem taylor_zero_le_of_disk {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) (J : ℕ) :
    ‖exactReading 0 J s - riemannZeta s‖ ≤ majorant H * ratio^J / (1-ratio) := by
  rw [norm_sub_rev]
  have hg : HasSum (fun m : ℕ => majorant H * ratio^(m+J))
      (majorant H * ratio^J / (1-ratio)) := by
    simpa [pow_add, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (hasSum_geometric_of_lt_one ratio_nonneg ratio_lt).mul_left (majorant H * ratio^J)
  exact ((hasSum_nat_add_iff' J).2 (hasSum_zero hlo hhi him)).norm_le_of_bounded
    hg (fun m => term_zero_le hlo hhi him hB (m+J))

theorem taylor_one_le_of_disk {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hB : DiskMajorant H s) (J : ℕ) :
    ‖exactReading 1 J s - deriv riemannZeta s‖ ≤
      majorant H/6 * ratio^J * ((J:ℝ)+1-J*ratio) / (1-ratio)^2 := by
  rw [norm_sub_rev]
  have hnr : ‖ratio‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg ratio_nonneg] using ratio_lt
  have hnr' : 1-ratio ≠ 0 := (sub_pos.mpr ratio_lt).ne'
  have hg : HasSum (fun m : ℕ => (majorant H/6) * (((m+J:ℕ):ℝ)+1) * ratio^(m+J))
      (majorant H/6 * ratio^J * ((J:ℝ)+1-J*ratio) / (1-ratio)^2) := by
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hnr).add
      ((hasSum_geometric_of_lt_one ratio_nonneg ratio_lt).mul_left ((J:ℝ)+1))).mul_left
      (majorant H/6 * ratio^J)
    have hf : (fun m : ℕ => (majorant H/6) * (((m+J:ℕ):ℝ)+1) * ratio^(m+J)) =
        (fun m : ℕ => majorant H/6*ratio^J *
          ((m:ℝ)*ratio^m+((J:ℝ)+1)*ratio^m)) := by
      funext m
      simp only [Nat.cast_add, pow_add]
      ring
    have hv : majorant H/6*ratio^J*((J:ℝ)+1-J*ratio)/(1-ratio)^2 =
        majorant H/6*ratio^J*(ratio/(1-ratio)^2+((J:ℝ)+1)*(1-ratio)⁻¹) := by
      field_simp [hnr'] <;> ring
    rw [hf,hv]
    exact h
  exact ((hasSum_nat_add_iff' J).2 (hasSum_one hlo hhi him)).norm_le_of_bounded
    hg (fun m => term_one_le hlo hhi him hB (m+J))

#print axioms derivatives_le_of_disk
#print axioms taylor_zero_le_of_disk
#print axioms taylor_one_le_of_disk

end RiemannResearch.Analysis.FourEdgeTaylorBounds
