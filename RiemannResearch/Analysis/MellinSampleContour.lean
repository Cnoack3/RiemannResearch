import RiemannResearch.Analysis.MellinSampleCancel
import RiemannResearch.Analysis.MellinSampleResidues

/-!
# A contour witness for the pole-cleared derivative

Source: *Mellin sampling at zeta ordinates*, p. 3. The circle is centered
at an upper pole with real part of magnitude at most two. Approximate the
cleared series uniformly on the circle by a finite subsum retaining that
label. Its moment has magnitude at least one, with no spacing hypothesis.
-/

noncomputable section
open Set Filter Metric Complex
open scoped Topology Real
namespace RiemannResearch.Analysis.MellinSampleOscillation

variable {ι : Type*} {A : ι → ℝ} {i₀ : ι} {r : ℝ}

private theorem moment_norm (hr : 0 < r) {c : ℂ} (hc : c = A i₀ + I)
    (hu : ∀ i, (A i : ℂ) + I ∉ sphere c r)
    (hl : ∀ i, (A i : ℂ) - I ∉ closedBall c r) {F : Finset ι} (hi : i₀ ∈ F) :
    1 ≤ ‖∮ z in C(c,r), ∑ i ∈ F, poleMoment (A i) z‖ := by
  classical
  rw [circleIntegral.integral_fun_sum (f := fun i => poleMoment (A i))
    (fun i _ => poleMoment_integrable hr (hu i)
      (fun h => hl i (sphere_subset_closedBall h)))]
  simp_rw [poleMoment_integral hr (hu _) (hl _)]
  let T := F.filter (fun i => (A i : ℂ) + I ∈ ball c r)
  have ht : i₀ ∈ T := Finset.mem_filter.mpr ⟨hi, by rw [hc]; exact mem_ball_self hr⟩
  have hp : (1:ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,ht⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, norm_mul, norm_neg,
    norm_one, mul_one, Complex.norm_natCast]
  exact hp


private theorem lower_outside {c : ℂ} (hc : c = A i₀ + I) (hr : r ≤ 1 / 2)
    (i : ι) : (A i : ℂ) - I ∉ closedBall c r := by
  intro h
  rw [mem_closedBall, dist_eq_norm, hc] at h
  have hi := (Complex.abs_im_le_norm ((A i : ℂ) - I - (A i₀ + I))).trans h
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im] at hi
  norm_num at hi
  linarith

private theorem circle_bound {c z : ℂ} (hc : c = A i₀ + I) (hr : r ≤ 1 / 2)
    (hi : |A i₀| ≤ 2) (hz : z ∈ sphere c r) : ‖z‖ ≤ 5 := by
  rw [mem_sphere, dist_eq_norm] at hz
  have ht := norm_add_le (A i₀ : ℂ) I
  rw [← hc, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at ht
  linarith [norm_sub_norm_le z c]

variable {S : Finset ι}

private theorem denom_ne (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32)
    {z : ℂ} (hz : ‖z‖ ≤ 5) (hc : clearing A S z ≠ 0) (i : ι) :
    denom (A i) z ≠ 0 := by
  classical
  by_cases hi : i ∈ S
  · intro h
    apply hc
    exact Finset.prod_eq_zero hi (by simp [h])
  · have h := (factor_lower hs i (show ‖z‖ ≤ 17 by linarith)).2
    rw [factor, if_neg hi] at h
    exact norm_pos_iff.mp (by nlinarith [sq_nonneg (A i)])

private theorem no_upper (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32)
    {z : ℂ} (hz : ‖z‖ ≤ 5) (hc : clearing A S z ≠ 0) (i : ι) :
    z ≠ A i + I := by
  intro h
  apply denom_ne hs hz hc i
  rw [denom, h, add_sub_cancel_left, I_sq, add_neg_cancel]

variable [DecidableEq ι]

private theorem poleMoment_eq_term (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32)
    {z : ℂ} (hz : ‖z‖ ≤ 5) (hc : clearing A S z ≠ 0) (i : ι) :
    poleMoment (A i) z = z * term A S i z / clearing A S z := by
  apply (eq_div_iff hc).mpr
  have h := denom_ne hs hz hc i
  change z * (-(2*(z-A i)) / (π * (denom (A i) z)^2)) * clearing A S z = _
  rw [term, factor]
  by_cases hi : i ∈ S
  · rw [if_pos hi, clearing, clearing, ← Finset.mul_prod_erase S _ hi]
    field_simp
  · rw [if_neg hi, Finset.erase_eq_of_notMem hi]
    ring


theorem circle_witness (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32)
    (ha : Summable (fun i => atom (A i) 0)) (hi : |A i₀| ≤ 2)
    {C K : ℝ} (hk : 1 ≤ K) (hr₀ : 1 / 4 ≤ r) (hr : r ≤ 1 / 2)
    (hc : ∀ z ∈ sphere ((A i₀ : ℂ) + I) r,
      Real.exp (-C * K) ≤ ‖clearing A S z‖) :
    ∃ z : ℂ, ‖z‖ ≤ 5 ∧ Real.exp (-(C+10) * K) ≤ ‖cleared A S z‖ := by
  let c : ℂ := A i₀ + I
  let δ := Real.exp (-C * K)
  have hd : 0 < δ := Real.exp_pos _
  have hr' : 0 < r := by linarith
  have hb (z : ℂ) (hz : z ∈ sphere c r) : ‖z‖ ≤ 5 := circle_bound rfl hr hi hz
  have hn (z : ℂ) (hz : z ∈ sphere c r) : clearing A S z ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hc z hz))
  have hu (i : ι) : (A i : ℂ) + I ∉ sphere c r := by
    intro hz
    exact no_upper hs (hb _ hz) (hn _ hz) i rfl
  have ht := tendstoUniformlyOn_tsum (f := term A S) (s := sphere c r) (ha.mul_left 40)
    (fun i z hz => term_bound hs i (by linarith [hb z hz]))
  have he := (Metric.tendstoUniformlyOn_iff.mp ht) (δ/128) (by positivity)
  obtain ⟨F,hF,hmem⟩ := (he.and (eventually_ge_atTop ({i₀} : Finset ι))).exists
  have hnorm := moment_norm hr' (show c = A i₀ + I from rfl)
    hu (lower_outside rfl hr) (show i₀ ∈ F from hmem (Finset.mem_singleton_self i₀))
  have hexp : Real.exp (-(C+10)*K) ≤ δ/36 := by
    have hx : 36 ≤ Real.exp (10*K) := by
      apply le_trans _ (Real.exp_le_exp.mpr (show 5+5 ≤ 10*K by linarith))
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp 5]
    rw [show -(C+10)*K = -C*K - 10*K by ring, Real.exp_sub]
    exact div_le_div_of_nonneg_left hd.le (by norm_num) hx
  by_contra! h
  have hsmall (z : ℂ) (hz : z ∈ sphere c r) : ‖∑ i ∈ F, term A S i z‖ ≤ δ/25 := by
    have hdiff := hF z hz
    rw [dist_comm, dist_eq_norm] at hdiff
    change ‖(∑ i ∈ F, term A S i z) - cleared A S z‖ < δ/128 at hdiff
    linarith [norm_sub_norm_le (∑ i ∈ F, term A S i z) (cleared A S z), h z (hb z hz)]
  have he' (z : ℂ) (hz : z ∈ sphere c r) : ‖∑ i ∈ F, poleMoment (A i) z‖ ≤ 1/5 := by
    have heq : (∑ i ∈ F, poleMoment (A i) z) =
        z * (∑ i ∈ F, term A S i z) / clearing A S z := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => poleMoment_eq_term hs (hb z hz) (hn z hz) i)
    rw [heq, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr (hn z hz))]
    have hh : δ ≤ ‖clearing A S z‖ := hc z hz
    apply (mul_le_mul (hb z hz) (hsmall z hz) (norm_nonneg _) (by norm_num)).trans
    linarith
  have hh := hnorm.trans (circleIntegral.norm_integral_le_of_norm_le_const hr'.le he')
  have hπ : 2*π*r ≤ 2*π*(1 / 2) := mul_le_mul_of_nonneg_left hr (by positivity)
  linarith [Real.pi_lt_four]

end RiemannResearch.Analysis.MellinSampleOscillation
