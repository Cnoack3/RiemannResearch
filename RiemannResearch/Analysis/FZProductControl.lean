import RiemannResearch.Analysis.FZLatticeMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# A sampled analytic sufficient condition for LocalMass

RH/FZEndpointEstimates.md §2 motivates the product bounds. The level A
can vary with height, lattice index and shift. Only its first moment is
required. Large levels need no product estimate. The remaining sampled
bounds are explicit hypotheses, with no assertion here of a uniform
discrete mollified moment theorem for zeta.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate
open Metric

theorem tube_price {r c κ A : ℝ} (hk : 0 < κ) (hA : 1 ≤ A)
    (hr : r ≤ κ * (1 + Real.log A)) (hcost : c * κ < 1) :
    r * Real.exp (c*r) ≤ ((1/κ - c)⁻¹ * Real.exp 1) * A := by
  have ha := zero_lt_one.trans_le hA
  have ht : 0 < 1/κ-c := sub_pos.mpr ((lt_div_iff₀ hk).mpr hcost)
  have h : r ≤ (1/κ-c)⁻¹ * Real.exp ((1/κ-c)*r) := by
    rw [le_inv_mul_iff₀ ht]
    linarith [Real.add_one_le_exp ((1/κ-c)*r)]
  calc
    _ ≤ ((1/κ-c)⁻¹ * Real.exp ((1/κ-c)*r)) * Real.exp (c*r) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = (1/κ-c)⁻¹ * Real.exp (r/κ) := by
      rw [mul_assoc,← Real.exp_add,show (1/κ-c)*r+c*r = r/κ by ring]
    _ ≤ (1/κ-c)⁻¹ * Real.exp (1+Real.log A) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((div_le_iff₀ hk).mpr (by linarith))) (by positivity)
    _ = _ := by rw [Real.exp_add,Real.exp_log ha,mul_assoc]

/-- Local values only, with no zero-count premise. -/
def ProductControl (T δ t h κ K A : ℝ) : Prop :=
  let r := κ * (1 + Real.log A)
  256*r < Real.log T →
    ∃ m : ℂ → ℂ, AnalyticOnNhd ℂ m (closedBall (center T t r) (6*(r/Real.log T))) ∧
      (∀ w ∈ sphere (center T t r) (6*(r/Real.log T)),
        ‖(riemannZeta * m) w‖ ≤ A * Real.exp (K*r)) ∧
      ∀ w : ℂ, |w.im - t| ≤ h → 0 ≤ w.re - 1/2 →
        w.re - 1/2 ≤ max δ (r / Real.log T) →
        ‖(riemannZeta * m) w - 1‖ ≤ A * Real.exp (-(Real.log T * (w.re - 1/2)) / κ)

theorem small_disk_test {T δ t h κ K A : ℝ} (hT : 1 < T) (hh : 0 ≤ h)
    (hk : 1 ≤ κ) (hA : 1 ≤ A) (hc : ProductControl T δ t h κ K A)
    (hs : 256 * (κ * (1 + Real.log A)) < Real.log T) :
    DiskTest T δ t h (κ*(1+Real.log A)) (K+1) := by
  let r := κ*(1+Real.log A)
  have hL := Real.log_pos hT
  have hκ := zero_lt_one.trans_le hk
  have hA' := zero_lt_one.trans_le hA
  have hl := Real.log_nonneg hA
  have hr : 1 ≤ r := by unfold r; nlinarith
  have hr0 := zero_lt_one.trans_le hr
  have hq := div_pos hr0 hL
  change 256*r < Real.log T at hs
  obtain ⟨m,hm,hb,hv⟩ := hc hs
  have hgap (w : ℂ) (hw : |w.im - t| ≤ h)
      (hx : r/Real.log T ≤ w.re - 1/2) (hy : w.re - 1/2 ≤ max δ (r / Real.log T)) :
      ‖(riemannZeta * m) w - 1‖ ≤ 1/2 := by
    refine (hv w hw (hq.le.trans hx) hy).trans ?_
    have he : -(Real.log T * (w.re - 1/2)) / κ ≤ -(1+Real.log A) := by
      rw [div_le_iff₀ hκ]
      rw [div_le_iff₀ hL] at hx
      unfold r at hx
      linarith
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA'.le).trans ?_
    rw [Real.exp_neg,Real.exp_add,Real.exp_log hA',← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp 1]
  have he := hgap (center T t r) (by simpa [center] using hh)
    (by simp [center]) (by simp [center])
  refine ⟨?_,m,hm,?_,?_,?_⟩
  · intro hw
    have hi := (Complex.abs_re_le_norm (1-center T t r)).trans
      (show ‖1 - center T t r‖ ≤ 6*(r/Real.log T) by
        rw [← dist_eq_norm]; exact mem_closedBall.mp hw)
    simp only [center,Complex.sub_re,Complex.one_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
      add_zero] at hi
    have hsmall : r/Real.log T < 1/256 := (div_lt_iff₀ hL).mpr (by linarith)
    linarith [(abs_le.mp hi).2]
  · have hx := norm_sub_norm_le (1 : ℂ) ((riemannZeta * m) (center T t r))
    rw [norm_one,norm_sub_rev] at hx
    change 1/2 ≤ ‖(riemannZeta * m) (center T t r)‖
    linarith
  · intro w hw
    refine (hb w hw).trans ?_
    change A * Real.exp (K*r) ≤ Real.exp ((K+1)*r)
    rw [add_mul,one_mul,Real.exp_add,mul_comm A]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hlog : Real.log A ≤ r := by unfold r; nlinarith
    simpa [Real.exp_log hA'] using Real.exp_le_exp.mpr hlog
  · intro w hw hx hy
    exact (hgap w hw hx.le (hy.trans (le_max_left _ _))).trans_lt (by norm_num)

def ProductBudget (α κ K : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∃ A : ℤ → ℝ,
      (∀ j ∈ nodes α T z, 1 ≤ A j ∧
        ProductControl T (δ T) (node α z j) (halfWidth α T) κ K (A j)) ∧
      ∑ j ∈ nodes α T z, A j ≤ B*T

def PaidBudget (α κ K c : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∃ A : ℤ → ℝ,
      (∀ j ∈ nodes α T z, 1 ≤ A j ∧
        ProductControl T (δ T) (node α z j) (halfWidth α T) κ K (A j)) ∧
      ∑ j ∈ nodes α T z, κ * (1 + Real.log (A j)) *
        Real.exp (c * (κ * (1 + Real.log (A j)))) ≤ B*T

theorem lattice_of_paid {α κ K c : ℝ} {δ : ℝ → ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ≤ 1 / 256)
    (hp : PaidBudget α κ K c δ) : LatticeTest α c δ := by
  obtain ⟨B,hB,hp⟩ := hp
  refine ⟨B,K+1,hB,by positivity,?_⟩
  filter_upwards [hp,hδ,eventually_gt_atTop (1 : ℝ)] with T hprod hδT hT
  have hl := Real.log_pos hT
  intro z hz
  obtain ⟨A,ha,hs⟩ := hprod z hz
  let R (j : ℤ) := κ*(1+Real.log (A j))
  have hlo (j : ℤ) (hj : j ∈ nodes α T z) : κ ≤ R j := by
    unfold R
    nlinarith [Real.log_nonneg (ha j hj).1]
  refine ⟨R,?_,?_⟩
  · intro j hj
    have hle := hlo j hj
    refine ⟨hk.trans hle,?_,?_⟩
    · unfold halfWidth
      have hα' : 0 < 2*α := by positivity
      rw [show 1 / (2*α*Real.log T) = (1 / (2*α)) / Real.log T by ring]
      exact div_le_div_of_nonneg_right (((div_le_iff₀ hα').mpr (by linarith)).trans hle) hl.le
    · by_cases hg : 256*R j < Real.log T
      · exact Or.inr (small_disk_test hT (by unfold halfWidth; positivity)
          hk (ha j hj).1 (ha j hj).2 hg)
      · exact Or.inl ⟨le_of_not_gt hg,by nlinarith⟩
  · exact hs

theorem lattice_of_product {α κ K c : ℝ} {δ : ℝ → ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (_hc : 0 ≤ c) (hcost : c * κ < 1)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ≤ 1 / 256)
    (hp : ProductBudget α κ K δ) : LatticeTest α c δ := by
  obtain ⟨B,hB,hp⟩ := hp
  have hκ := zero_lt_one.trans_le hk
  have ht : 0 < 1/κ-c := sub_pos.mpr ((lt_div_iff₀ hκ).mpr hcost)
  let C := (1/κ-c)⁻¹ * Real.exp 1
  have hC : 0 ≤ C := by unfold C; positivity
  apply lattice_of_paid hα hk hK hw hδ
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hp] with T hprod
  intro z hz
  obtain ⟨A,ha,hs⟩ := hprod z hz
  refine ⟨A,ha,?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact tube_price hκ (ha j hj).1 (le_refl _) hcost

theorem coreRadius_tendsto (c : ℝ) :
    Tendsto (coreRadius c) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero
  have hh := (h.comp Real.tendsto_log_atTop).const_mul (3 / (4/3-c))
  convert hh using 1
  · ext T
    dsimp [coreRadius,radiusCut]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

theorem localMass_of_product {α κ K c : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hcost : c * κ < 1)
    (hp : ProductBudget α κ K (coreRadius c)) : ∃ H : ℝ, LocalMass α c H := by
  have hca : c < 4/3 := by nlinarith
  exact localMass_of_lattice hα hc hca (lattice_of_product hα hk hK hw hc hcost
    ((coreRadius_tendsto c).eventually_le_const (by norm_num)) hp)

#print axioms localMass_of_product

theorem hlawka_of_product {α κ K c D K' : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hcost : c * κ < 1)
    (hp : ProductBudget α κ K (coreRadius c))
    (hk' : 0 ≤ K') (hs : SmoothMajorant α c D K') :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨H,hm⟩ := localMass_of_product hα hk hK hw hc hcost hp
  exact hlawka_of_endpoints hk' hm hs

theorem ac_of_product {α κ K c D K' : ℝ}
    (hα : 0 < α) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hw : 1 ≤ 2 * α * κ)
    (hc : 0 ≤ c) (hcost : c * κ < 1)
    (hp : ProductBudget α κ K (coreRadius c))
    (hk' : 0 ≤ K') (hs : SmoothMajorant α c D K')
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨H,hm⟩ := localMass_of_product hα hk hK hw hc hcost hp
  exact ac_of_endpoints hα hk' hm hs h hG h0 h1 hf he

#print axioms hlawka_of_product
#print axioms ac_of_product


end RiemannResearch.Analysis.FZInterval
