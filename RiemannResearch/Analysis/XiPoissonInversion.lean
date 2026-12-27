import RiemannResearch.Analysis.XiSixPrimeBudget
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.XiOverlapProfiles
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Inverting the common height variable in a Poisson pair

Source: the user's inversion question. K is π times the unit mass density.
The map t ↦ (a²+b²)/t exchanges the two halves of the mass calculation.
The two poles may coincide. We also give the actual completed log derivative
formula under RH with arbitrary scale, width, and displacement.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.XiOverlap

/-- Exact microscopic shifted xi probe with both signs and every copy. -/
theorem xi_scaled (rh : RiemannHypothesis) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (U x : ℝ) :
    HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * K a (x - L*(ρ.val.im-U)) / Real.pi)
      ((logDeriv xi (point (a/L) (U+x/L))).re / (Real.pi*L)) := by
  have h := div_pos ha hL
  have hx : xi (point (a/L) (U+x/L)) ≠ 0 := fun e =>
    (right h _).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
  have hsum : HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * K (a/L) (U+x/L-ρ.val.im)) (A (a/L) (U+x/L)) := by
    rw [A,re_logDeriv_xi_eq_tsum hx]
    refine (summable_re_one_div hx).hasSum.congr_fun ?_
    intro ρ
    simp [point,Complex.normSq_apply,RH_implies_on_line rh ρ.property,K,pow_two]
  refine (hsum.div_const (Real.pi*L)).congr_fun fun ρ => ?_
  unfold K
  have hd : (a/L)^2 + (U+x/L-ρ.val.im)^2 =
      (a^2+(x-L*(ρ.val.im-U))^2)/L^2 := by field_simp; ring
  rw [hd]
  field_simp

theorem reciprocal_width {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0) :
    K a u = K a⁻¹ u⁻¹ / u^2 := by
  unfold K
  field_simp
  ring

private theorem ae_puncture : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff]
  simp

/-- Whole-line reciprocal substitution. The puncture at zero has measure zero. -/
theorem integral_reciprocal {d : ℝ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ t, g t) = ∫ t : ℝ, (d/t^2) * g (d/t) := by
  let s : Set ℝ := {0}ᶜ
  let f := fun t : ℝ => d/t
  have hs : MeasurableSet s := (measurableSet_singleton _).compl
  have hin (t : ℝ) (ht : t ∈ s) : f t ∈ s :=
    div_ne_zero hd.ne' (show t ≠ 0 from ht)
  have hinv (t : ℝ) (ht : t ∈ s) : f (f t) = t := by
    have ht' : t ≠ 0 := ht
    unfold f
    field_simp
  have him : f '' s = s := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hin x hx
    · exact fun ht => ⟨f t, hin t ht, hinv t ht⟩
  have hfi : InjOn f s := by
    intro x hx y hy he
    simpa only [hinv x hx, hinv y hy] using congrArg f he
  have hder : ∀ x ∈ s, HasDerivWithinAt f (-(d/x^2)) s x := by
    intro x hx
    have hh := (hasDerivAt_const x d).div (hasDerivAt_id' x) (show x ≠ 0 from hx)
    simp only [zero_mul, zero_sub, mul_one, neg_div] at hh
    exact hh.hasDerivWithinAt
  have hset : s =ᵐ[volume] univ := by
    filter_upwards [ae_puncture] with t ht
    exact propext ⟨fun _ => mem_univ t, fun _ => ht⟩
  have h := integral_image_eq_integral_abs_deriv_smul
    (f' := fun x => -(d/x^2)) hs hder hfi g
  rw [him, Measure.restrict_congr_set hset, Measure.restrict_univ] at h
  simpa only [f, smul_eq_mul, abs_neg, abs_div, abs_of_pos hd, abs_pow, sq_abs] using h

def pairRow (a b t : ℝ) := K a (t-b) * K a (t+b)

theorem inversion_pair {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    let d := a^2+b^2
    (d/t^2)*pairRow a b (d/t) = (t^2/d)*pairRow a b t := by
  dsimp only
  have h1 : a^2 + ((a^2+b^2)/t-b)^2 =
      (a^2+b^2)*(a^2+(t-b)^2)/t^2 := by field_simp; ring
  have h2 : a^2 + ((a^2+b^2)/t+b)^2 =
      (a^2+b^2)*(a^2+(t+b)^2)/t^2 := by field_simp; ring
  simp only [pairRow,K,h1,h2]
  field_simp

theorem pair_sum {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    pairRow a b t + (t^2/(a^2+b^2))*pairRow a b t =
      (a/(2*(a^2+b^2))) * (K a (t-b) + K a (t+b)) := by
  unfold pairRow K
  field_simp
  ring

/-- Both integrations are over the whole line. No inequality or boundary loss. -/
theorem pair_integral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ t, pairRow a b t) = Real.pi * K (2*a) (2*b) := by
  let d := a^2+b^2
  have hd : 0 < d := by unfold d; positivity
  let F := pairRow a b
  let G := fun t => (t^2/d)*F t
  have hi := (K_int ha).comp_sub_right b
  have hj : Integrable (fun t => K a (t+b)) := by
    simpa [sub_neg_eq_add] using (K_int ha).comp_sub_right (-b)
  have he : (∫ t : ℝ, K a (t+b)) = Real.pi := by
    rw [show (fun t : ℝ => K a (t+b)) = (fun t => K a (t-(-b))) by
      funext t; rw [sub_neg_eq_add]]
    rw [integral_sub_right_eq_self, K_mass ha]
  have hiF : Integrable F := by
    have hcont : Continuous F :=
      ((K_cont ha).comp (continuous_id.sub continuous_const)).mul
        ((K_cont ha).comp (continuous_id.add continuous_const))
    refine (hi.mul_const (a/a^2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    change ‖K a (t-b) * K a (t+b)‖ ≤ K a (t-b) * (a/a^2)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (K_pos ha _) (K_pos ha _))]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith [sq_nonneg (t+b)]))
      (K_pos ha _).le
  have hiG : Integrable G := by
    refine (((hi.add hj).const_mul (a/(2*d))).sub hiF).congr (ae_of_all _ fun t => ?_)
    change a/(2*d)*(K a (t-b)+K a (t+b)) - F t = G t
    rw [sub_eq_iff_eq_add, add_comm (G t) (F t)]
    exact (pair_sum ha b t).symm
  have heq : (∫ t, F t) = ∫ t, G t := by
    rw [integral_reciprocal hd F]
    apply integral_congr_ae
    filter_upwards [ae_puncture] with t ht
    exact inversion_pair ha b ht
  have hh : (∫ t, F t) + (∫ t, G t) = a/(2*d)*(Real.pi+Real.pi) := by
    rw [← integral_add hiF hiG]
    have hid (t : ℝ) : F t + G t = a/(2*d)*(K a (t-b)+K a (t+b)) := pair_sum ha b t
    simp_rw [hid]
    rw [integral_const_mul,integral_add hi hj,integral_sub_right_eq_self,K_mass ha,he]
  rw [← heq] at hh
  change (∫ t, F t) = _
  have hv : a/(2*d)*(Real.pi+Real.pi) = 2*(Real.pi*K (2*a) (2*b)) := by
    unfold d K
    field_simp
    ring
  linarith


/-- Inversion in the upper half-plane sends W+iσ to 1/(W-iσ).
The reciprocal boundary weight at the atom γ is γ⁻². -/
theorem inverse_atom {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ≠ 0) (W : ℝ) :
    K σ (W-γ) =
      K (σ/(W^2+σ^2)) (W/(W^2+σ^2) - γ⁻¹) / γ^2 := by
  have he : (σ/(W^2+σ^2))^2 + (W/(W^2+σ^2) - γ⁻¹)^2 =
      (σ^2+(W-γ)^2)/((W^2+σ^2)*γ^2) := by
    field_simp
    ring
  unfold K
  rw [he]
  field_simp

/-- The inverted representation uses a single Cauchy density at all reciprocal
ordinates. The prior zero-free height certificate excludes ordinate zero. -/
theorem xi_reciprocal (rh : RiemannHypothesis)
    {σ : ℝ} (hσ : 0 < σ) (W : ℝ) :
    HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) / ρ.val.im^2 *
        K (σ/(W^2+σ^2)) (W/(W^2+σ^2) - ρ.val.im⁻¹) / Real.pi)
      ((logDeriv xi (point σ W)).re / Real.pi) := by
  have h := xi_scaled rh (L := 1) one_pos hσ W 0
  simp only [add_zero, mul_one, div_one, one_mul, zero_sub, neg_sub] at h
  refine h.congr_fun fun ρ => ?_
  have hγ : ρ.val.im ≠ 0 := by
    intro he
    have hh : (62/5:ℝ) < |ρ.val.im| := XiSixPrimeBudget.abs_im_gt_62_div_5 ρ
    rw [he, abs_zero] at hh
    norm_num at hh
  rw [inverse_atom hσ hγ W]
  ring

/-- The weighted inverse-ordinate measure has finite total mass. -/
theorem reciprocal_summable (rh : RiemannHypothesis) :
    Summable (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) / ρ.val.im^2) := by
  have h := (CompanionPoisson.full_sum rh (q := 1) (by norm_num)).summable
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_) (h.mul_left 2)
  have hγ : (62/5:ℝ) < |ρ.val.im| := XiSixPrimeBudget.abs_im_gt_62_div_5 ρ
  have hs : 1 ≤ ρ.val.im^2 := by nlinarith [sq_abs ρ.val.im]
  have hp : 0 < ρ.val.im^2 := lt_of_lt_of_le zero_lt_one hs
  change (zeroMult ρ.val : ℝ) / ρ.val.im^2 ≤
    2 * ((zeroMult ρ.val : ℝ) * CompanionPoisson.pulse 1 ρ)
  simp only [CompanionPoisson.pulse,one_pow]
  have hh : 1 / ρ.val.im^2 ≤ 2 * (1 / (1 + ρ.val.im^2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (zeroMult ρ.val) : (0:ℝ) ≤ (zeroMult ρ.val : ℝ))
  rw [← mul_div_assoc, mul_one, mul_left_comm (zeroMult ρ.val : ℝ) (2:ℝ)] at hmul
  exact hmul

/-- Literal inversion about 1/U, on the scale of the reciprocal spacing.
There is no moving width in this field. -/
def reciprocalTerm (L U x : ℝ) (ρ : NontrivialZero) : ℝ :=
  (zeroMult ρ.val : ℝ) * ((U/ρ.val.im)^2 *
    K 1 (x - L*U^2*(1/U - 1/ρ.val.im))) / Real.pi

/-- The two errors split into sums of squares, uniformly in the ordinate. -/
theorem literal_atom {L U γ : ℝ} (hL : 0 < L) (hU : 0 < U) (hγ : γ ≠ 0) (x : ℝ) :
    let E := (1 + x^2)/(L*U)
    let p := K 1 (x-L*(γ-U))
    let r := (U/γ)^2 * K 1 (x - L*U^2*(1/U - 1/γ))
    (1-E)*p ≤ r ∧ r ≤ (1+E+E^2)*p := by
  let y := L*(γ-U)
  let z := L*U^2*(1/U-1/γ)
  let q := 1/(L*U)
  let c := 1+x*(x-z)
  have hq : 0 < q := by unfold q; positivity
  have hz : U/γ*y = z := by unfold y z; field_simp
  have hr : U/γ = 1-q*z := by unfold q z; field_simp; ring
  have he : (1+x^2)/(L*U) = q*(1+x^2) := by unfold q; ring
  have hd : (U/γ)^2*(1+(x-y)^2) = (1-q*z)^2+(x*(1-q*z)-z)^2 := by
    calc
      _ = (U/γ)^2 + (x*(U/γ)-U/γ*y)^2 := by ring
      _ = _ := by rw [hz,hr]
  have hlo : 0 ≤ q*(z-c)^2 + q^2*(1+x^2)*z^2 := by positivity
  have hhi : 0 ≤ q*(z+c)^2 + q^2*(1+x^2)*c^2 := by positivity
  unfold c at hlo hhi
  change (1-(1+x^2)/(L*U))*K 1 (x-y) ≤ (U/γ)^2*K 1 (x-z) ∧
    (U/γ)^2*K 1 (x-z) ≤ (1+(1+x^2)/(L*U)+((1+x^2)/(L*U))^2)*K 1 (x-y)
  rw [he]
  simp only [K, one_pow, ← mul_div_assoc, mul_one]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), hd]
    linear_combination hlo
  · rw [div_le_div_iff₀ (by positivity) (by positivity), hd]
    linear_combination hhi

/-- Comparison with the exact xi log derivative, summing over every occurrence. -/
theorem literal_reciprocal (rh : RiemannHypothesis)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U) (x : ℝ) :
    let E := (1+x^2)/(L*U)
    let Y := (logDeriv xi (point (1/L) (U+x/L))).re / (Real.pi*L)
    Summable (reciprocalTerm L U x) ∧
    (1-E)*Y ≤ ∑' ρ, reciprocalTerm L U x ρ ∧
    (∑' ρ, reciprocalTerm L U x ρ) ≤ (1+E+E^2)*Y := by
  let E := (1+x^2)/(L*U)
  let f := fun ρ : NontrivialZero =>
    (zeroMult ρ.val : ℝ) * K 1 (x-L*(ρ.val.im-U)) / Real.pi
  have hs := xi_scaled rh hL (a := 1) one_pos U x
  have hboth (ρ : NontrivialZero) :
      (1-E)*f ρ ≤ reciprocalTerm L U x ρ ∧
      reciprocalTerm L U x ρ ≤ (1+E+E^2)*f ρ := by
    have hγ : ρ.val.im ≠ 0 := by
      have h := XiSixPrimeBudget.abs_im_gt_62_div_5 ρ
      intro e
      rw [e, abs_zero] at h
      norm_num at h
    have ha := literal_atom hL hU hγ x
    have hm : 0 ≤ (zeroMult ρ.val : ℝ) := by positivity
    unfold f reciprocalTerm
    rw [← mul_div_assoc, ← mul_div_assoc (1+E+E^2),
        mul_left_comm (1-E), mul_left_comm (1+E+E^2)]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha.1 hm) Real.pi_pos.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha.2 hm) Real.pi_pos.le⟩
  have hi := hs.mul_left (1+E+E^2)
  have hr : Summable (reciprocalTerm L U x) :=
    Summable.of_nonneg_of_le (fun ρ => by
      unfold reciprocalTerm
      exact div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (K_pos one_pos _).le)) Real.pi_pos.le)
      (fun ρ => (hboth ρ).2) hi.summable
  exact ⟨hr, hasSum_le (fun ρ => (hboth ρ).1) (hs.mul_left (1-E)) hr.hasSum,
    hasSum_le (fun ρ => (hboth ρ).2) hr.hasSum hi⟩

end RiemannResearch.Analysis.XiOverlap
