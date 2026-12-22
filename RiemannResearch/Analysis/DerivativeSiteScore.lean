import RiemannResearch.Analysis.OrdinaryPrimeThree
import RiemannResearch.Analysis.ActualZeroOrdinateSummability
import RiemannResearch.Analysis.ZetaVerticalCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The actual derivative score, including the two signs in the Fejér witness

Source: THEOREM_CATALOG_ORDINARY_PRIME_THREE_20261222.md (5), the
follow-up question on that score, and THEOREM_CATALOG_DERIVATIVE_SITE_20261222.md.
The witness is written on the zero side. Its identification with
the explicit prime formula is a paper result. The direct implication
to simplicity has no input about the error of a packet approximation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand
namespace DerivativeSite
open ActualZeroOrdinate

def height (T : ℝ) := T + Real.sqrt T + Real.log T ^ 2
def eta (T : ℝ) := (Real.log T ^ 2 / T ^ ((1:ℝ)/6)) / 12
def c (T : ℝ) := Real.log T / 2

def kernel (T u : ℝ) := Real.sinc (c T * u) ^ 2
def term (T y : ℝ) (ρ : PositiveZero) :=
  (zeroMult ρ.val : ℝ) * (kernel T (ρ.val.im - y) + kernel T (ρ.val.im - (-y)))

def witness (T y : ℝ) := ∑' ρ : PositiveZero, term T y ρ

theorem term_nonneg (T y : ℝ) (ρ : PositiveZero) : 0 ≤ term T y ρ := by
  unfold term kernel
  positivity

private theorem sinc_tail (u : ℝ) : u ^ 2 * Real.sinc u ^ 2 ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [← mul_pow,Real.sinc_of_ne_zero hu,mul_div_cancel₀ _ hu]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one u) 2

theorem kernel_tail {T : ℝ} (ht : 1 < T) (x y : ℝ) :
    kernel T (x-y) * (1+x^2) ≤ 1 + 2*y^2 + 2/(c T)^2 := by
  have hc : 0 < c T := half_pos (Real.log_pos ht)
  have hn : 0 ≤ kernel T (x-y) := sq_nonneg _
  have hu : kernel T (x-y) ≤ 1 := by
    simpa only [kernel,sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (c T * (x-y))) 2
  have hv : 2 * (kernel T (x-y) * (x-y)^2) ≤ 2 / (c T)^2 := by
    rw [le_div_iff₀ (by positivity : 0 < c T ^ 2)]
    unfold kernel
    nlinarith only [sinc_tail (c T * (x-y))]
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1 + x^2 ≤ 1 + 2*y^2 + 2*(x-y)^2 by nlinarith [sq_nonneg (x-2*y)]) hn
  have h₂ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 + 2*y^2)
  linarith only [hv,h₁,h₂]

theorem term_summable {T : ℝ} (ht : 1 < T) (y : ℝ) : Summable (term T y) := by
  let M := 1 + 2*y^2 + 2/(c T)^2
  refine Summable.of_nonneg_of_le (term_nonneg T y) ?_
    (reciprocal_ordinate_summable.mul_left (2*M))
  intro ρ
  have h₁ := kernel_tail ht ρ.val.im y
  have h₂ := kernel_tail ht ρ.val.im (-y)
  rw [neg_sq] at h₂
  have hb : (kernel T (ρ.val.im-y) + kernel T (ρ.val.im-(-y))) * (1+ρ.val.im^2) ≤ 2*M := by
    unfold M
    linarith
  change term T y ρ ≤ 2*M*((zeroMult ρ.val : ℝ)/(1+ρ.val.im^2))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+ρ.val.im^2)]
  unfold term
  rw [mul_assoc,mul_comm (2*M)]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem self_le {T : ℝ} (ht : 1 < T) {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hi : 0 < ρ.im) : (zeroMult ρ : ℝ) ≤ witness T ρ.im := by
  let p : PositiveZero := ⟨ρ,hz.1,hi⟩
  refine le_trans ?_ ((term_summable ht ρ.im).le_tsum p (fun j _ => term_nonneg T ρ.im j))
  change (zeroMult ρ : ℝ) ≤ (zeroMult ρ : ℝ) *
    (kernel T (ρ.im-ρ.im) + kernel T (ρ.im-(-ρ.im)))
  apply le_mul_of_one_le_right (Nat.cast_nonneg _)
  have h : kernel T (ρ.im - ρ.im) = 1 := by simp [kernel]
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

def ratio (T : ℝ) (ρ : ℂ) :=
  2 * ‖deriv riemannZeta ρ‖ /
    (SignedBand.h T (width T) * (‖deriv (deriv riemannZeta) ρ‖ + T ^ (-(1:ℝ)/24)))

def gate (e D : ℝ) :=
  let b := (D-1)/(1-e)
  if b < 1 then 0 else 1 + 829/2000 * (b-1)

def charge (T : ℝ) (ρ : ℂ) := envelope (ratio T ρ) * gate (eta T) (witness T ρ.im) ^ 2
def total (T : ℝ) := realSum (height T) (charge T)

theorem charge_nonneg (T : ℝ) (ρ : ℂ) : 0 ≤ charge T ρ :=
  mul_nonneg (envelope_nonneg _) (sq_nonneg _)

theorem eta_eventually : ∀ᶠ T in atTop, 0 < eta T ∧ eta T < 1 := by
  have hlim : Tendsto eta atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ)
      (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero
    unfold eta
    simpa [Real.rpow_two] using h.div_const 12
  filter_upwards [eventually_gt_atTop (1:ℝ),hlim.eventually (gt_mem_nhds zero_lt_one)]
    with T ht hu
  have hx := Real.log_pos ht
  have hy : 0 < T := by linarith
  exact ⟨by unfold eta; positivity,hu⟩

theorem gate_double {e D : ℝ} (he : 0 < e) (hu : e < 1) (hd : 2 ≤ D) :
    2 + 829 / 500 * e < 2 * gate e D ^ 2 := by
  have hb : 1 + e ≤ (D-1)/(1-e) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-e)]
    nlinarith [sq_nonneg e]
  have h₁ : 1 + 829/2000 * e ≤ gate e D := by
    simp only [gate,if_neg (by linarith : ¬(D-1)/(1-e) < 1)]
    linarith
  nlinarith only [pow_le_pow_left₀ (by positivity) h₁ 2, sq_pos_of_pos he]

theorem multiple_cost {T : ℝ} (ht : 1 < T) (he : 0 < eta T) (hu : eta T < 1)
    {ρ : ℂ} (hz : ρ ∈ cutoff (height T)) (hm : zeroMult ρ ≠ 1) :
    2 + 829 / 500 * eta T < total T := by
  have hpos := multiplicity_pos hz
  have hm' : (2:ℝ) ≤ (zeroMult ρ : ℝ) := by exact_mod_cast (show 2 ≤ zeroMult ρ by omega)
  obtain ⟨hn,hi,_⟩ := mem_cutoff.mp hz
  have hp : ρ ≠ 1 := by intro h; simp [h] at hi
  have hder : deriv riemannZeta ρ = 0 :=
    not_ne_iff.mp (fun h => hm ((ZeroCurvature.multiplicity_one hp hn.1).mpr h))
  have hv : ratio T ρ = 0 := by simp [ratio,hder]
  have hg := gate_double he hu (hm'.trans (self_le ht hn hi))
  have hs : (zeroMult ρ : ℝ) * charge T ρ ≤ total T :=
    Finset.single_le_sum (f := fun z => (zeroMult z : ℝ) * charge T z)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (charge_nonneg T z)) hz
  rw [charge,hv,envelope_zero,one_mul] at hs
  exact hg.trans_le ((mul_le_mul_of_nonneg_right hm' (sq_nonneg _)).trans hs)

theorem simple_of_frequent (rh : RiemannHypothesis)
    (hb : ∃ᶠ T in atTop, total T ≤ 2 + 829 / 500 * eta T) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices h : RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 from h.2
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro X ρ hz
  obtain ⟨hn,hi,hx⟩ := mem_cutoff.mp hz
  refine ⟨RH_implies_on_line rh hn,?_⟩
  obtain ⟨T,hT,⟨he,hu⟩,ht,hX⟩ := (hb.and_eventually
    (eta_eventually.and ((eventually_gt_atTop (1:ℝ)).and (eventually_ge_atTop X)))).exists
  have hh : X ≤ height T := by
    unfold height
    linarith [Real.sqrt_nonneg T,sq_nonneg (Real.log T)]
  by_contra hm
  exact (multiple_cost ht he hu (mem_cutoff.mpr ⟨hn,hi,hx.trans hh⟩) hm).not_ge hT

theorem simple_of_score (rh : RiemannHypothesis) (hb : Below total 2) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply simple_of_frequent rh
  obtain ⟨ε,hε,hb⟩ := hb
  exact (hb.and_eventually eta_eventually).mono
    (fun T hT => by linarith only [hT.1,hε,hT.2.1])

/-! ## A pointwise decay estimate and the small-derivative part -/

def primitive (z t : ℝ) :=
  (3/2) * ((z^2*(1-t^2)+2)*Real.sin (z*t) - 2*(z*t)*Real.cos (z*t))

theorem primitive_deriv (z t : ℝ) :
    HasDerivAt (primitive z) (z^3 * (3/2*(1-t^2) * Real.cos (z*t))) t := by
  have hi := hasDerivAt_id' t
  have hz := hi.const_mul z
  have hs := (Real.hasDerivAt_sin (z*t)).comp t hz
  have hc := (Real.hasDerivAt_cos (z*t)).comp t hz
  have ha := (((hi.pow 2).const_sub 1).const_mul (z^2)).add_const 2
  have hd := ((ha.mul hs).sub ((hz.const_mul 2).mul hc)).const_mul (3/2)
  convert hd using 1 <;> first | rfl | (simp [Function.comp_apply,Pi.pow_apply]; ring)

theorem packet_closed (x : ℝ) :
    (rate*x)^3 * packet x = 3 * (Real.sin (rate*x) - rate*x * Real.cos (rate*x)) := by
  let z := rate*x
  have hc : Continuous (fun t : ℝ => z^3 * (3/2*(1-t^2)*Real.cos (z*t))) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive_deriv z t) (hc.intervalIntegrable 0 1)
  change z^3 * (∫ t in (0:ℝ)..1, 3/2*(1-t^2)*Real.cos (z*t)) =
    3 * (Real.sin z - z * Real.cos z)
  rw [← intervalIntegral.integral_const_mul,hi]
  simp only [primitive,one_pow,mul_one,mul_zero,Real.sin_zero,Real.cos_zero]
  ring

theorem packet_tail {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ |x|) :
    packet x ^ 2 ≤ 1 / (8*a^4) := by
  let z := rate*x
  have hr : (3:ℝ) ≤ rate := by unfold rate; linarith [Real.pi_gt_three]
  have hza : 3*a ≤ |z| := by
    rw [show z = rate*x from rfl,abs_mul,abs_of_nonneg (by linarith : 0 ≤ rate)]
    exact mul_le_mul hr hx (by linarith) (by linarith)
  have hz : (3:ℝ) ≤ |z| := by linarith
  have hz2 : 9 ≤ z^2 := by
    have h := pow_le_pow_left₀ (by norm_num) hz 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hsin : (Real.sin z - z*Real.cos z)^2 ≤ 1 + z^2 := by
    nlinarith only [sq_nonneg (Real.cos z + z*Real.sin z),
      Real.sin_sq_add_cos_sq z,congrArg (fun t : ℝ => z^2*t) (Real.sin_sq_add_cos_sq z)]
  have he : z^3 * packet x = 3*(Real.sin z - z*Real.cos z) := packet_closed x
  have h4 : z^4 * packet x^2 ≤ 10 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < z^2 by linarith)
    nlinarith only [congrArg (fun t : ℝ => t^2) he,hsin,hz2]
  have hv : (3*a)^4 ≤ z^4 := by
    have h := pow_le_pow_left₀ (by linarith) hza 4
    rw [show |z|^4 = z^4 by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, sq_abs]] at h
    exact h
  rw [le_div_iff₀ (by positivity : 0 < 8*a^4)]
  nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (packet x)),h4]

theorem envelope_tail {a : ℝ} (ha : 1 ≤ a) :
    envelope a ≤ 1/(8*a^4) := by
  have h : Nonempty {y : ℝ // a ≤ |y|} := ⟨⟨a,le_abs_self _⟩⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  exact packet_tail ha y.property

/-! ## The part above a threshold costs at most the total gate mass times a quartic tail. -/

def small (T A : ℝ) :=
  realSum (height T) (fun ρ => if ratio T ρ ≤ A then charge T ρ else 0)

def mass (T : ℝ) := realSum (height T) (fun ρ => gate (eta T) (witness T ρ.im) ^ 2)

theorem small_le_total (T A : ℝ) : small T A ≤ total T := by
  apply realSum_mono
  intro ρ _
  split
  · exact le_rfl
  · exact charge_nonneg T ρ

theorem sum_tail (T : ℝ) {A : ℝ} (ha : 1 ≤ A) :
    total T ≤ small T A + mass T / (8*A^4) := by
  unfold total small mass realSum
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  dsimp only
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hr
    have hl := lt_of_not_ge hr
    have hq : envelope (ratio T ρ) ≤ 1 / (8*A^4) := by
      refine le_trans (envelope_tail (ha.trans hl.le)) ?_
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl.le 4) (by norm_num))
    rw [mul_zero,zero_add,charge]
    calc
      _ ≤ (zeroMult ρ : ℝ) * (1/(8*A^4) * gate (eta T) (witness T ρ.im)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring

theorem small_iff {A : ℝ → ℝ} (ha : ∀ᶠ T in atTop, 1 ≤ A T)
    (hs : Tendsto (fun T => mass T / (8 * A T ^ 4)) atTop (𝓝 0)) :
    Below total 2 ↔ Below (fun T => small T (A T)) 2 := by
  constructor
  · rintro ⟨ε,hε,hb⟩
    exact ⟨ε,hε,hb.mono (fun T h => (small_le_total T (A T)).trans h)⟩
  · rintro ⟨ε,hε,hb⟩
    have hx := hs.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by linarith))
    refine ⟨ε/2,by linarith,?_⟩
    exact (hb.and_eventually (ha.and hx)).mono (fun T h =>
      by linarith only [sum_tail T h.2.1,h.1,h.2.2])

/-- The external mixed-moment limits are not hypotheses of the direct
simplicity criterion. Here we check only the endpoint arithmetic. -/
theorem fejer_arithmetic :
    let t : ℝ := 829/1000
    let a : ℝ := 2795059/6480000
    let v : ℝ := 9734014799279/117573120000000
    let c₀ : ℝ := 379089619/7257600000
    (1-a-t/3)^2+v+2*t*c₀+t^2/18 = 6380113363573/21772800000000 ∧
    (6380113363573/21772800000000 : ℝ) < 293032/1000000 := by
  norm_num

end DerivativeSite
end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand
