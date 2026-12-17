import RiemannResearch.RH.WeilExplicitFormula.Statement.Seam
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RemovableSingularity
import RiemannResearch.RH.MertensEnergyRH
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The one-sided Möbius tail and boundary multiplicity
Source: supplied *Random prime powers and zeta ordinates*, pp. 5–6.
The real scale below is t = log A. In the rescaled Abel integral v = δ t,
the factor δ² is included inside the integral. This isolates the analytic
continuation obligation from the positive Abel estimate.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.RH.MobiusNegativeTail

def profile (u : ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n:ℝ)^2 * Int.fract (n*u)

def normalizing : ℝ :=
  -(riemannZeta (3/2) / (2 * riemannZeta (1/2))).re

def density (x : ℝ) : ℝ := normalizing * x^(-(1:ℝ)/2) * profile (1/x)

/-- Extend the tail constantly to the left of 1. -/
def negative (A : ℝ) : ℝ := ∫ x in Ioi (max 1 A), max (-density x) 0

theorem negative_nonneg (A : ℝ) : 0 ≤ negative A :=
  integral_nonneg (fun _ => le_max_right _ _)


theorem fract_bound {u : ℝ} (hu : 0 < u) :
    Int.fract u ≤ u ^ (3/4 : ℝ) := by
  rcases le_total u 1 with h|h
  · have hle : Int.fract u ≤ u := by
      rw [Int.fract, sub_le_self_iff]
      exact_mod_cast Int.floor_nonneg.mpr hu.le
    exact hle.trans (by simpa using
      Real.rpow_le_rpow_of_exponent_ge hu h (show (3/4:ℝ) ≤ 1 by norm_num))
  exact (Int.fract_lt_one u).le.trans (Real.one_le_rpow h (by norm_num))

def majorant (n : ℕ) : ℝ := (n:ℝ) ^ (-5/4 : ℝ)

theorem majorant_sum : Summable majorant :=
  Real.summable_nat_rpow.mpr (by norm_num : (-5/4:ℝ) < -1)

theorem profile_bound {x : ℝ} (hx : 0 < x) :
    |profile (1/x)| ≤ (∑' n : ℕ, majorant n) * x ^ (-3/4 : ℝ) := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (majorant_sum.hasSum.mul_right _) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    simp [majorant, Real.zero_rpow]
  have h' : (0:ℝ) < n := by exact_mod_cast h
  have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)),
    abs_of_nonneg (Int.fract_nonneg ((n:ℝ)*(1/x)))]
  refine (mul_le_mul (div_le_div_of_nonneg_right hμ (sq_nonneg _))
    (fract_bound (show 0 < (n:ℝ)*(1/x) by positivity))
      (Int.fract_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow h'.le (by positivity), Real.div_rpow zero_le_one hx.le,
    Real.one_rpow, show (-3/4:ℝ) = -(3/4:ℝ) by ring, Real.rpow_neg hx.le,
    majorant, show (-5/4:ℝ) = 3/4 - 2 by ring, Real.rpow_sub h', Real.rpow_two]
  ring

theorem density_bound {x : ℝ} (hx : 0 < x) :
    |density x| ≤ (|normalizing| * ∑' n : ℕ, majorant n) * x ^ (-5/4 : ℝ) := by
  rw [density, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  apply (mul_le_mul_of_nonneg_left (profile_bound hx) (by positivity :
    0 ≤ |normalizing| * x^(-(1:ℝ)/2))).trans_eq
  rw [show (-5/4:ℝ) = -1/2 + -3/4 by ring, Real.rpow_add hx]
  ring

theorem integrable_negative :
    IntegrableOn (fun x => max (-density x) 0) (Ioi (1:ℝ)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1) zero_lt_one
  refine Integrable.mono' (hi.const_mul (|normalizing| * ∑' n, majorant n)) ?_ ?_
  · have hm : Measurable profile := by
      unfold profile
      apply Measurable.tsum
      intro n
      fun_prop
    exact (show Measurable (fun x => max (-density x) 0) by
      unfold density; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (density_bound h)

theorem negative_antitone : Antitone negative := by
  intro a b h
  apply setIntegral_mono_set (integrable_negative.mono_set
    (Ioi_subset_Ioi (le_max_left (1:ℝ) a)))
    (ae_of_all _ fun _ => le_max_right _ _)
  exact Eventually.of_forall (fun _ hx => Ioi_subset_Ioi
    (max_le_max le_rfl h) hx)

def Endpoint (D : ℝ → ℝ) : Prop :=
  Tendsto (fun A => A * D A / Real.log A) atTop (𝓝 0)

def scale (D : ℝ → ℝ) (t : ℝ) := Real.exp t * D (Real.exp t)

theorem scale_limit {D : ℝ → ℝ} (h : Endpoint D) :
    Tendsto (fun t => scale D t / t) atTop (𝓝 0) := by
  unfold Endpoint at h
  simpa only [Function.comp_def, Real.log_exp, scale] using h.comp Real.tendsto_exp_atTop

def abel (D : ℝ → ℝ) (δ : ℝ) :=
  ∫ v in Ioi (0:ℝ), Real.exp (-v) * (δ * scale D (v / δ))

theorem abel_vanish {D : ℝ → ℝ} (h : Endpoint D)
    (hm : Measurable D) (hpos : ∀ a, 0 ≤ D a) (hd : Antitone D) :
    Tendsto (abel D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((scale_limit h).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let K := Real.exp T * D 0
  have hk : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (hpos _)
  have hbound (t : ℝ) (ht : 0 < t) : scale D t ≤ K + t := by
    by_cases hle : T ≤ t
    · exact ((div_lt_one ht).mp (hT t hle)).le.trans (le_add_of_nonneg_left hk)
    · exact (mul_le_mul (Real.exp_le_exp.mpr (le_of_not_ge hle))
        (hd (Real.exp_pos t).le) (hpos _) (Real.exp_pos T).le).trans
          (le_add_of_nonneg_right ht.le)
  have hi (n : ℕ) : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ n) (Ioi 0) := by
    have hγ := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using hγ
  have hi' : IntegrableOn (fun v => Real.exp (-v)*(K+v)) (Ioi (0:ℝ)) := by
    simpa only [IntegrableOn, Pi.add_def, pow_zero, mul_one, pow_one, mul_add] using
      ((hi 0).mul_const K).add (hi 1)
  unfold abel
  have hzero : (0 : ℝ) = ∫ _v in Ioi (0:ℝ), (0 : ℝ) := (integral_zero ℝ ℝ).symm
  conv_rhs => rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => Real.exp (-v)*(K+v)) ?meas ?bound hi' ?lim
  case lim =>
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have ht : Tendsto (fun d : ℝ => v/d) (𝓝[>] 0) atTop :=
      by simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hv')
    have hl := ((scale_limit h).comp ht).const_mul (Real.exp (-v)*v)
    simp only [Function.comp_def,mul_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd'
    have hd0 : 0 < d := hd'
    field_simp
  case meas => exact Eventually.of_forall (fun d => by unfold scale; fun_prop)
  case bound =>
    filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0:ℝ)))
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with d hd' hd1
    have hd0 : 0 < d := hd'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hs : 0 ≤ scale D (v/d) := mul_nonneg (Real.exp_pos _).le (hpos _)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      _ ≤ d * (K + v/d) := mul_le_mul_of_nonneg_left (hbound _ (by positivity)) hd0.le
      _ = d*K + v := by field_simp
      _ ≤ _ := by nlinarith

/-- The first two derivative slots vanish exactly when the quadratic
remainder is continuous after division by both linear factors. -/
theorem square_factor {ρ : ℂ} (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ = 0) :
    ∃ G : ℂ → ℂ, ContinuousAt G ρ ∧ ∀ z, riemannZeta z = (z-ρ) ^ 2 * G z := by
  have hs : ({1}ᶜ : Set ℂ) ∈ 𝓝 ρ := isOpen_compl_singleton.mem_nhds hρ
  have h : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z he => (differentiableAt_riemannZeta he).differentiableWithinAt
  have h' := (Complex.differentiableOn_dslope hs).mpr h
  have h'' := (Complex.differentiableOn_dslope hs).mpr h'
  refine ⟨dslope (dslope riemannZeta ρ) ρ, (h''.differentiableAt hs).continuousAt, ?_⟩
  intro z
  have h1 := sub_smul_dslope riemannZeta ρ z
  have h2 := sub_smul_dslope (dslope riemannZeta ρ) ρ z
  rw [smul_eq_mul, hz, sub_zero] at h1
  rw [smul_eq_mul, dslope_same, hd, sub_zero] at h2
  rw [pow_two, mul_assoc, h2, h1]

/-- Only one sequence of approaches with a subquadratic cost is required. -/
theorem simple_of_subquadratic {ι : Type*} {l : Filter ι} [l.NeBot]
    {ρ : ℂ} (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0)
    {z F : ι → ℂ} {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto z l (𝓝 ρ))
    (hprod : Tendsto (fun i => riemannZeta (z i) * F i) l (𝓝 c))
    (hsmall : Tendsto (fun i => (z i - ρ) ^ 2 * F i) l (𝓝 0)) :
    deriv riemannZeta ρ ≠ 0 := by
  intro hd
  obtain ⟨G,hG,he⟩ := square_factor hρ hz hd
  have hh := hsmall.mul (hG.tendsto.comp ht)
  rw [zero_mul] at hh
  apply hc
  apply tendsto_nhds_unique hprod
  apply hh.congr'
  exact Eventually.of_forall fun i => by simp only [Function.comp_apply, he]; ring

/-- Real power envelope for the reflected zeta quotient. -/
def reflected (s : ℂ) : ℂ :=
  -riemannZeta (2-s) / ((2-s) * riemannZeta s)

theorem simple_of_reflected {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0)
    (hsmall : Tendsto (fun δ : ℝ => (δ : ℂ) ^ 2 * reflected (ρ+δ))
      (𝓝[>] 0) (𝓝 0))
    (hne : ∀ᶠ δ : ℝ in 𝓝[>] 0, riemannZeta (ρ+δ) ≠ 0) :
    deriv riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by intro h; norm_num [h] at hρ
  have hbig : 1 < (2-ρ).re := by simp [hρ]; norm_num
  have h21 : 2-ρ ≠ 1 := by intro h; simp [h] at hbig
  have h20 : 2-ρ ≠ 0 := by intro h; norm_num [h] at hbig
  have ht : Tendsto (fun δ : ℝ => ρ+(δ:ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  refine simple_of_subquadratic hρ1 hz (z := fun δ : ℝ => ρ+(δ:ℂ))
    (F := fun δ => reflected (ρ+δ))
    (div_ne_zero (neg_ne_zero.mpr (riemannZeta_ne_zero_of_one_lt_re hbig)) h20) ht ?_ ?_
  · have h2 := tendsto_const_nhds (x := (2:ℂ)) |>.sub ht
    have hc := ((differentiableAt_riemannZeta h21).continuousAt.tendsto.comp h2).neg.div h2 h20
    apply hc.congr'
    filter_upwards [hne, h2.eventually (isOpen_ne.mem_nhds h20)] with d hd hd'
    unfold reflected
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  · simpa only [add_sub_cancel_left] using hsmall

def weighted (δ x : ℝ) := x ^ (1-δ) * density x

def signedMoment (δ : ℝ) := ∫ x in Ioi (1:ℝ), weighted δ x

def lossMoment (δ : ℝ) := ∫ x in Ioi (1:ℝ), max (-weighted δ x) 0

def oscillation (ρ : ℂ) (δ : ℝ) : ℂ :=
  ∫ x in Ioi (1:ℝ),
    Complex.exp (((-ρ.im * Real.log x : ℝ) : ℂ) * Complex.I) * (weighted δ x : ℂ)

theorem total_variation {δ : ℝ} (hi : IntegrableOn (weighted δ) (Ioi 1)) :
    (∫ x in Ioi (1:ℝ), |weighted δ x|) = signedMoment δ + 2 * lossMoment δ := by
  have hn : IntegrableOn (fun x => max (-weighted δ x) 0) (Ioi 1) :=
    hi.neg.sup (integrable_zero _ _ _)
  unfold signedMoment lossMoment
  rw [← integral_const_mul, ← integral_add hi (hn.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change |weighted δ x| = weighted δ x + 2 * max (-weighted δ x) 0
  rcases le_total (weighted δ x) 0 with h|h
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
    ring
  rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
  ring

theorem vertical_bound (ρ : ℂ) {δ : ℝ} (hi : IntegrableOn (weighted δ) (Ioi 1)) :
    ‖oscillation ρ δ‖ ≤ signedMoment δ + 2 * lossMoment δ := by
  rw [← total_variation hi]
  unfold oscillation
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Exact analytic inputs from pp. 5–6. The initial part E and the
real signed moment have finite limits. The two eventual equalities
are the continued Mellin formula and the layer-cake formula respectively.
No vertical upper bound or multiplicity hypothesis occurs here. -/
def MellinIdentities (ρ : ℂ) : Prop :=
  ∃ (c e : ℂ) (r : ℝ) (E : ℝ → ℂ),
    Tendsto E (𝓝[>] 0) (𝓝 e) ∧ Tendsto signedMoment (𝓝[>] 0) (𝓝 r) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, IntegrableOn (weighted δ) (Ioi 1) ∧
        reflected (ρ+δ) = E δ + c * oscillation ρ δ ∧
        δ^2 * lossMoment δ = δ^2 * negative 1 + (1-δ) * abel negative δ

theorem endpoint_small {ρ : ℂ} (h : Endpoint negative) (hc : MellinIdentities ρ) :
    Tendsto (fun δ : ℝ => (δ : ℂ)^2 * reflected (ρ+δ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c,e,r,E,hE,hr,hc⟩ := hc
  have ha := abel_vanish h negative_antitone.measurable negative_nonneg negative_antitone
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun δ => δ^2 * lossMoment δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := ((hi.pow 2).mul_const (negative 1)).add ((hi.const_sub 1).mul ha)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at ht
    exact ht.congr' (hc.mono fun _ he => he.2.2.symm)
  have hb := ((hi.pow 2).mul hE.norm).add
    ((((hi.pow 2).mul hr).add (hl.const_mul 2)).const_mul ‖c‖)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [hc] with d hd
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hd.2.1]
  have hv := vertical_bound ρ hd.1
  have hu : ‖E d + c * oscillation ρ d‖ ≤ ‖E d‖ + ‖c‖ * (signedMoment d + 2 * lossMoment d) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (norm_nonneg c))
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg d)).trans_eq (by ring)

theorem simple_of_endpoint (rh : RiemannHypothesis) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hnt : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ)+1)) (hρ1 : ρ ≠ 1)
    (h : Endpoint negative) (hc : MellinIdentities ρ) :
    deriv riemannZeta ρ ≠ 0 := by
  have hρ := rh ρ hz hnt hρ1
  apply simple_of_reflected hρ hz
  · exact endpoint_small h hc
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 / 2 by norm_num))]
      with δ hδ hlt
    have hp : 0 < δ := hδ
    have hs : δ < 1 / 2 := hlt
    intro he
    have hn : ¬ ∃ n : ℕ, ρ+(δ:ℂ) = -2 * ((n:ℂ)+1) := by
      rintro ⟨n, hn⟩
      have hh := congrArg Complex.re hn
      simp [hρ] at hh
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hn1 : ρ+(δ:ℂ) ≠ 1 := by
      intro e
      have hh := congrArg Complex.re e
      simp [hρ] at hh
      linarith
    have hh := rh _ he hn hn1
    simp [hρ] at hh
    linarith

end RiemannResearch.RH.MobiusNegativeTail
