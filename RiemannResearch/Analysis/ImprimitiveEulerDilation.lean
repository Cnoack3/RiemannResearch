import RiemannResearch.Analysis.ImprimitiveCharacterSums
import RiemannResearch.Analysis.WeightedMellinDilation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite Euler correction on centered character rows

Source: the user's 5 December 2026 imprimitive-character correction.
The finite product acts on the full positive-half-line weighted Hilbert
space in logarithmic coordinates. The Gram energy is the squared norm of
the row combination. No assumption about zeros or a point process is used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.ImprimitiveEuler
open WeightedMellin

def correction (a : ℕ → ℂ) : List ℕ → Op
  | [] => 1
  | p :: ps => (1 - a p • dilation p) * correction a ps

def lower (ps : List ℕ) : ℝ := (ps.map fun p => 1 - weight p).prod
def upper (ps : List ℕ) : ℝ := (ps.map fun p => 1 + weight p).prod

private theorem prime_weight_lt {p : ℕ} (hp : p.Prime) : weight p < 1 := by
  rw [weight_eq_rpow (Nat.cast_pos.mpr hp.pos)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

private theorem twist_norm_le {M : ℕ} (χ : DirichletCharacter ℂ M) (p : ℕ) :
    ‖coeff χ p • dilation p‖ ≤ weight p := by
  rw [norm_smul, dilation_norm]
  simpa only [coeff, one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one (p : ZMod M))
    (show 0 ≤ weight (p:ℝ) from (Real.exp_pos _).le)

theorem factor_neumann {M p : ℕ} (χ : DirichletCharacter ℂ M) (hp : p.Prime) :
    HasSum (fun k : ℕ => (coeff χ p • dilation p)^k)
      (Ring.inverse (1 - coeff χ p • dilation p)) :=
  hasSum_geom_series_inverse _ ((twist_norm_le χ p).trans_lt (prime_weight_lt hp))

theorem correction_isUnit {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) : IsUnit (correction (coeff χ) ps) := by
  induction ps with
  | nil => exact isUnit_one
  | cons p ps ih =>
    exact (isUnit_one_sub_of_norm_lt_one ((twist_norm_le χ p).trans_lt
      (prime_weight_lt (hp p (by simp))))).mul (ih (fun q hq => hp q (by simp [hq])))

private theorem lower_pos (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : 0 < lower ps := by
  induction ps with
  | nil => simp [lower]
  | cons p ps ih =>
    exact mul_pos (sub_pos.mpr (prime_weight_lt (hp p (by simp))))
      (ih (fun q hq => hp q (by simp [hq])))

private theorem upper_pos (ps : List ℕ) : 0 < upper ps := by
  induction ps with
  | nil => simp [upper]
  | cons p ps ih =>
    exact mul_pos (add_pos zero_lt_one (Real.exp_pos _)) ih

theorem correction_bounds {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (g : H) :
    lower ps * ‖g‖ ≤ ‖correction (coeff χ) ps g‖ ∧
      ‖correction (coeff χ) ps g‖ ≤ upper ps * ‖g‖ := by
  induction ps with
  | nil => simp [correction, lower, upper]
  | cons p ps ih =>
    obtain ⟨hlo,hhi⟩ := ih (fun r hr => hp r (by simp [hr]))
    let y := correction (coeff χ) ps g
    have hb : ‖coeff χ p • dilation p y‖ ≤ weight p * ‖y‖ := by
      rw [norm_smul, dilation_apply_norm]
      simpa only [coeff, one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one (p:ZMod M))
        (mul_nonneg (show 0 ≤ weight (p:ℝ) from (Real.exp_pos _).le) (norm_nonneg y))
    have hw := prime_weight_lt (hp p (by simp))
    change (1 - weight p)*lower ps*‖g‖ ≤ ‖y-coeff χ p • dilation p y‖ ∧
            ‖y-coeff χ p • dilation p y‖ ≤ (1 + weight p)*upper ps*‖g‖
    constructor
    · calc
        _ ≤ (1-weight p)*‖y‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hw.le)
        _ ≤ ‖y-coeff χ p • dilation p y‖ := by
          linarith [norm_sub_norm_le y (coeff χ p • dilation p y)]
    · calc
        _ ≤ (1+weight p)*‖y‖ := by linarith [norm_sub_le y (coeff χ p • dilation p y)]
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hhi (add_pos zero_lt_one (Real.exp_pos _)).le

theorem correction_operator_norms {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) :
    ‖correction (coeff χ) ps‖ ≤ upper ps ∧
      ‖Ring.inverse (correction (coeff χ) ps)‖ ≤ (lower ps)⁻¹ := by
  let U := correction (coeff χ) ps
  have hunit := correction_isUnit χ ps hp
  have hcancel : U * Ring.inverse U = 1 := by
    obtain ⟨u,hu⟩ := hunit
    change correction (coeff χ) ps * Ring.inverse (correction (coeff χ) ps) = 1
    rw [← hu, Ring.inverse_unit, Units.mul_inv]
  constructor
  · exact ContinuousLinearMap.opNorm_le_bound _ (upper_pos _).le
      (fun g => (correction_bounds χ ps hp g).2)
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (lower_pos ps hp).le)
    intro g
    have hh := (correction_bounds χ ps hp (Ring.inverse U g)).1
    have hg : U (Ring.inverse U g) = g := by
      change (U * Ring.inverse U) g = g
      rw [hcancel]; rfl
    change lower ps * ‖Ring.inverse U g‖ ≤ ‖U (Ring.inverse U g)‖ at hh
    rw [hg] at hh
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (lower_pos ps hp)).mpr (by simpa [mul_comm] using hh)

theorem correction_commutes_dilation (a : ℕ → ℂ) (ps : List ℕ) (b : ℝ) :
    Commute (dilation b) (correction a ps) := by
  induction ps with
  | nil => exact Commute.one_right _
  | cons p ps ih =>
    exact ((Commute.one_right _).sub_right ((dilation_commute b p).smul_right (a p))).mul_right ih

theorem correction_commutes_pair (a : ℕ → ℂ) (ps : List ℕ) (r t : ℝ) (c d : ℂ) :
    Commute (c • dilation r - d • dilation t) (correction a ps) :=
  ((correction_commutes_dilation a ps r).smul_left c).sub_left
    ((correction_commutes_dilation a ps t).smul_left d)

/-- The complex Gram quadratic form, including all off-diagonal terms. -/
theorem gram_identity {ι : Type*} [Fintype ι] (v : ι → H) (c : ι → ℂ) :
    ((‖∑ i, c i • v i‖ ^ 2 : ℝ):ℂ) =
      ∑ i, ∑ j, star (c i) * c j * inner ℂ (v i) (v j) := by
  let w := ∑ i, c i • v i
  calc
    _ = (↑‖w‖ : ℂ)^2 := Complex.ofReal_pow _ _
    _ = inner ℂ w w := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
    _ = _ := by
      dsimp only [w]
      rw [sum_inner]
      simp only [inner_sum]
      simp only [inner_smul_left]
      simp only [inner_smul_right, starRingEnd_apply, mul_assoc]

theorem finite_gram_bounds {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) {ι : Type*} [Fintype ι] (v : ι → H) (c : ι → ℂ) :
    lower ps ^ 2 * ‖∑ i, c i • v i‖ ^ 2 ≤ ‖∑ i, c i • correction (coeff χ) ps (v i)‖ ^ 2 ∧
    ‖∑ i, c i • correction (coeff χ) ps (v i)‖ ^ 2 ≤ upper ps ^ 2 * ‖∑ i, c i • v i‖ ^ 2 := by
  have h := correction_bounds χ ps hp (∑ i, c i • v i)
  simp only [map_sum, map_smul] at h
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (lower_pos ps hp).le (norm_nonneg _)) h.1 _
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h.2 _

theorem independent_correction_iff {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) {ι : Type*} (v : ι → H) :
    LinearIndependent ℂ (fun i => correction (coeff χ) ps (v i)) ↔ LinearIndependent ℂ v := by
  apply (correction (coeff χ) ps).toLinearMap.linearIndependent_iff
  rw [LinearMap.ker_eq_bot']
  intro g hg
  have h := (correction_bounds χ ps hp g).1
  change correction (coeff χ) ps g = 0 at hg
  rw [hg, norm_zero] at h
  exact norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h (lower_pos ps hp)) (norm_nonneg _))

theorem finite_projection_exists {ι : Type*} [Finite ι] (v : ι → H) (g : H) :
    ∃ y ∈ Submodule.span ℂ (Set.range v), g - y ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
  let V := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  exact ⟨V.starProjection g, (V.orthogonalProjectionOnto g).property,
    V.sub_starProjection_mem_orthogonal g⟩

private theorem mellin_factors (a : ℕ → ℂ) (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p)
    (f : ℝ → ℂ) (s : ℂ) (hf : MellinConvergent f (-s)) :
    HasMellin (applyFactors a ps f) (-s)
      ((ps.map fun p => 1-a p*(p:ℂ)^(-s)).prod * mellin f (-s)) := by
  induction ps with
  | nil => simpa [applyFactors] using (show HasMellin f (-s) (mellin f (-s)) from ⟨hf,rfl⟩)
  | cons p ps ih =>
    have htail := ih (fun r hr => hp r (by simp [hr]))
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p (by simp))
    let b := applyFactors a ps f
    have hd : MellinConvergent (fun x : ℝ => b (x/p)) (-s) := by
      simpa only [div_eq_mul_inv, mul_comm _ (p:ℝ)⁻¹] using
        (MellinConvergent.comp_mul_left (inv_pos.mpr hp')).mpr htail.1
    have hscl := hasMellin_const_smul hd (a p)
    have hsub := hasMellin_sub htail.1 hscl.1
    refine ⟨hsub.1, hsub.2.trans ?_⟩
    rw [hscl.2, dilation_mellin b hp' s]
    dsimp only [b]
    rw [htail.2]
    simp only [List.map_cons, List.prod_cons, smul_eq_mul, Complex.ofReal_natCast]
    ring

private theorem centered_local {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    LocallyIntegrableOn (centered χ) (Ioi (0:ℝ)) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hcompact
  have hconst : IntegrableOn (fun _ : ℝ => (2*(M:ℝ)+1:ℝ)) K :=
    integrableOn_const hcompact.measure_lt_top.ne
  apply hconst.mono' (centered_measurable χ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
  exact centered_bound χ (hK hx).le

theorem centered_mellin_convergent {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) : MellinConvergent (centered χ) (-s) := by
  apply mellinConvergent_of_isBigO_rpow (a := 0) (b := -1) (centered_local χ)
  · apply Asymptotics.IsBigO.of_bound (2*(M:ℝ)+1)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa using centered_bound χ hx
  · simpa using neg_lt_zero.mpr hs0
  · apply Asymptotics.IsBigO.of_bound ‖periodMean χ‖
    filter_upwards [show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
    simp [centered_below_one χ hx, Complex.norm_real]
  · simp only [Complex.neg_re]; linarith

theorem centered_mellin_nonprincipal {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : MellinConvergent (centered χ) (-s) := by
  apply mellinConvergent_of_isBigO_rpow (a := 0) (b := -s.re-1) (centered_local χ)
  · apply Asymptotics.IsBigO.of_bound (2*(M:ℝ)+1)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa using centered_bound χ hx
  · simpa using neg_lt_zero.mpr hs
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
    simp [centered_below_one χ hx, nonprincipal_mean_zero hχ]
  · simp only [Complex.neg_re]; linarith

theorem principal_mellin_not_convergent (M : ℕ) [NeZero M] {s : ℂ} (hs : 1 ≤ s.re) :
    ¬ MellinConvergent (centered (1 : DirichletCharacter ℂ M)) (-s) := by
  intro h
  let χ : DirichletCharacter ℂ M := 1
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s-1) • centered χ t) (Ioo 0 1) :=
    h.mono_set Ioo_subset_Ioi_self
  have hn := (mellin_convergent_iff_norm Ioo_subset_Ioi_self measurableSet_Ioo
    (centered_measurable χ).aestronglyMeasurable).mp hi
  have hm : ‖periodMean χ‖ ≠ 0 := norm_ne_zero_iff.mpr (principal_mean_ne_zero M)
  have hu : IntegrableOn (fun x : ℝ => ‖periodMean χ‖ * x^(-s.re)) (Ioo 0 1) := by
    apply hn.congr_fun _ measurableSet_Ioo
    intro x hx
    have he : x^(-s.re-1)*x = x^(-s.re) := by rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    change x^((-s).re-1) * ‖centered χ x‖ = ‖periodMean χ‖ * x^(-s.re)
    rw [Complex.neg_re, centered_below_one χ hx.2, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1, ← he]
    ring
  have hi' : IntegrableOn (fun x : ℝ => x^(-s.re)) (Ioo 0 1) := by
    have hh := hu.const_mul ‖periodMean χ‖⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hm, one_mul] using hh
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hi'
  linarith

theorem centered_mellin_changeLevel {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hs0 : 0 < s.re) (hdom : χ ≠ 1 ∨ s.re < 1) :
    HasMellin (centered (χ.changeLevel hMN)) (-s)
      (multiplier χ (exceptionalPrimes M N) s * mellin (centered χ) (-s)) := by
  rw [centered_changeLevel hMN χ]
  simpa only [Finset.prod_map_toList, coeff, multiplier] using mellin_factors (coeff χ)
    (exceptionalPrimes M N).toList (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).pos)
    (centered χ) s (hdom.elim (fun h => centered_mellin_nonprincipal h hs0)
      (fun h => centered_mellin_convergent χ hs0 h))

theorem centered_memLp {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    MemLp (profile (centered χ)) 2 volume := by
  apply (profile_memLp_iff _ (centered_measurable χ)).mpr
  let E := fun x : ℝ => ‖centered χ x‖^2/x^2
  have hχ := centered_measurable χ
  have hm : Measurable E := by dsimp [E]; fun_prop
  have hlo : IntegrableOn E (Ioo (0:ℝ) 1) := by
    apply (integrableOn_const (C := ‖periodMean χ‖^2) (μ := volume)
      (s := Ioo (0:ℝ) 1) (by simp [Real.volume_Ioo])).congr_fun
      _ measurableSet_Ioo
    intro x hx
    dsimp [E]
    rw [centered_below_one χ hx.2, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx.1, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hx.1.ne')]
  have hhi : IntegrableOn E (Ioi (1:ℝ)) := by
    have hmajor := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul
      ((2*(M:ℝ)+1)^2)
    apply hmajor.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    dsimp [E]
    rw [abs_of_nonneg (by positivity), Real.rpow_neg hx'.le, Real.rpow_two,
      ← div_eq_mul_inv]
    gcongr
    exact centered_bound χ hx'.le
  have hlo' : IntegrableOn E (Ioc (0:ℝ) 1) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hlo
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext x; simp only [mem_union, mem_Ioi, mem_Ioc]; grind
  simpa only [← hu] using hlo'.union hhi

def centeredVector {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) : H :=
  (centered_memLp χ).toLp _

private theorem correction_rep (a : ℕ → ℂ) (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p)
    (f : ℝ → ℂ) (g : H) (hg : (g : ℝ → ℂ) =ᵐ[volume] profile f) :
    (correction a ps g : ℝ → ℂ) =ᵐ[volume] profile (applyFactors a ps f) := by
  induction ps with
  | nil => simpa [correction, applyFactors] using hg
  | cons p ps ih =>
    let y := correction a ps g
    let b := applyFactors a ps f
    have hy : (y : ℝ → ℂ) =ᵐ[volume] profile b := ih (fun r hr => hp r (by simp [hr]))
    have hy' :=
      (measurePreserving_add_right volume (Real.log p)).quasiMeasurePreserving.ae_eq_comp hy
    change ((y-a p • dilation p y : H) : ℝ → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub y (a p • dilation p y), Lp.coeFn_smul (a p) (dilation p y),
      dilation_apply_ae p y, hy, hy'] with u hsub hsmul hd h1 h2
    change y (u+Real.log p) = profile b (u+Real.log p) at h2
    have hD := profile_dilation b (Nat.cast_pos.mpr (hp p (by simp))) u
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
    rw [hsub,hsmul,hd,h1,h2]
    change profile b u - a p*((weight p:ℂ)*profile b (u+Real.log p)) =
        Real.exp (u/2) • (b (Real.exp (-u)) - a p*b (Real.exp (-u)/p))
    change profile (fun x => b (x/p)) u = (weight p:ℂ)*profile b (u+Real.log p) at hD
    rw [← hD]
    simp only [profile, Complex.real_smul]
    ring

theorem centeredVector_changeLevel {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) :
    centeredVector (χ.changeLevel hMN) =
      correction (coeff χ) (exceptionalPrimes M N).toList (centeredVector χ) := by
  apply Lp.ext
  refine (centered_memLp (χ.changeLevel hMN)).coeFn_toLp.trans ?_
  rw [centered_changeLevel hMN χ]
  exact (correction_rep _ _ (fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).pos)
    _ _ (centered_memLp χ).coeFn_toLp).symm

/-- Critical-line Parseval for the actual centered character, with ξ = -t/(2π). -/
theorem centered_mellin_plancherel {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    (∫ ξ : ℝ, ‖mellin (centered χ) (-(1/2 + ((-2*Real.pi*ξ:ℝ):ℂ)*Complex.I))‖^2) =
      ∫ x in Ioi (0:ℝ), ‖centered χ x‖^2/x^2 :=
  classical_mellin_plancherel _ (centered_memLp χ)
    (centered_mellin_convergent χ (s := (1/2:ℂ)) (by norm_num) (by norm_num))

private theorem extra_prime_list (M N : ℕ) :
    ∀ p ∈ (exceptionalPrimes M N).toList, p.Prime := fun _ hp =>
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1

def pairedRow {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r t : {x : ℝ // 0 < x}) (c d : ℂ) : H :=
  (c • dilation r - d • dilation t) (centeredVector χ)

theorem pairedRow_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : {x : ℝ // 0 < x}) (c d : ℂ) :
    pairedRow (χ.changeLevel hMN) r t c d =
      correction (coeff χ) (exceptionalPrimes M N).toList (pairedRow χ r t c d) := by
  unfold pairedRow
  rw [centeredVector_changeLevel hMN χ]
  exact DFunLike.congr_fun (correction_commutes_pair (coeff χ)
    (exceptionalPrimes M N).toList r t c d).eq (centeredVector χ)

theorem paired_gram_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {ι : Type*} [Fintype ι]
    (r t : ι → {x : ℝ // 0 < x}) (c d z : ι → ℂ) :
    let S := (exceptionalPrimes M N).toList
    let Q := fun {L : ℕ} [NeZero L] (ψ : DirichletCharacter ℂ L) =>
      ‖∑ i, z i • pairedRow ψ (r i) (t i) (c i) (d i)‖^2
    lower S ^ 2 * Q χ ≤ Q (χ.changeLevel hMN) ∧ Q (χ.changeLevel hMN) ≤ upper S ^ 2 * Q χ := by
  dsimp only
  simp_rw [pairedRow_changeLevel hMN χ]
  exact finite_gram_bounds χ _ (extra_prime_list M N) _ z

theorem paired_independent_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {ι : Type*} (r t : ι → {x : ℝ // 0 < x}) (c d : ι → ℂ) :
    LinearIndependent ℂ (fun i => pairedRow (χ.changeLevel hMN) (r i) (t i) (c i) (d i)) ↔
      LinearIndependent ℂ (fun i => pairedRow χ (r i) (t i) (c i) (d i)) := by
  simp_rw [pairedRow_changeLevel hMN χ]
  exact independent_correction_iff χ _ (extra_prime_list M N) _

end RiemannResearch.ImprimitiveEuler
