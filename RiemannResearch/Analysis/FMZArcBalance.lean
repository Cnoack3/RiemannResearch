import RiemannResearch.Analysis.FMZPrimeFilter
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Fourier balance of the actual Prime Atlas test. Use the real parts of the
positive modes. This counts each positive difference exactly once.
-/
noncomputable section
set_option autoImplicit false
open Finset Filter MeasureTheory AddCircle
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.FMZPrimeBlocks
open RiemannResearch.Analysis.FMZArcMargin

abbrev Torus := AddCircle (1 : ℝ)

def energy (X : ℕ) : Torus → ℂ :=
  ∑ p ∈ fullP X, ∑ r ∈ fullP X, (fourier ((r:ℤ)-p) : Torus → ℂ)

theorem energy_eq (X : ℕ) (t : Torus) :
    energy X t = (∑ r ∈ fullP X, fourier (r:ℤ) t) *
      conj (∑ p ∈ fullP X, fourier (p:ℤ) t) := by
  simp only [energy, Finset.sum_apply, map_sum, mul_sum, sum_mul, sub_eq_add_neg,
    fourier_add, fourier_neg]

theorem single_lag (p h X : ℕ) :
    (∑ r ∈ fullP X, (Pi.single ((r:ℤ)-p) 1 : ℤ → ℂ) (h:ℤ)) =
      if p+h ∈ fullP X then 1 else 0 := by
  have he (r : ℕ) : (Pi.single ((r:ℤ)-p) 1 : ℤ → ℂ) (h:ℤ) =
      if p+h = r then (1:ℂ) else 0 := by
    rw [Pi.single_apply]
    split_ifs <;> first | rfl | omega
  simp_rw [he]
  simp

theorem energy_coeff (X : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    fourierCoeff (energy X) (h:ℤ) = ((shiftSet X h).card:ℂ) := by
  have hi (p r : ℕ) : Integrable (fourier ((r:ℤ)-p) : Torus → ℂ) haarAddCircle :=
    (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fullP X).filter (fun p => p+h ∈ fullP X) = shiftSet X h := by
    ext p
    simp only [fullP,shiftSet,P,mem_filter,mem_Ioc]
    grind
  unfold energy
  rw [fourierCoeff.sum _ _ (fun p _ => integrable_finsetSum' _ (fun r _ => hi p r)),
    Finset.sum_apply]
  have hr (p : ℕ) : fourierCoeff (∑ r ∈ fullP X,
      (fourier ((r:ℤ)-p) : Torus → ℂ)) (h:ℤ) = if p+h ∈ fullP X then 1 else 0 := by
    rw [fourierCoeff.sum _ _ (fun r _ => hi p r), Finset.sum_apply]
    simp only [fourierCoeff_fourier]
    exact single_lag p h X
  simp_rw [hr]
  rw [← sum_filter,he]
  simp

def lag (X : ℕ) (E : Set Torus) (h : ℕ) : ℝ :=
  (fourierCoeff (E.indicator (energy X)) (h:ℤ)).re

theorem lag_balance (X : ℕ) {E : Set Torus} (hE : MeasurableSet E)
    {h : ℕ} (hh : 2 ≤ h) :
    lag X Eᶜ h + lag X E h = ((shiftSet X h).card:ℝ) := by
  have hi : Integrable (energy X) haarAddCircle := by
    unfold energy
    exact integrable_finsetSum' _ fun _ _ => integrable_finsetSum' _ fun _ _ =>
      (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Eᶜ.indicator (energy X) + E.indicator (energy X) = energy X := by
    ext t
    by_cases ht : t ∈ E <;> simp [ht]
  have hsum := fourierCoeff.add (hi.indicator hE.compl) (hi.indicator hE)
  rw [he] at hsum
  unfold lag
  rw [← Complex.add_re, ← Pi.add_apply, ← hsum,energy_coeff X hh]
  simp

def signedIntegral (S : ℝ) (X : ℕ) (E : Set Torus) :=
  mainGain 19 100 * (normFactor S X * lag X E 2) -
    ∑' n, ell n * (normFactor S X * lag X E (gap n))

theorem lag_summable (S : ℝ) (X : ℕ) (E : Set Torus) :
    Summable (fun n => ell n * (normFactor S X * lag X E (gap n))) := by
  let f := E.indicator (energy X)
  have hs := (arith_sum.div_const denom).mul_right
    (|normFactor S X| * ∫ t, ‖f t‖ ∂haarAddCircle)
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ell_nonneg _), abs_mul]
  refine mul_le_mul (ell_le n) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (by positivity) ((ell_nonneg _).trans (ell_le _))
  unfold lag
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold fourierCoeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [f, norm_smul, fourier_apply, Circle.norm_coe, one_mul]

theorem signed_balance (S : ℝ) (X : ℕ) {E : Set Torus} (hE : MeasurableSet E) :
    signedIntegral S X Eᶜ + signedIntegral S X E =
      mainGain 19 100 * bPair S X 2 - ∑' n, cost S X n := by
  unfold signedIntegral
  rw [sub_add_sub_comm, ← (lag_summable S X Eᶜ).tsum_add (lag_summable S X E),
    ← mul_add, ← mul_add, lag_balance X hE le_rfl]
  refine congrArg (_ - ·) (tsum_congr fun n => ?_)
  rw [← mul_add, ← mul_add, lag_balance X hE (by unfold gap; omega : 2 ≤ gap n)]
  rfl

theorem actual_minor_floor {S : ℝ} (hS : 0 < S) (hi : ∀ n, LinearInput S n)
    (hs : SmallShiftInput S) (E : ℕ → Set Torus) (hE : ∀ X, MeasurableSet (E X))
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun X => signedIntegral S X (E X) -
      constantTerm 19 100 (level (r X))) atTop (𝓝 0)) :
    ∀ᶠ X in atTop, -89304/100000 < signedIntegral S X (E X)ᶜ :=
  actual_floor hS hi hs (fun X => signed_balance S X (hE X)) hr hm

def cosine (h : ℕ) (t : Torus) : ℝ := (fourier (-(h:ℤ)) t).re
def test (t : Torus) : ℝ :=
  mainGain 19 100 * cosine 2 t - ∑' n, ell n * cosine (gap n) t

def power (X : ℕ) (t : Torus) : ℝ := ‖∑ p ∈ fullP X, fourier (p:ℤ) t‖^2

theorem power_int (X : ℕ) : Integrable (power X) haarAddCircle := by
  have hc : Continuous (power X) := by unfold power; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cos_le (h : ℕ) (t : Torus) : |cosine h t| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [fourier_apply,Circle.norm_coe]

theorem tail_continuous : Continuous (fun t => ∑' n, ell n * cosine (gap n) t) := by
  apply continuous_tsum _ (arith_sum.div_const denom)
  · intro n t
    rw [Real.norm_eq_abs,abs_mul, abs_of_nonneg (ell_nonneg _)]
    exact (mul_le_of_le_one_right (ell_nonneg _) (cos_le _ _)).trans (ell_le n)
  intro n
  exact continuous_const.mul (Complex.continuous_re.comp (fourier _).continuous)

theorem test_continuous : Continuous test :=
  (continuous_const.mul (Complex.continuous_re.comp (fourier _).continuous)).sub tail_continuous

theorem cos_int (X h : ℕ) {E : Set Torus} (hE : MeasurableSet E) :
    Integrable (fun t => cosine h t * E.indicator (power X) t) haarAddCircle := by
  have hc : Continuous (cosine h) := Complex.continuous_re.comp (fourier _).continuous
  exact ((power_int X).indicator hE).bdd_mul (c := 1) hc.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa using cos_le h t)

theorem lag_integral (X h : ℕ) {E : Set Torus} (hE : MeasurableSet E) :
    lag X E h = ∫ t, cosine h t * E.indicator (power X) t ∂haarAddCircle := by
  have hi : Integrable (energy X) haarAddCircle := by
    unfold energy
    exact integrable_finsetSum' _ fun _ _ => integrable_finsetSum' _ fun _ _ =>
      (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold lag fourierCoeff
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm ((hi.indicator hE).fourier_smul _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ E
  · dsimp only
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,energy_eq,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [power,cosine, -Complex.ofReal_pow]
  simp [ht]

theorem signed_integral_eq (S : ℝ) (X : ℕ) {E : Set Torus} (hE : MeasurableSet E) :
    signedIntegral S X E =
      normFactor S X * ∫ t in E, test t * power X t ∂haarAddCircle := by
  let f := E.indicator (power X)
  let u (n : ℕ) (t : Torus) := ell n * (cosine (gap n) t * f t)
  have hi (n : ℕ) : Integrable (u n) haarAddCircle := (cos_int X _ hE).const_mul _
  have hf : Integrable f haarAddCircle := (power_int X).indicator hE
  have hb : Summable (fun n => ∫ t, ‖u n t‖ ∂haarAddCircle) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => _root_.norm_nonneg _)
      ?_ ((arith_sum.div_const denom).mul_right (∫ t, ‖f t‖ ∂haarAddCircle))
    intro n
    rw [← integral_const_mul]
    refine integral_mono (hi n).norm (hf.norm.const_mul _) fun t => ?_
    unfold u
    rw [norm_mul, norm_mul,Real.norm_eq_abs, abs_of_nonneg (ell_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul (ell_le n) (mul_le_of_le_one_left (_root_.norm_nonneg _) (cos_le _ _))
      (by positivity) ((ell_nonneg _).trans (ell_le n))
  have hu := hasSum_integral_of_summable_integral_norm hi hb
  have ht : Integrable (fun t => ∑' n, u n t) haarAddCircle := by
    have hc : Continuous (fun t => (∑' n, ell n * cosine (gap n) t) * power X t) :=
      tail_continuous.mul (by unfold power; fun_prop)
    have he := (hc.integrable_of_hasCompactSupport
      (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)).indicator hE
    refine he.congr (ae_of_all _ fun t => ?_)
    by_cases h : t ∈ E
    · simp only [Set.indicator_of_mem h,u,f,← tsum_mul_right,mul_assoc]
    simp [u,f,h]
  have he : (∫ t in E, test t * power X t ∂haarAddCircle) =
      mainGain 19 100 * lag X E 2 - ∑' n, ell n * lag X E (gap n) := by
    rw [← integral_indicator hE]
    have hp : E.indicator (fun t => test t * power X t) =
        fun t => mainGain 19 100 * (cosine 2 t * f t) - ∑' n, u n t := by
      funext t
      by_cases h : t ∈ E
      · simp only [Set.indicator_of_mem h,test,sub_mul,← tsum_mul_right,mul_assoc,u,f]
      simp [u,f,h]
    rw [hp, integral_sub ((cos_int X 2 hE).const_mul _) ht, integral_const_mul,
      ← hu.tsum_eq,lag_integral X 2 hE]
    congr 1
    refine tsum_congr fun n => ?_
    unfold u
    rw [integral_const_mul,lag_integral X _ hE]
  rw [he,mul_sub,← tsum_mul_left]
  unfold signedIntegral
  congr 1
  · ring
  · exact tsum_congr fun n => by ring

/-- The variable s is angular frequency in radians. -/
def near (x s : ℝ) : Torus := ((x + s / (2 * Real.pi) : ℝ) : Torus)

def center (a q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / q)

theorem center_pow (a : ℕ) {q : ℕ} (hq : 1 ≤ q) : center a q ^ q = 1 := by
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold center
  rw [← Complex.exp_nat_mul, show (q:ℂ) * (2 * Real.pi * Complex.I * a / q) =
      (a:ℂ) * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem center_norm (a q : ℕ) : ‖center a q‖ = 1 := by
  unfold center
  rw [Complex.norm_exp]
  simp [div_eq_mul_inv]

theorem arc_power (a : ℕ) {q X : ℕ} (hq : 1 ≤ q) (hX : 1 ≤ X) (s : ℝ) :
    ‖fullWave X q (fun b => center a q ^ b) s‖^2 =
      scale X ^ 2 * power X (near ((a:ℝ)/q) (s/X)) := by
  have he (p : ℕ) :
      center a q ^ p * kernel s ((p:ℝ)/X) =
        fourier (p:ℤ) (near ((a:ℝ)/q) (s/X)) := by
    have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx : (X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold near center kernel
    rw [fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  rw [root_phase (center_pow a hq), norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scale_nonneg X), mul_pow]
  simp only [power,he]

/-- The signed local limit on the exact window, in rescaled coordinates. -/
theorem rational_arc (a : ℕ) {q : ℕ} (hq : 1 ≤ q) (R : ℝ) :
    Tendsto (fun X : ℕ => ∫ s in Set.Ioc (-R) R,
      test (near ((a:ℝ)/q) (s/X)) * (scale X ^ 2 * power X (near ((a:ℝ)/q) (s/X)))) atTop
      (𝓝 (test (near ((a:ℝ)/q) 0) *
        ∫ s in Set.Ioc (-R) R, ‖profile q (fun b => center a q ^ b) s‖^2)) := by
  let F (s : ℝ) := test (near ((a:ℝ)/q) s)
  have hf : Continuous F := test_continuous.comp (by unfold near; fun_prop)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn test_continuous.continuousOn
  have hb (s) : |F s| ≤ C := by
    simpa only [Real.norm_eq_abs,F] using hC (near ((a:ℝ)/q) s) (Set.mem_univ _)
  have hw (b : ℕ) : ‖center a q ^ b‖ ≤ 1 := by rw [norm_pow,center_norm,one_pow]
  refine (fixed_arc_limit hq hw hf hb R).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  simp only [arc,arc_power a hq hX,F]

end RiemannResearch.Analysis.FMZPrimeBlocks
