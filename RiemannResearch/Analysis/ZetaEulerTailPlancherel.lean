import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! On a dyadic height block the Euler summation remainder is the ordinary
Fourier transform of a decaying sawtooth in log coordinates. Plancherel
bounds the complete Fourier mass, including all jumps at integer arguments. -/
noncomputable section
open MeasureTheory Set Complex FourierTransform
namespace RiemannResearch.Analysis

private def eulerSaw (x : ℝ) : ℂ := ((⌊x⌋ : ℤ) : ℂ) + 1/2 - (x:ℂ)

private theorem eulerSaw_norm (x : ℝ) : ‖eulerSaw x‖ ≤ 1/2 := by
  have h : eulerSaw x = (( (⌊x⌋ : ℝ) + 1/2 - x : ℝ) : ℂ) := by
    unfold eulerSaw; push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

private def eulerLogData (N : ℕ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi (Real.log N)).indicator (fun v => eulerSaw (Real.exp v) * (Real.exp (-σ*v):ℂ))

private theorem eulerLogData_measurable (N : ℕ) (σ : ℝ) : Measurable (eulerLogData N σ) := by
  unfold eulerLogData eulerSaw
  apply Measurable.indicator _ measurableSet_Ioi
  have hmono : Monotone (fun v : ℝ => (⌊Real.exp v⌋ : ℝ)) := by
    intro a b hab
    change (⌊Real.exp a⌋ : ℝ) ≤ (⌊Real.exp b⌋ : ℝ)
    exact_mod_cast Int.floor_mono (Real.exp_le_exp.mpr hab)
  have hfl : Measurable (fun v : ℝ => ((⌊Real.exp v⌋ : ℤ) : ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.measurable.comp hmono.measurable
  exact ((hfl.add_const _).sub (by fun_prop)).mul (by fun_prop)

private theorem eulerLogData_bound (N : ℕ) (σ v : ℝ) :
    ‖eulerLogData N σ v‖ ≤ (Ioi (Real.log N)).indicator (fun z => (1/2)*Real.exp (-σ*z)) v := by
  by_cases h : v∈Ioi (Real.log (N:ℝ))
  · simp only [eulerLogData,indicator_of_mem h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (eulerSaw_norm _) (Real.exp_pos _).le
  · simp [eulerLogData,h]

private theorem eulerLog_sq_bound (N : ℕ) (σ v : ℝ) :
    ‖eulerLogData N σ v‖ ^ 2 ≤
      (Ioi (Real.log N)).indicator (fun z => (1 / 4) * Real.exp ((-(2 * σ)) * z)) v := by
  by_cases h : v∈Ioi (Real.log (N:ℝ))
  · have hb := eulerLogData_bound N σ v
    rw [indicator_of_mem h] at hb ⊢
    calc
      _ ≤ ((1/2)*Real.exp (-σ*v))^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (1/4)*Real.exp ((-(2*σ))*v) := by
        rw [mul_pow, sq (Real.exp _), ←Real.exp_add]
        ring_nf
  · simp [eulerLogData,h]

private theorem eulerLogData_L1L2 (N : ℕ) {σ : ℝ} (hσ : 0<σ) :
    Integrable (eulerLogData N σ) ∧ MemLp (eulerLogData N σ) 2 := by
  have h1 := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) (Real.log N)).const_mul (1 / 2))
  have h2 := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi (show -(2 * σ) < 0 by linarith) (Real.log N)).const_mul (1 / 4))
  have hm := (eulerLogData_measurable N σ).aestronglyMeasurable (μ:=volume)
  constructor
  · refine h1.mono' hm (ae_of_all _ ?_)
    intro v
    exact eulerLogData_bound N σ v
  · apply (memLp_two_iff_integrable_sq_norm hm).2
    apply h2.mono' (hm.norm.pow 2)
    apply ae_of_all; intro v
    change ‖(‖eulerLogData N σ v‖ ^ 2 : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖eulerLogData N σ v‖)]
    exact eulerLog_sq_bound N σ v

private theorem eulerLogData_energy_precise (N : ℕ) {σ : ℝ} (hs : 0 < σ) :
    (∫ v, ‖eulerLogData N σ v‖ ^ 2) ≤
      (1 / 4) * (Real.exp (-(2 * σ) * Real.log (N : ℝ)) / (2 * σ)) := by
  have hi := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi (show -(2 * σ) < 0 by linarith) (Real.log N)).const_mul (1 / 4))
  have hz := (memLp_two_iff_integrable_sq_norm (eulerLogData_measurable N σ).aestronglyMeasurable).1 (eulerLogData_L1L2 N hs).2
  apply (integral_mono hz hi (eulerLog_sq_bound N σ)).trans
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_Ioi (show -(2*σ)<0 by linarith)]
  exact le_of_eq (by ring)

private theorem eulerLogData_energy {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (∫ v, ‖eulerLogData N σ v‖^2) ≤ (1/4)/(N:ℝ) := by
  have hs : 0<σ := by linarith
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hp : 0<(N:ℝ) := zero_lt_one.trans_le hn
  apply (eulerLogData_energy_precise N hs).trans
  have hnlog := Real.log_nonneg hn
  have he : Real.exp (-(2*σ)*Real.log (N:ℝ)) ≤ (N:ℝ)⁻¹ := calc
    _ ≤ Real.exp (-Real.log (N:ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤2*σ-1 by linarith) hnlog])
    _ = _ := by rw [Real.exp_neg,Real.exp_log hp]
  have hs1 : 1≤2*σ := by linarith
  have hs2 : 0<2*σ := by linarith
  have hdiv : Real.exp (-(2*σ)*Real.log (N:ℝ))/(2*σ) ≤ (N:ℝ)⁻¹ := by
    apply (div_le_iff₀ hs2).2
    exact he.trans (le_mul_of_one_le_right (inv_nonneg.mpr hp.le) hs1)
  calc
    _ = (1/4)*(Real.exp (-(2*σ)*Real.log (N:ℝ))/(2*σ)) := by ring
    _ ≤ (1/4)*(N:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := by ring

private theorem eulerLog_fourier {N : ℕ} (hN : 1 ≤ N) (σ t : ℝ) :
    (∫ x in Ioi (N:ℝ), eulerSaw x / (x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1)) =
      𝓕 (eulerLogData N σ) (t/(2*Real.pi)) := by
  let F := fun x : ℝ => eulerSaw x / (x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1)
  let D := Ioi (Real.log (N:ℝ))
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have him : Real.exp '' D = Ioi (N:ℝ) := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      change (N:ℝ)<Real.exp y
      rw [←Real.exp_log hp]; exact Real.exp_lt_exp.mpr hy
    · intro hx
      change (N:ℝ)<x at hx
      exact ⟨Real.log x,Real.log_lt_log hp hx,Real.exp_log (hp.trans hx)⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul (s:=D) (f:=Real.exp)
    measurableSet_Ioi (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
  rw [him] at hsub
  rw [Real.fourier_eq']
  have hh (v : ℝ) : |Real.exp v| • F (Real.exp v) =
      Complex.exp (((-2*Real.pi*inner ℝ v (t/(2*Real.pi)) : ℝ):ℂ)*I) •
       (eulerSaw (Real.exp v) * (Real.exp (-σ*v):ℂ)) := by
    have hr : (-2*Real.pi*inner ℝ v (t/(2*Real.pi)) : ℝ) = -v*t := by
      rw [Real.inner_apply]; field_simp [Real.pi_ne_zero]
    rw [hr,abs_of_pos (Real.exp_pos _), Complex.real_smul,smul_eq_mul]
    have hl : Complex.log ((Real.exp v : ℝ):ℂ) = (v:ℂ) := by
      rw [←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    dsimp only [F]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),hl,
      div_eq_mul_inv,←Complex.exp_neg,Complex.ofReal_exp,Complex.ofReal_exp]
    push_cast
    calc
      _ = eulerSaw (Real.exp v) * (Complex.exp (v:ℂ)*Complex.exp (-((v:ℂ)*((σ:ℂ)+(t:ℂ)*I+1)))) := by ring
      _ = eulerSaw (Real.exp v) * (Complex.exp ((-(v:ℂ)*(t:ℂ))*I)*Complex.exp (-(σ:ℂ)*(v:ℂ))) := by
        rw [←Complex.exp_add,←Complex.exp_add]; congr 2; ring
      _ = _ := by ring
  calc
    _ = ∫ v in D, |Real.exp v| • F (Real.exp v) := hsub
    _ = ∫ v, Complex.exp (((-2*Real.pi*inner ℝ v (t/(2*Real.pi)) : ℝ):ℂ)*I) • eulerLogData N σ v := by
      rw [←integral_indicator (s:=D) measurableSet_Ioi]
      apply integral_congr_ae; apply ae_of_all; intro v
      by_cases hv : v∈D
      · change v∈Ioi (Real.log (N:ℝ)) at hv
        simpa [D,eulerLogData,hv] using hh v
      · change v∉Ioi (Real.log (N:ℝ)) at hv
        simp [D,eulerLogData,hv]

private theorem eulerTail_dyadic_le_log_energy {N : ℕ} (hN : 1 ≤ N)
    {σ S : ℝ} (hσ : 0 < σ) (hS : 0 ≤ S) :
    (∫ t in S..2*S, ‖(∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2) ≤
      (2 * Real.pi) * (∫ v, ‖eulerLogData N σ v‖ ^ 2) := by
  let h := eulerLogData N σ
  let g := fun ξ : ℝ => ‖𝓕 h ξ‖^2
  have hp : 0<2*Real.pi := by positivity
  obtain ⟨h1,h2⟩ := eulerLogData_L1L2 N hσ
  have hm := Lp.memLp (𝓕 (h2.toLp h) : Lp ℂ 2 (volume : Measure ℝ))
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hg : Integrable g := hi.congr (by
    filter_upwards [fourier_toLp_ae_eq_of_integrable h1 h2] with ξ hξ
    simp only [g,h,hξ])
  have he : (∫ ξ, g ξ) = ∫ v, ‖eulerLogData N σ v‖ ^ 2 := integral_norm_sq_fourier_of_integrable h1 h2
  have hz : (∫ t in S..2*S, ‖(∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2) = ∫ t in S..2*S, g (t/(2*Real.pi)) := by
    apply intervalIntegral.integral_congr; intro t _
    change ‖(∫ x in Ioi (N:ℝ), eulerSaw x / (x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2 = _
    rw [eulerLog_fourier hN]
  rw [hz,intervalIntegral.integral_comp_div _ hp.ne']
  rw [intervalIntegral.integral_of_le (by apply div_le_div_of_nonneg_right _ hp.le; linarith)]
  have hu := setIntegral_le_integral hg (ae_of_all _ (fun ξ => sq_nonneg ‖𝓕 h ξ‖)) (s:=Ioc (S/(2*Real.pi)) (2*S/(2*Real.pi)))
  rw [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hu.trans_eq he) hp.le

/-- Finite dyadic Euler-tail energy at every positive real part. -/
theorem zetaEuler_tail_dyadic_L2_le_rpow {N : ℕ} (hN : 1 ≤ N)
    {σ S : ℝ} (hσ : 0 < σ) (hS : 0 ≤ S) :
    (∫ t in S..2*S, ‖(∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2) ≤
      (Real.pi / (4 * σ)) * (N : ℝ) ^ (-(2 * σ)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (eulerTail_dyadic_le_log_energy hN hσ hS).trans
  apply (mul_le_mul_of_nonneg_left (eulerLogData_energy_precise N hσ)
    (show 0 ≤ 2 * Real.pi by positivity)).trans_eq
  rw [Real.rpow_def_of_pos hn, mul_comm (Real.log (N : ℝ)) (-(2 * σ))]
  ring

/-- The dyadic Fourier mass is bounded even when N is smaller than S.
The upper bound is uniform for all abscissas at least one half. -/
theorem zetaEuler_tail_dyadic_L2_le {N : ℕ} (hN : 1 ≤ N) {σ S : ℝ} (hσ : 1 / 2 ≤ σ) (hS : 0 ≤ S) :
    (∫ t in S..2*S, ‖(∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2) ≤ (Real.pi/2)/(N:ℝ) := by
  apply (eulerTail_dyadic_le_log_energy hN (by linarith) hS).trans
  apply (mul_le_mul_of_nonneg_left (eulerLogData_energy hN hσ)
    (show 0 ≤ 2 * Real.pi by positivity)).trans_eq
  ring

/-- The physical Euler integral with bottom height S and a cutoff N≥S. -/
theorem exists_zetaEuler_tail_dyadic_L2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {σ S : ℝ},
    1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ S → S ≤ (N : ℝ) →
    (∫ t in S..2*S, ‖(∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(((σ:ℂ)+(t:ℂ)*I)+1))‖^2) ≤ C/S := by
  refine ⟨Real.pi/2,(by positivity),?_⟩
  intro N hN σ S hσ _ hS hSN
  have hSp := zero_lt_one.trans_le hS
  exact (zetaEuler_tail_dyadic_L2_le hN hσ hSp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hSp hSN)

/--
info: 'RiemannResearch.Analysis.exists_zetaEuler_tail_dyadic_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_zetaEuler_tail_dyadic_L2

end RiemannResearch.Analysis
