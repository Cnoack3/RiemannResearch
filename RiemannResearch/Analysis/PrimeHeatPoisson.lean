import RiemannResearch.Analysis.PrimeHeatLaplace
import RiemannResearch.Analysis.PrimeHeatHarmonics
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shifted sampling on the positive half-line
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Sections 5 and 6.
The value at the origin is zero. Negative integer translates do not contribute.
-/
noncomputable section
open MeasureTheory Filter Set Asymptotics TopologicalSpace
open scoped FourierTransform Real Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def heatPulse (j h L : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then laplaceHeat j L w (h*x) else 0

private theorem pulse_near {j h L : ℝ} (hj : 0 < j) (hh : 0 < h) (hL : 0 < L)
    {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    ‖heatPulse j h L w x‖ ≤
      (√j / √π * Real.exp (2*j*L)) * √(h*x) / (√j*L)^2 := by
  unfold heatPulse
  split
  next hx =>
    have ht : 0 < h*x := by positivity
    rw [split_heat hj ht,norm_mul,norm_mul,norm_div,norm_div,
      Complex.norm_exp,Complex.norm_exp]
    simp only [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.sub_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,mul_zero,sub_zero,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
      zero_mul,add_zero]
    have hc : 0 ≤ j + heatOffset j + w.re := by unfold heatOffset; positivity
    have hp : 0 < (√j*L)^2 / (h*x) := by positivity
    have he : Real.exp (-(j + heatOffset j + w.re)*(h*x) - (√j*L)^2/(h*x)) ≤
        h*x / (√j*L)^2 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ -((√j*L)^2/(h*x)) by
        linarith only [mul_nonneg hc ht.le])).trans ?_
      rw [Real.exp_neg]
      conv_rhs => rw [← inv_div]
      exact inv_anti₀ hp ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt ht.le]
  next => simp only [norm_zero]; positivity

private theorem pulse_continuous {j h L : ℝ} (hj : 0 < j) (hh : 0 < h) (hL : 0 < L)
    {w : ℂ} (hw : 0 < w.re) : Continuous (heatPulse j h L w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · apply continuousAt_const.congr (f := fun _ : ℝ => (0:ℂ))
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [heatPulse,not_lt.mpr hy.le]
  · have ht : Continuous (fun x : ℝ =>
        (√j / √π * Real.exp (2*j*L)) * √(h*x) / (√j*L)^2) := by fun_prop
    rw [ContinuousAt,show heatPulse j h L w 0 = 0 by simp [heatPulse]]
    apply squeeze_zero_norm (pulse_near hj hh hL hw)
    simpa using ht.tendsto 0
  · have hc : ContinuousAt (fun y => laplaceHeat j L w (h*y)) x := by
      unfold laplaceHeat heatWeight
      have ha : h*x / j ≠ 0 := by positivity
      have hb : √(π*(h*x/j)) ≠ 0 := by positivity
      fun_prop
    apply hc.congr
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [heatPulse,if_pos hy]

private theorem pulse_decay {j h : ℝ} (hj : 0 < j) (hh : 0 < h) (L : ℝ)
    {w : ℂ} (hw : 0 < w.re) :
    heatPulse j h L w =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  let c := (heatOffset j + w.re)*h
  have hc : 0 < c := by unfold c heatOffset; positivity
  refine Asymptotics.IsBigO.of_bound (2 / c^2 / √(π*(h/j))) ?_
  filter_upwards [(isCompact_Icc (a := (-1:ℝ)) (b := 1)).compl_mem_cocompact] with x hxx
  have hx : 1 ≤ |x| := by
    by_contra! h
    exact hxx (abs_le.mp h.le)
  rw [heatPulse,Real.norm_eq_abs,Real.rpow_neg (abs_nonneg x),Real.rpow_two,sq_abs]
  split
  next hx' =>
    rw [abs_of_pos hx'] at hx
    rw [laplaceHeat,norm_mul,Complex.norm_exp,Complex.norm_real,
      Real.norm_of_nonneg (heatWeight_nonneg _ _ _)]
    rw [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,show -(heatOffset j + w.re)*(h*x) = -(c*x) by
        unfold c; ring]
    have he : Real.exp (-(c*x)) ≤ 2 / (c*x)^2 := by
      have he := Real.pow_div_factorial_le_exp _ (mul_pos hc hx').le 2
      norm_num [Nat.factorial] at he
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      field_simp
      linarith
    have hk : heatWeight (h*x) (h*x/j) L ≤ 1 / √(π*(h/j)) := by
      unfold heatWeight
      refine (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (Real.sqrt_nonneg _)).trans ?_
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right hh.le hx) hj.le)
          Real.pi_pos.le))
    refine (mul_le_mul he hk (heatWeight_nonneg _ _ _) (by positivity)).trans_eq ?_
    rw [abs_of_nonneg (by positivity)]
    field_simp
  next => rw [norm_zero]; positivity

theorem fourier_heatPulse {j h L : ℝ} (hj : 0 < j) (hh : 0 < h) (hL : 0 < L)
    {w : ℂ} (hw : 0 < w.re) (l : ℤ) :
    𝓕 (heatPulse j h L w) (l:ℝ) =
      let z := heatNode (2*π/h) w l
      (deriv (inverseHeat j) z * Complex.exp (-(L:ℂ)*inverseHeat j z)) / h := by
  let z := heatNode (2*π/h) w l
  have hz : 0 < z.re := by simpa [z] using hw
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : (fun x : ℝ => Complex.exp (↑(-2*π*x*(l:ℝ)) * Complex.I) • heatPulse j h L w x) =
      (Ioi (0:ℝ)).indicator (fun x => laplaceHeat j L z (h*x)) := by
    funext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),smul_eq_mul,heatPulse,if_pos hx,
        laplaceHeat,laplaceHeat,← mul_assoc,← Complex.exp_add]
      congr 2
      dsimp [z,heatNode]
      push_cast
      field_simp
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),heatPulse,if_neg hx,smul_zero]
  rw [Real.fourier_real_eq_integral_exp_smul,he,integral_indicator measurableSet_Ioi,
    integral_comp_mul_left_Ioi _ _ hh,mul_zero,laplace_heat_eq hj hL hz,Complex.real_smul]
  dsimp only [z]
  rw [Complex.ofReal_inv,div_eq_inv_mul _ (h:ℂ)]

/-- Absolute convergence holds for every positive log coordinate and every
tilt in the right half-plane, before the primes are summed. -/
theorem fourier_heat_summable {j h L : ℝ} (hj : 0 < j) (hh : 0 < h) (hL : 0 < L)
    {w : ℂ} (hw : 0 < w.re) :
    Summable (fun l : ℤ => 𝓕 (heatPulse j h L w) (l:ℝ)) := by
  have hs := summable_heat_mass hj (show 0 < 2*π/h by positivity) hw
    (fun s => Real.exp (-L*s.re)) (fun _ => (Real.exp_pos _).le)
  have ht : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      Real.exp (-L*s.re) * (s.re - 2)^4 ≤ C := by
    refine ⟨24/L^4, by positivity, ?_⟩
    intro s he
    have hp : 0 ≤ s.re := by linarith
    have hk := Real.pow_div_factorial_le_exp _ (mul_nonneg hL.le hp) 4
    norm_num [Nat.factorial,mul_pow] at hk
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_self s.re (by norm_num : (0:ℝ) ≤ 2)) 4
    linarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ L^4 by positivity),hk]
  apply Summable.of_norm_bounded ((hs ht).div_const h)
  intro l
  rw [fourier_heatPulse hj hh hL hw]
  dsimp only
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hh.le,norm_mul,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le
    (inverseHeat_deriv_le hj (by rwa [heatNode_re]))) hh.le

open ContinuousMap in
theorem heat_poisson {j h a L : ℝ} (hj : 0 < j) (hh : 0 < h) (ha : 0 < a) (ha' : a < 1)
    (hL : 0 < L) {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun r : ℕ => laplaceHeat j L w (h*((r:ℝ)+a)))
      (∑' l : ℤ, 𝓕 (heatPulse j h L w) (l:ℝ) * samplingPhase a l) := by
  have hs := fourier_heat_summable hj hh hL hw
  let f : C(ℝ, ℂ) := ⟨_,pulse_continuous hj hh hL hw⟩
  have hb : 1 < (2:ℝ) := by norm_num
  have ht : ∀ K : Compacts ℝ, Summable fun n : ℤ =>
      ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow hb)
      ((isBigO_norm_restrict_cocompact f zero_lt_two (pulse_decay hj hh L hw) K).comp_tendsto
        Int.tendsto_coe_cofinite)
  have hsum : Summable (fun l : ℤ => heatPulse j h L w (a+l)) :=
    (hasSum_apply (summable_of_locally_summable_norm ht).hasSum a).summable
  have hi : Function.Injective (fun r : ℕ => (r:ℤ)) := Int.ofNat_injective
  have he : (fun r : ℕ => laplaceHeat j L w (h*((r:ℝ)+a))) =
      (fun r : ℕ => heatPulse j h L w (a + ((r:ℤ):ℝ))) := by
    funext r
    simp only [Int.cast_natCast,heatPulse,add_comm a,if_pos (by positivity : 0 < (r:ℝ) + a)]
  have hp : Function.support (fun l : ℤ => heatPulse j h L w (a+l)) ⊆
      Set.range (fun r : ℕ => (r:ℤ)) := by
    intro n hn
    by_cases h : 0 ≤ n
    · exact ⟨n.toNat,Int.toNat_of_nonneg h⟩
    have hl : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact False.elim (hn (if_neg (by linarith : ¬ 0 < a + n)))
  rw [he]
  convert! (hsum.comp_injective hi).hasSum using 1
  symm
  change (∑' r : ℕ, heatPulse j h L w (a + ((r:ℤ):ℝ))) = _
  rw [hi.tsum_eq hp,Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (pulse_continuous hj hh hL hw) hb (pulse_decay hj hh L hw) hs]
  apply tsum_congr
  intro l
  rw [fourier_coe_apply,samplingPhase]
  push_cast
  congr 2
  ring

#print axioms heat_poisson
end RiemannResearch.Analysis.PrimeRuns
