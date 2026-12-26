import RiemannResearch.RH.PrimeCellNormalization
import RiemannResearch.RH.ParetoMellinIsometry
import RiemannResearch.Analysis.OrdinateFourierRigidity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Fourier kernel of the prime-cell subspace

Source: the user's proposed transport of the sine process. The initial
projection is onto normalized prime-cell indicators. Its Fourier kernel
has a strict deficit even after normalizing the diagonal.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.PrimeCell

/-- Unnormalized Fourier coefficient on one reciprocal prime cell.
The ambient angular convention here is exp(2π i x u). -/
def wave (x u : ℝ) := Complex.exp (((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I)

def waveCell (x : ℝ) (j : ℕ) := ∫ u in cell (prime j), wave x u

theorem waveCell_norm (x : ℝ) (j : ℕ) : ‖waveCell x j‖ ≤ mass j := by
  unfold waveCell
  have hv : volume (cell (prime j)) < ⊤ := by simp [cell, Real.volume_Ioc]
  refine (norm_setIntegral_le_of_norm_le_const hv (C := 1) ?_).trans ?_
  · intro u _
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  · rw [one_mul, cell_mass]

theorem sum_mass : Summable mass :=
  Summable.of_nonneg_of_le (fun j => (mass_pos j).le) mass_le paretoWeight_hasSum.summable

theorem wave_summable (x : ℝ) : Summable (waveCell x) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (waveCell_norm x) sum_mass)

def intensity (x : ℝ) := ∑' j, ‖waveCell x j‖ ^ 2 / mass j

theorem intensity_term (x : ℝ) (j : ℕ) :
    ‖waveCell x j‖ ^ 2 / mass j ≤ mass j := by
  rw [div_le_iff₀ (mass_pos j), ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (waveCell_norm x j) _

theorem intensity_le (x : ℝ) : intensity x ≤ ∑' j, mass j := by
  have h := Summable.of_nonneg_of_le
    (fun j => div_nonneg (sq_nonneg _) (mass_pos j).le) (intensity_term x) sum_mass
  exact h.tsum_le_tsum (intensity_term x) sum_mass

theorem waveCell_zero (j : ℕ) : waveCell 0 j = (mass j : ℂ) := by
  simp [waveCell, wave, cell_mass]

theorem intensity_zero : intensity 0 = ∑' j, mass j := by
  unfold intensity
  apply tsum_congr
  intro j
  rw [waveCell_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    pow_two, mul_div_cancel_right₀ _ (mass_pos j).ne']

theorem mass_half : (∑' j, mass j) ≤ 1 / 2 := by
  have he : ∀ j, mass j ≤ paretoWeight (j+1) := by
    intro j
    have hj : j + 2 ≤ prime j := by
      induction j with
      | zero => exact (isPrime 0).two_le
      | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (increasing (Nat.lt_succ_self j)))
    have h' : (j : ℝ) + 2 ≤ prime j := by exact_mod_cast hj
    unfold mass paretoWeight
    push_cast
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have h := paretoWeight_hasSum.summable
  refine (sum_mass.tsum_le_tsum he (h.comp_injective Nat.succ_injective)).trans ?_
  have ht := h.tsum_eq_zero_add
  rw [paretoWeight_tsum, show paretoWeight 0 = 1/2 by norm_num [paretoWeight]] at ht
  linarith

private theorem im_cell (j : ℕ) :
    (waveCell 1 j).im = ∫ u in cell (prime j), Real.sin (2 * Real.pi * u) := by
  have h : Continuous (wave 1) := by unfold wave; fun_prop
  have hi : IntegrableOn (wave 1) (cell (prime j)) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := integral_im hi
  change (∫ u in cell (prime j), (wave 1 u).im) = (waveCell 1 j).im at he
  rw [← he]
  simp only [wave, mul_one, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Complex.add_im, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, zero_add]

private theorem im_nonneg (j : ℕ) : 0 ≤ (waveCell 1 j).im := by
  rw [im_cell]
  apply setIntegral_nonneg (show MeasurableSet (cell (prime j)) from measurableSet_Ioc)
  intro u hu
  have hp : (2 : ℝ) ≤ prime j := by exact_mod_cast (isPrime j).two_le
  have hl : 0 < u := lt_trans (by positivity : 0 < 1 / (prime j + 1 : ℝ)) hu.1
  have hu' : u ≤ 1/2 := hu.2.trans (one_div_le_one_div_of_le (by norm_num) hp)
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le])

theorem im_first : (waveCell 1 0).im = 1 / (4 * Real.pi) := by
  rw [im_cell, prime, Nat.nth_prime_zero_eq_two, cell]
  push_cast
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ)/(2+1) ≤ 1/2),
    intervalIntegral.integral_comp_mul_left Real.sin (by positivity : (2:ℝ)*Real.pi ≠ 0),
    integral_sin, smul_eq_mul,
    show 2 * Real.pi * (1 / (2 + 1)) = Real.pi - Real.pi / 3 by ring,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_pi]
  ring

/-- Even after an isometry on the prime cells, the separation-one
inner product has a strictly positive imaginary part before gauging. -/
theorem separation_one : 1 / (4 * Real.pi) ≤ (∑' j, waveCell 1 j).im := by
  rw [Complex.im_tsum (wave_summable 1), ← im_first]
  have h : Summable (fun j => (waveCell 1 j).im) :=
    Summable.of_nonneg_of_le im_nonneg (fun j =>
      (le_abs_self _).trans (Complex.abs_im_le_norm _)) (wave_summable 1).norm
  exact h.le_tsum 0 (fun i _ => im_nonneg i)

/-- Fourier kernel of the initial support of the normalized operator. -/
def sourceKernel (x y : ℝ) : ℂ :=
  ∑' j, waveCell x j * star (waveCell y j) / (mass j : ℂ)

theorem source_zero (x : ℝ) : sourceKernel x 0 = ∑' j, waveCell x j := by
  apply tsum_congr
  intro j
  simp only [waveCell_zero, Complex.star_def, Complex.conj_ofReal]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (mass_pos j).ne')

theorem source_diagonal (x : ℝ) : sourceKernel x x = (intensity x : ℂ) := by
  rw [intensity, Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]

theorem intensity_pos : 0 < intensity 0 ∧ 0 < intensity 1 := by
  constructor
  · rw [intensity_zero]
    exact (mass_pos 0).trans_le (sum_mass.le_tsum 0 (fun j _ => (mass_pos j).le))
  · have hl : 0 < ‖waveCell 1 0‖ := by
      have hp : 0 < (waveCell 1 0).im := by rw [im_first]; positivity
      exact hp.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hs := Summable.of_nonneg_of_le (fun j => div_nonneg (sq_nonneg _) (mass_pos j).le)
      (intensity_term 1) sum_mass
    exact (div_pos (sq_pos_of_pos hl) (mass_pos 0)).trans_le
      (hs.le_tsum 0 (fun j _ => div_nonneg (sq_nonneg _) (mass_pos j).le))

/-- The unit-diagonal two-point determinant remains separated from
the sine determinant 1 at an integer separation. -/
theorem normalized_pair_deficit :
    1 - ‖sourceKernel 1 0‖ ^ 2 / (intensity 0 * intensity 1) ≤
      1 - 1 / (4 * Real.pi ^ 2) := by
  obtain ⟨h0, h1⟩ := intensity_pos
  have hle : intensity 0 * intensity 1 ≤ 1/4 := by
    have hl := (intensity_le 0).trans mass_half
    have hr := (intensity_le 1).trans mass_half
    nlinarith [mul_le_mul hl hr h1.le (by norm_num)]
  have hn : 1 / (4 * Real.pi) ≤ ‖sourceKernel 1 0‖ := by
    rw [source_zero]
    exact separation_one.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  apply sub_le_sub_left
  calc
    _ = (1 / (4 * Real.pi)) ^ 2 / (1 / 4) := by field_simp
    _ ≤ ‖sourceKernel 1 0‖ ^ 2 / (1 / 4) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hn 2) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle

/-- Density of the adjoint applied to a vector in the prime space.
The complex value records two real Fourier tests at once. -/
def dualValue (w : ThresholdHilbert) (n : ℕ) : ℂ :=
  if n.Prime then (inner ℝ w (actualPrimeGenerator n) : ℂ) else 0

def dualBand (w : ThresholdHilbert) (u : ℝ) : ℂ :=
  dualValue w ⌊1 / u⌋₊

theorem dualBand_mem (w : ThresholdHilbert) :
    MemLp (dualBand w) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  refine MemLp.of_bound ?_ ‖w‖ (Eventually.of_forall fun u => ?_)
  · exact ((measurable_of_countable (dualValue w)).comp
      ((measurable_const.div measurable_id).nat_floor)).aestronglyMeasurable
  · unfold dualBand dualValue
    split_ifs with hp
    · rw [Complex.norm_real]
      have hg := raw_norm (Nat.count Nat.Prime ⌊1 / u⌋₊)
      rw [raw, prime, Nat.nth_count hp] at hg
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hg)
    · simp

theorem dualBand_cell (w : ThresholdHilbert) (j : ℕ) {u : ℝ} (hu : u ∈ cell (prime j)) :
    dualBand w u = (inner ℝ w (raw j) : ℂ) := by
  have hp : (0:ℝ) < prime j := by exact_mod_cast (isPrime j).pos
  have hu' : 0 < u := lt_trans (by positivity : 0 < 1 / (prime j + 1 : ℝ)) hu.1
  have hn : ⌊1 / u⌋₊ = prime j := by
    apply Nat.floor_eq_on_Ico
    constructor
    · exact (le_div_iff₀ hu').mpr (by linarith [(le_div_iff₀ hp).mp hu.2])
    · have hpos : (0:ℝ) < prime j + 1 := by positivity
      have ht : 1 / (prime j + 1 : ℝ) < u := hu.1
      apply (div_lt_iff₀ hu').mpr
      linarith [(div_lt_iff₀ hpos).mp ht]
  rw [dualBand, hn, dualValue, if_pos (isPrime j), raw]

open Zeta23 in
/-- Rigidity for A itself in weak form. If all positive ordinate readings
of the adjoint density vanish, no component in the prime span survives. -/
theorem dual_rigidity
    {w : ThresholdHilbert} (hw : w ∈ primeSpace)
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      (∫ u in Ioc (0:ℝ) 1, dualBand w u *
        Complex.exp (((-2 * Real.pi * ρ.im * u : ℝ) : ℂ) * Complex.I)) = 0) :
    w = 0 := by
  have h := RiemannResearch.Analysis.OrdinateRigidity.unit_band _ (dualBand_mem w) hz
  have hv (j : ℕ) : inner ℝ w (raw j) = 0 := by
    have hi : cell (prime j) ⊆ Ioc (0:ℝ) 1 := by
      intro u hu
      have hp : (1:ℝ) ≤ prime j := by exact_mod_cast (isPrime j).pos
      exact ⟨lt_trans (by positivity : 0 < 1 / (prime j + 1 : ℝ)) hu.1,
        hu.2.trans (one_div_le_one_div_of_le (by norm_num) hp |>.trans (by norm_num))⟩
    have he : ∀ᵐ u ∂volume.restrict (cell (prime j)), dualBand w u = 0 :=
      ae_mono (Measure.restrict_mono hi le_rfl) h
    have hm : volume (cell (prime j)) ≠ 0 := by
      intro h0
      have e := cell_mass j
      rw [Measure.real, h0, ENNReal.toReal_zero] at e
      exact (mass_pos j).ne e
    have hn : (volume.restrict (cell (prime j))) ≠ 0 := by
      simpa using hm
    let _ : NeZero (volume.restrict (cell (prime j))) := ⟨hn⟩
    obtain ⟨u,hu,he'⟩ := (he.and (ae_restrict_mem (show MeasurableSet (cell (prime j))
      from measurableSet_Ioc))).exists
    exact Complex.ofReal_eq_zero.mp ((dualBand_cell w j he').symm.trans hu)
  have hs : primeSpace ≤ LinearMap.ker (innerSL ℝ w).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℝ w).isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact hv j
  have ht : inner ℝ w w = 0 := hs hw
  exact inner_self_eq_zero.mp ht

open Zeta23 in
/-- The same measurements formed from Mellin L² inner products separate the
prime span. This does not evaluate an L² representative at a zeta zero. -/
theorem mellin_dual_rigidity {w : ThresholdHilbert} (hw : w ∈ primeSpace)
    (hz : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      (∫ u in Ioc (0:ℝ) 1, (if (⌊1 / u⌋₊).Prime then
        inner ℂ (paretoMellinLogFourier w)
          (paretoMellinLogFourier (actualPrimeGenerator ⌊1 / u⌋₊)) else 0) *
        Complex.exp (((-2 * Real.pi * ρ.im * u : ℝ) : ℂ) * Complex.I)) = 0) :
    w = 0 := by
  apply dual_rigidity hw
  intro ρ hρ hp
  simpa only [dualBand, dualValue, paretoMellinLogFourier_inner] using hz ρ hρ hp

end RiemannResearch.RH.Pareto.PrimeCell
