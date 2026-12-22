import RiemannResearch.Analysis.DyadicCircleLocalization
import RiemannResearch.Analysis.DyadicCircleMass
import RiemannResearch.Analysis.DyadicTentMultiplier
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.LogarithmicFejerKernel
import RiemannResearch.Analysis.DyadicSineTaper
import RiemannResearch.Analysis.DyadicCosineWindow
import RiemannResearch.Analysis.DyadicPhaseWindow
import RiemannResearch.Analysis.DyadicPhaseCoherence
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# A signed dyadic sine taper times a normalized circle tent

Source: user-provided argument, December 22, 2026. Use the actual Haar
response and keep repeated frequencies. No assumption about prime pairs
enters the coefficient calculation.
-/
noncomputable section
open MeasureTheory AddCircle Finset Real
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.DyadicTaperProduct
open FractionalFejer (Circle₁ polynomial)
open DyadicCircleMass (weight slots)
open MarkedFourierTail (tentTransform)
open ZeroOrdinate DyadicSineTaper DyadicCosineWindow DyadicPhaseWindow

def V (M d : ℕ) (b : ℝ) : Circle₁ → ℝ :=
  DyadicTentMultiplier.response haarAddCircle
    (DyadicTentMultiplier.kernel DyadicCircleMass.phase M d) b

theorem tent_mode {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) (k : ℤ) :
    (∫ z : Circle₁, (DyadicTentMultiplier.tent b 0 z : ℂ) * fourier (-k) z
      ∂haarAddCircle) = (tentTransform b k : ℂ) := by
  let f (z : Circle₁) := (DyadicTentMultiplier.tent b 0 z : ℂ) * fourier (-k) z
  let c := ((-2 * π * (k : ℝ) : ℝ) : ℂ) * Complex.I
  have hs : Function.support (TentFourierIntegral.tentIntegrand b c) ⊆
      Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
    (TentFourierIntegral.tentIntegrand_support_subset b c).trans
      (Set.Ioc_subset_Ioc (by linarith) hu)
  have he : (∫ z, f z ∂haarAddCircle) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 (-1 / 2 : ℝ) f]
    norm_num
  rw [← TentFourierIntegral.fourier_tent_eq_tentTransform b hb,
      TentFourierIntegral.fourier_tent_eq_split b hb,
      ← TentFourierIntegral.integral_tentIntegrand_eq_split b hb,
      ← intervalIntegral.integral_eq_integral_of_support_subset hs, he]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
  have hn := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := x) one_ne_zero).2
    (by rw [abs_one, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)
  change f x = TentFourierIntegral.tentIntegrand b c x
  unfold f DyadicTentMultiplier.tent TentFourierIntegral.tentIntegrand TentFourierIntegral.tent
  rw [dist_zero_left, hn, max_comm, fourier_coe_apply]
  congr 2
  unfold c
  push_cast
  ring

theorem shifted_mode {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) (k : ℤ) (x : Circle₁) :
    (∫ z : Circle₁, (DyadicTentMultiplier.tent b x z : ℂ) * fourier k z
      ∂haarAddCircle) = (tentTransform b k : ℂ) * fourier k x := by
  let f (z : Circle₁) := (DyadicTentMultiplier.tent b x z : ℂ) * fourier k z
  rw [← tent_mode hb hu, ← integral_mul_const]
  have hs : (∫ z, f z ∂haarAddCircle) = ∫ z, f (x - z) ∂haarAddCircle :=
    (integral_sub_left_eq_self f haarAddCircle x).symm
  rw [hs]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have ht : DyadicTentMultiplier.tent b x (x - z) = DyadicTentMultiplier.tent b 0 z := by
    simp [DyadicTentMultiplier.tent, dist_eq_norm]
  unfold f
  have he : fourier k (x - z) = fourier (-k) z * fourier k x := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, neg_smul,
      sub_eq_add_neg, add_comm, AddCircle.toCircle_add]
    simp
  dsimp only
  rw [ht, he, mul_assoc]

def modes (M d : ℕ) := slots M d ×ˢ slots M d

def diff (u : ℕ × ℕ) : ℤ := (u.1 : ℤ) - u.2

def ampV (M d : ℕ) (b : ℝ) (u : ℕ × ℕ) : ℝ :=
  weight M d u.1 * weight M d u.2 * tentTransform b (diff u)

theorem ampV_nonneg (M d : ℕ) (b : ℝ) (u : ℕ × ℕ) : 0 ≤ ampV M d b u := by
  apply mul_nonneg (mul_nonneg (DyadicCircleMass.weight_nonneg _ _ _)
    (DyadicCircleMass.weight_nonneg _ _ _))
  unfold tentTransform
  split <;> exact sq_nonneg _

theorem expansion (M d : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) (x : Circle₁) :
    (V M d b x : ℂ) = ∑ u ∈ modes M d, (ampV M d b u : ℂ) * fourier (diff u) x := by
  let a := weight M d
  let K := DyadicTentMultiplier.kernel DyadicCircleMass.phase M d
  let τ := DyadicTentMultiplier.tent b x
  have expand (z : Circle₁) : ((K z * τ z : ℝ) : ℂ) =
      ∑ u ∈ modes M d, ((a u.1 : ℂ) * a u.2) * ((τ z : ℂ) * fourier (diff u) z) := by
    have hc (w : ℂ) : ((‖w‖^2 : ℝ) : ℂ) = w * conj w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold K modes
    rw [Complex.ofReal_mul, DyadicCircleMass.kernel_eq, hc, sum_product]
    simp only [polynomial, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [diff, sub_eq_add_neg, fourier_add, fourier_neg, a]
    ring
  have hint (u : ℕ × ℕ) : Integrable (fun z : Circle₁ =>
      ((a u.1 : ℂ) * a u.2) * ((τ z : ℂ) * fourier (diff u) z)) haarAddCircle := by
    have ht : Continuous τ := by unfold τ DyadicTentMultiplier.tent; fun_prop
    have hf := (fourier (T := (1:ℝ)) (diff u)).continuous
    exact (((Complex.continuous_ofReal.comp ht).mul hf).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ((∫ z, K z * τ z ∂haarAddCircle : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun u _ => hint u)]
  apply sum_congr rfl
  intro u _
  unfold τ
  rw [integral_const_mul, shifted_mode hb hu]
  simp only [ampV, a, Complex.ofReal_mul, mul_assoc]

theorem ampV_sum (M d : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) :
    ∑ u ∈ modes M d, ampV M d b u = V M d b 0 := by
  apply Complex.ofReal_injective
  simpa using (expansion M d hb hu 0).symm

theorem V_nonneg (M d : ℕ) (b : ℝ) (x : Circle₁) : 0 ≤ V M d b x := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (by unfold DyadicTentMultiplier.kernel; positivity) (le_max_left _ _)

theorem normalizer {M : ℕ} (hM : 0 < M) (d : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) :
    b^2 ≤ ((d * (M - 1) + 1 : ℕ) : ℝ) * V M d b 0 := by
  have h := DyadicCircleMass.mass_lower hM d
  rw [DyadicCircleMass.mass] at h
  have hl : (∑ i ∈ slots M d, weight M d i ^ 2) * b^2 ≤ V M d b 0 := by
    rw [← ampV_sum M d hb hu, modes, sum_product, sum_mul]
    apply sum_le_sum
    intro i hi
    have hh := single_le_sum (f := fun j => ampV M d b (i,j))
      (fun j _ => ampV_nonneg M d b (i,j)) hi
    simpa [ampV, diff, tentTransform, sq] using hh
  calc
    b^2 = 1 * b^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (sq_nonneg b)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

theorem V_pos {M : ℕ} (hM : 0 < M) (d : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 2) :
    0 < V M d b 0 := by
  by_contra! he
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he))
    ((sq_pos_of_pos hb).trans_le (normalizer hM d hb.le hu))

theorem near {M : ℕ} (hM : 0 < M) (d : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 2)
    {x : Circle₁} (hx : ‖x‖ ≤ b / 2) : 1 / 2 ≤ V M d b x / V M d b 0 := by
  have hc : Continuous (DyadicTentMultiplier.kernel DyadicCircleMass.phase M d) := by
    have hp : Continuous DyadicCircleMass.phase := (fourier (T := (1:ℝ)) 1).continuous
    unfold DyadicTentMultiplier.kernel
    fun_prop
  have h := DyadicCircleLocalization.reflected_response hc
    (fun z => by unfold DyadicTentMultiplier.kernel; positivity)
    (DyadicCircleLocalization.kernel_even M d) hb x
  have ha : ‖x‖ / b ≤ 1 / 2 := (div_le_iff₀ hb).mpr (by linarith)
  apply (le_div_iff₀ (V_pos hM d hb hu)).mpr
  exact (mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2 ≤ 1 - ‖x‖ / b)
    (V_pos hM d hb hu).le).trans h

theorem far {M : ℕ} (hM : 0 < M) (d : ℕ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 2)
    (hm : 4 ≤ M * b) {x : Circle₁} (hx : 2 * b ≤ ‖x‖) :
    V M d b x / V M d b 0 ≤ ((d * (M - 1) + 1 : ℕ) : ℝ) * (1 / 8)^(2 * d) := by
  let K := DyadicTentMultiplier.kernel DyadicCircleMass.phase M d
  let τ := DyadicTentMultiplier.tent b x
  let r : ℝ := (1 / 8)^(2 * d)
  have hr : 0 ≤ r := by unfold r; positivity
  have hc : Continuous K := by
    have hp : Continuous DyadicCircleMass.phase := (fourier (T := (1:ℝ)) 1).continuous
    unfold K DyadicTentMultiplier.kernel
    fun_prop
  have ht : Continuous τ := by unfold τ DyadicTentMultiplier.tent; fun_prop
  have hi : (∫ z, τ z ∂haarAddCircle) = b^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simpa [τ, tentTransform] using shifted_mode hb.le hu 0 x
  have he : V M d b x ≤ r * b^2 := by
    rw [← hi, ← integral_const_mul]
    apply integral_mono (DyadicTentMultiplier.integrable_tent haarAddCircle hc b x)
      ((ht.const_mul r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro z
    change K z * τ z ≤ r * τ z
    by_cases hz : b ≤ dist x z
    · have hz0 : τ z = 0 := max_eq_left (sub_nonpos.mpr hz)
      simp [hz0]
    apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
    have hzb : b ≤ dist (0 : Circle₁) z := by
      have hy := dist_triangle x z 0
      rw [dist_zero_right, dist_comm z 0] at hy
      linarith
    apply DyadicTentMultiplier.kernel_bound (o := (0 : Circle₁)) hM
      (Circle.norm_coe _) (by rw [dist_zero_left]; exact FractionalFejer.four_mul_norm_le_chord z)
      (by norm_num : (0:ℝ) < 8)
    linarith [mul_le_mul_of_nonneg_left hzb (Nat.cast_nonneg M)]
  apply (div_le_iff₀ (V_pos hM d hb hu)).mpr
  apply he.trans
  rw [mul_comm _ r, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normalizer hM d hb.le hu) hr

def grid (n M d : ℕ) := nodes n ×ˢ modes M d

abbrev Node := (ℕ × ℕ) × (ℕ × ℕ)

def rate (j : Node) : ℝ := freq j.1 + (diff j.2 : ℝ)

def pay (n M d : ℕ) (θ h b c : ℝ) (j : Node) : ℂ :=
  coeff n θ h (2 * π * c) j.1 *
    (((ampV M d b j.2 / V M d b 0 : ℝ) : ℂ) * phase (diff j.2) (-(2 * π * c)))

def time (X : ℕ) (H : ℝ) (j : Node) := H + 2 * π * rate j / log X

theorem bandwidth {n M d : ℕ} {j : Node} (hj : j ∈ grid n M d) :
    |rate j| ≤ (n : ℝ) + ↑(d * (M - 1) : ℕ) := by
  simp only [grid, nodes, modes, slots, mem_product, mem_range] at hj
  have hz : |((j.1.1 : ℤ) - ↑(j.1.2 + 1 : ℕ)) + diff j.2| ≤
      (n : ℤ) + ↑(d * (M - 1) : ℕ) := by
    unfold diff
    rw [abs_le]
    constructor <;> omega
  unfold rate freq
  exact_mod_cast hz

theorem pay_sum {n M d : ℕ} {θ h b : ℝ} (c : ℝ) (hn : 0 < n)
    (hθ : (↑n + 1) * θ = π) (hp : 0 < θ) (ht : θ ≤ h) (hu : h ≤ π)
    (hc : cos h < 1) (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ∑ j ∈ grid n M d, ‖pay n M d θ h b c j‖ = 1 := by
  have hv := V_pos hM d hb hb'
  have ha : ∑ u ∈ modes M d, ampV M d b u / V M d b 0 = 1 := by
    rw [← sum_div, ampV_sum M d hb.le hb', div_self hv.ne']
  rw [grid, sum_product]
  simp only [pay, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (ampV_nonneg _ _ _ _) hv.le), ← mul_sum, ha]
  exact unit_budget _ hn hθ hp ht hu hc

theorem mix_product (n M d X a : ℕ) (θ h c H : ℝ) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1 / 2) :
    response (grid n M d) (pay n M d θ h b c) (time X H) (fun _ => H) a =
      response (nodes n) (coeff n θ h (2 * π * c)) (fun z => H + lag X z) (fun _ => H) a *
      (V M d b ↑(coord X a - c) / V M d b 0) := by
  let x := coord X a - c
  have hs (z u : ℕ × ℕ) :
      pay n M d θ h b c (z,u) * phase (log a) (time X H (z,u) - H) =
        (coeff n θ h (2 * π * c) z * phase (log a) (H + lag X z - H)) *
          ((ampV M d b u : ℂ) * fourier (diff u) (x : Circle₁) / (V M d b 0 : ℂ)) := by
    have he : phase (diff u) (-(2 * π * c)) * phase (log a) (time X H (z,u) - H) =
        phase (log a) (H + lag X z - H) * fourier (diff u) (x : Circle₁) := by
      unfold phase
      rw [fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [time, rate, lag, x, coord]
      push_cast
      ring
    unfold pay
    dsimp only
    rw [mul_assoc, mul_assoc _ (phase _ _), he, Complex.ofReal_div]
    ring
  have hm : mix (grid n M d) (pay n M d θ h b c)
      (fun j => phase (log a) (time X H j - H)) =
      mix (nodes n) (coeff n θ h (2 * π * c))
        (fun z => phase (log a) (H + lag X z - H)) *
        ((V M d b (x : Circle₁) / V M d b 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, expansion M d hb hu, sum_div]
    unfold mix grid
    rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    exact sum_congr rfl (fun u _ => hs z u)
  unfold response
  rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem half_wave {n : ℕ} {θ h x : ℝ} (hn : 0 < n)
    (hθ : (↑n + 1) * θ = π) (hp : 0 < θ)
    (hnx : (n : ℝ) * h ≤ π) (hx : |x| ≤ h / 2) :
    1 / 2 ≤ ‖wave n θ x / (mass n θ : ℂ)‖ ^ 2 := by
  let r := ((n : ℝ) + 1) / 2
  have h0 := mass_pos hn hθ hp
  have hl : mass n θ * cos (π / 4) ≤ (phase (-r) x * wave n θ x).re := by
    unfold mass wave
    rw [sum_mul, mul_sum, Complex.re_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hu : (↑(i+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi'
    have h1 : (1 : ℝ) ≤ ↑(i+1 : ℕ) := by exact_mod_cast Nat.succ_pos i
    have ha : |-r + ↑(i+1 : ℕ)| ≤ (n : ℝ) / 2 := by
      unfold r
      rw [abs_le]
      constructor <;> linarith
    have he : |(-r + ↑(i+1 : ℕ)) * x| ≤ π / 4 := by
      rw [abs_mul]
      exact (mul_le_mul ha hx (abs_nonneg _) (by positivity)).trans (by linarith)
    have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) he
    rw [cos_abs] at hc
    rw [mul_left_comm, ← phase_add, Complex.re_ofReal_mul]
    have hr (t : ℝ) : (phase t x).re = cos (t * x) := by
      simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
    rw [hr]
    exact mul_le_mul_of_nonneg_left hc (amp_pos hθ hp hi').le
  have hh := hl.trans (Complex.re_le_norm _)
  rw [norm_mul, phase_norm, one_mul, mul_comm] at hh
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have hh' := (le_div_iff₀ h0).mpr hh
  rw [cos_pi_div_four] at hh'
  have hs : (√2 / 2 : ℝ)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact hs.ge.trans (pow_le_pow_left₀ (by positivity) hh' 2)

theorem half_cos {h x : ℝ} (hu : h ≤ π) (hc : cos h < 1) (hx : |x| ≤ h / 2) :
    1 / 2 ≤ (cos x - cos h) / (1 - cos h) := by
  have h0 : 0 ≤ h / 2 := (abs_nonneg x).trans hx
  have h1 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hx
  rw [cos_abs] at h1
  have h2 : 0 ≤ cos (h / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have he : cos h = 2 * cos (h / 2)^2 - 1 := by
    rw [← cos_two_mul, mul_div_cancel₀ h (by norm_num : (2:ℝ) ≠ 0)]
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  nlinarith [mul_le_of_le_one_right h2 (cos_le_one (h / 2))]

theorem central {n M d : ℕ} {θ h x b : ℝ} (hn : 0 < n) (hθ : (↑n + 1) * θ = π)
    (hp : 0 < θ) (hu : h ≤ π) (hc : cos h < 1) (hnx : (n : ℝ) * h ≤ π)
    (hx : |x| ≤ h / 2) (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    {y : Circle₁} (hy : ‖y‖ ≤ b / 2) :
    1 / 8 ≤ (cos x - cos h) / (1 - cos h) * ‖wave n θ x / (mass n θ : ℂ)‖ ^ 2 *
      (V M d b y / V M d b 0) := by
  have hs := mul_le_mul (half_cos hu hc hx) (half_wave hn hθ hp hnx hx) (by norm_num)
    (le_trans (by norm_num) (half_cos hu hc hx))
  exact le_trans (by norm_num) (mul_le_mul hs (near hM d hb hb' hy) (by norm_num)
    (le_trans (by norm_num) hs))

/-- The translated phase is common on an entire fiber, so grouping costs nothing. -/
theorem grouped_budget {n M d : ℕ} {θ h b : ℝ} (c : ℝ) (hn : 0 < n)
    (hθ : (↑n + 1) * θ = π) (hp : 0 < θ) (ht : θ ≤ h) (hu : h ≤ π)
    (hc : cos h < 1) (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ∑ r ∈ (grid n M d).image rate,
      ‖∑ j ∈ (grid n M d).filter (fun j => rate j = r), pay n M d θ h b c j‖ = 1 := by
  have hB : 0 < budget n θ h := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc))
    (pow_pos (mass_pos hn hθ hp) 2)
  have hv := V_pos hM d hb hb'
  have hphase (j : Node) (hj : j ∈ grid n M d) :
      pay n M d θ h b c j = (‖pay n M d θ h b c j‖ : ℂ) * phase (rate j) (-(2 * π * c)) := by
    have ha := div_nonneg (raw_nonneg hn hθ hp ht hu j.1 (mem_product.mp hj).1) hB.le
    have hz := div_nonneg (ampV_nonneg M d b j.2) hv.le
    simp only [pay, coeff, rate, phase_add, norm_mul, phase_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hz, Complex.ofReal_mul]
    ring
  have hf (r : ℝ) :
      ‖∑ j ∈ (grid n M d).filter (fun j => rate j = r), pay n M d θ h b c j‖ =
        ∑ j ∈ (grid n M d).filter (fun j => rate j = r), ‖pay n M d θ h b c j‖ := by
    let J := (grid n M d).filter (fun j => rate j = r)
    have he : (∑ j ∈ J, pay n M d θ h b c j) =
        ((∑ j ∈ J, ‖pay n M d θ h b c j‖ : ℝ) : ℂ) * phase r (-(2 * π * c)) := by
      rw [Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hg, hr⟩ := mem_filter.mp hj
      exact (hphase j hg).trans (by rw [hr])
    rw [he, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun j _ => norm_nonneg _)]
  simp_rw [hf]
  rw [sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem rate hj)]
  exact pay_sum c hn hθ hp ht hu hc hM hb hb'

theorem central_response {n M d X a : ℕ} {θ h b c : ℝ} (H : ℝ) (hn : 0 < n)
    (hθ : (↑n + 1) * θ = π) (hp : 0 < θ) (hu : h ≤ π) (hc : cos h < 1)
    (hnx : (n : ℝ) * h ≤ π) (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (he : h = 2 * π * b) (hx : |coord X a - c| ≤ b / 2) :
    1 / 8 ≤ response (grid n M d) (pay n M d θ h b c) (time X H) (fun _ => H) a := by
  have ha : |2 * π * coord X a - 2 * π * c| ≤ h / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), he]
    linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * π)]
  have hn' : ‖((coord X a - c : ℝ) : Circle₁)‖ ≤ b / 2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := coord X a - c) one_ne_zero).2
      (by rw [abs_one]; linarith)]
    exact hx
  rw [mix_product n M d X a θ h c H hb.le hb', DyadicSineTaper.synthesis _ _ _ _ _ _ _ hθ]
  exact central hn hθ hp hu hc hnx ha hM hb hb' hn'

theorem sine_choice {h : ℝ} (hh : 0 < h) (hu : h ≤ π / 2) :
    let n := ⌈π / h⌉₊ - 1
    let θ := π / ((n : ℝ) + 1)
    0 < n ∧ (↑n + 1) * θ = π ∧ 0 < θ ∧ θ ≤ h ∧ (n : ℝ) * h < π := by
  intro n θ
  have hl : (2 : ℝ) ≤ π / h := (le_div_iff₀ hh).mpr (by linarith)
  have hq : 2 ≤ ⌈π / h⌉₊ := by exact_mod_cast hl.trans (Nat.le_ceil _)
  have hn : 0 < n := by unfold n; omega
  have he : (n : ℝ) + 1 = (⌈π / h⌉₊ : ℝ) := by
    exact_mod_cast (show n + 1 = ⌈π / h⌉₊ by unfold n; omega)
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨hn, mul_div_cancel₀ _ hpos.ne', div_pos pi_pos hpos, ?_, ?_⟩
  · apply (div_le_iff₀ hpos).mpr
    rw [he, mul_comm]
    exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
  · apply (lt_div_iff₀ hh).mp
    linarith [Nat.ceil_lt_add_one (div_nonneg pi_pos.le hh.le)]

def center (X : ℕ) := (coord X (X+2) + coord X (2*X+3)) / 2
def angle (X : ℕ) := π * (coord X (2*X+3) - coord X (X+2))

theorem exterior {n M d X a : ℕ} {θ b : ℝ} (H : ℝ)
    (hθ : (↑n + 1) * θ = π) (hM : 0 < M) (hb : 0 < b) (hu : b ≤ 1 / 2)
    (hX : 3 ≤ X) (ha : 4 ≤ a) (ha' : a ≤ (X + 2) * X) (ho : ¬ inside X a) :
    response (grid n M d) (pay n M d θ (angle X) b (center X)) (time X H) (fun _ => H) a ≤ 0 := by
  rw [mix_product n M d X a θ _ _ H hb.le hu]
  have he : 2 * π * center X = π * (coord X (X+2) + coord X (2*X+3)) := by
    unfold center
    ring
  rw [he, angle, dyadic_synthesis n X a θ H hθ]
  apply mul_nonpos_of_nonpos_of_nonneg _ (div_nonneg (V_nonneg _ _ _ _) (V_pos hM d hb hu).le)
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (mt (dyadic_sign hX ha ha').mp ho))
    (sq_nonneg _)

theorem absolute_far {n M d X a : ℕ} {θ h b c : ℝ} (H : ℝ)
    (hn : 0 < n) (hθ : (↑n + 1) * θ = π) (hp : 0 < θ) (ht : θ ≤ h) (hu : h ≤ π)
    (hc : cos h < 1) (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hm : 4 ≤ M * b) (hx : 2 * b ≤ ‖((coord X a - c : ℝ) : Circle₁)‖) :
    |response (grid n M d) (pay n M d θ h b c) (time X H) (fun _ => H) a| ≤
      ((d * (M - 1) + 1 : ℕ) : ℝ) * (1 / 8)^(2 * d) := by
  rw [mix_product n M d X a θ _ _ H hb.le hb', abs_mul,
    abs_of_nonneg (div_nonneg (V_nonneg _ _ _ _) (V_pos hM d hb hb').le)]
  apply le_trans _ (far hM d hb hb' hm hx)
  apply mul_le_of_le_one_left (div_nonneg (V_nonneg _ _ _ _) (V_pos hM d hb hb').le)
  unfold response
  exact (Complex.abs_re_le_norm _).trans (mix_bound _ _
    (unit_budget _ hn hθ hp ht hu hc) _ (by intro j _; simp))

open DyadicPhaseCoherence

/-- A uniform bound for the two means and the uncentered phase
gives a quadratic bound after centering. This is a finite implication. -/
theorem quadratic_gap {T R ε : ℝ} {a y : ℕ} (h0 : 0 ≤ ε) (he : ε ≤ 1 / 2)
    (ha : ‖mean T R a‖ ≤ ε) (hy : ‖mean T R y‖ ≤ ε)
    (hr : ‖raw T R a y‖ ≤ ε) :
    0 < variance T R a ∧ 0 < variance T R y ∧
    (1 - 4 * ε^2) * (variance T R a * variance T R y) +
      Complex.normSq (residual T R a y) ≤
      variance T R y * (1 - Complex.normSq (raw T R a y)) := by
  have hv (z : ℕ) (hz : ‖mean T R z‖ ≤ ε) : 3 / 4 ≤ variance T R z := by
    rw [variance, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (mean T R z)]
  have hva := hv a ha
  have hvy := hv y hy
  have hprod : (3 / 4 : ℝ) * (3 / 4) ≤ variance T R a * variance T R y :=
    mul_le_mul hva hvy (by norm_num) (by linarith)
  have hcov : ‖cov T R a y‖ ≤ 3 / 2 * ε := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_conj]
    nlinarith [mul_le_mul ha hy (norm_nonneg _) h0]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hcov 2
  rw [← Complex.normSq_eq_norm_sq] at hs
  refine ⟨by linarith, by linarith, ?_⟩
  linarith only [centered_defect T R a y, hs,
    mul_le_mul_of_nonneg_left hprod (sq_nonneg ε)]

def reading (n M d X k : ℕ) (θ b H T R : ℝ) (A B : Finset ℕ) : ℝ :=
  (mix (grid n M d) (pay n M d θ (angle X) b (center X))
    (fun j => ∑ a ∈ A, ∑ y ∈ B, twoTimeTerm T R (fun _ _ => 1) k
      (fun _ => 1) (fun _ => 1) (time X H j) H a y)).re

/-- Sufficient finite test with unit weights. The left side of the
strict comparison is independent of the unknown intersection. -/
theorem detects {n M d X k : ℕ} {θ b H T R δ : ℝ} {P Q : Finset ℕ}
    (hn : 0 < n) (hθ : (↑n + 1) * θ = π) (hp : 0 < θ)
    (ht : θ ≤ angle X) (hu : angle X ≤ π) (hc : cos (angle X) < 1)
    (hM : 0 < M) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hX : 3 ≤ X)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hL : (labels T).Nonempty) (hδ : δ ≤ 1) :
    let A := P.image (fun p => p + 2)
    (∀ a ∈ A ∩ Q, 4 ≤ a ∧ a ≤ (X + 2) * X) →
    (∀ a ∈ A, 0 < variance T R a) → (∀ y ∈ Q, 0 < variance T R y) →
    (∀ a ∈ A, ∀ y ∈ Q, a ≠ y →
      δ * (variance T R a * variance T R y) + Complex.normSq (residual T R a y) ≤
        variance T R y * (1 - Complex.normSq (raw T R a y))) →
    (A.card : ℝ) * Q.card * (1 - δ)^k < reading n M d X k θ b H T R A Q →
    ∃ p : ℕ, X < p ∧ p ≤ 2 * X ∧ p.Prime ∧ (p + 2).Prime := by
  intro A band ha hy hg hread
  have hpay := pay_sum (d := d) (center X) hn hθ hp ht hu hc hM hb hb'
  have hout : ∀ a ∈ A ∩ Q, ¬ inside X a →
      response (grid n M d) (pay n M d θ (angle X) b (center X))
        (time X H) (fun _ => H) a ≤ 0 := by
    intro a ia ho
    exact exterior H hθ hM hb hb' hX (band a ia).1 (band a ia).2 ho
  have h := (window_transfer _ _ _ _ (M := 1) A Q (fun _ _ => 1) k X
    (fun _ => 1) (fun _ => 1) (fun _ => 1) hL ha hy
    (by intros; rfl) (by intros; simp) hg hpay (by intros; simp)
    (by intros; norm_num) (by intros; exact le_rfl) hout).2.2
  have hle : reading n M d X k θ b H T R A Q ≤
      (((A ∩ Q).filter (inside X)).card : ℝ) +
      ((A.card : ℝ) * Q.card - (A ∩ Q).card) * (1 - δ)^k := by
    simpa [reading] using h
  have herr := mul_le_mul_of_nonneg_right
    (sub_le_self ((A.card : ℝ) * Q.card) (Nat.cast_nonneg (A ∩ Q).card : (0:ℝ) ≤ _))
    (pow_nonneg (sub_nonneg.mpr hδ) k)
  have hcard : 0 < (((A ∩ Q).filter (inside X)).card : ℝ) := by
    linarith only [hread, hle, herr]
  have hnat : 0 < ((A ∩ Q).filter (inside X)).card := by exact_mod_cast hcard
  unfold A at hnat
  rw [shifted_card] at hnat
  obtain ⟨p, ip⟩ := card_pos.mp hnat
  obtain ⟨hi, hl, hr, hq⟩ := mem_filter.mp ip
  exact ⟨p, hl, hr, hP p hi, hQ _ hq⟩

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.tent_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tent_mode

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.shifted_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted_mode

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.ampV_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ampV_nonneg

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expansion

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.ampV_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ampV_sum

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.V_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V_nonneg

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.normalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizer

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.V_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V_pos

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms far

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.bandwidth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandwidth

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.pay_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pay_sum

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.mix_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mix_product

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.half_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_wave

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.half_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_cos

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.central' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms central

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.grouped_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grouped_budget

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.central_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms central_response

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.sine_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sine_choice

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exterior

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.absolute_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absolute_far

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.quadratic_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_gap

/--
info: 'RiemannResearch.Analysis.DyadicTaperProduct.detects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms detects

end RiemannResearch.Analysis.DyadicTaperProduct
