import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact interval constant for the FSZ resonance

Ford, Soundararajan and Zaharescu, *On the distribution of imaginary
parts of zeros of the Riemann zeta function, II*, arXiv:0805.2745v3,
(1.3), Theorem 1(i), Conjectures 1 and 2. The explicit maximization below
evaluates the geometric factor in these statements. Put r = p^(-a/2),
ω = 2πq and c = log(p)/(2π²q). The proofs allow any real ω ≥ 2π,
c ≥ 0 and 0 ≤ r < 1, including the zero profile. They do not assume an
asymptotic for the zeta zeros.
-/

noncomputable section
open Real

namespace FSZInterval

/-- The closed form (1.3), in terms of the reciprocal radius. -/
def density (r c ω x : ℝ) : ℝ :=
  -c * (((r * cos (ω * x) - r ^ 2) / (1 - 2 * r * cos (ω * x) + r ^ 2)) * ω)

def phase (r t : ℝ) : ℝ := arctan (r * sin t / (1 - r * cos t))

variable {r c ω : ℝ}

private theorem gap_pos (hr : 0 ≤ r) (h : r < 1) (t : ℝ) :
    0 < 1 - r * cos t := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr (cos_le_one t))]

private theorem denom_pos (hr : 0 ≤ r) (h : r < 1) (t : ℝ) :
    0 < 1 - 2 * r * cos t + r ^ 2 := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr (cos_le_one t)), sq_pos_of_pos (sub_pos.mpr h)]

theorem phase_deriv (hr : 0 ≤ r) (h : r < 1) (t : ℝ) :
    HasDerivAt (phase r) ((r * cos t - r ^ 2) / (1 - 2 * r * cos t + r ^ 2)) t := by
  have hv := gap_pos hr h t
  have hd := denom_pos hr h t
  have hn : r * cos t * (1 - r * cos t) - r * sin t * -(r * -sin t) =
      r * cos t - r ^ 2 := by
    linear_combination -(r ^ 2) * (sin_sq_add_cos_sq t)
  have he : 1 + (r * sin t / (1 - r * cos t)) ^ 2 =
      (1 - 2 * r * cos t + r ^ 2) / (1 - r * cos t) ^ 2 := by
    rw [div_pow]
    field_simp
    linear_combination r ^ 2 * (sin_sq_add_cos_sq t)
  have hu := (Real.hasDerivAt_sin t).const_mul r
  have hw := ((Real.hasDerivAt_cos t).const_mul r).const_sub 1
  refine (hu.div hw hv.ne').arctan.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [hn, he]
  field_simp

theorem integral_density (hr : 0 ≤ r) (h : r < 1) (c ω a b : ℝ) :
    (∫ x in a..b, density r c ω x) = -c * phase r (ω * b) - -c * phase r (ω * a) := by
  have hc : Continuous (density r c ω) := by
    unfold density
    exact continuous_const.mul ((Continuous.div (by fun_prop) (by fun_prop)
      (fun x => (denom_pos hr h (ω * x)).ne')).mul continuous_const)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -c * phase r (ω * x)) ?_ (hc.intervalIntegrable a b)
  intro x _
  have hx : HasDerivAt (fun y => ω * y) ω x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  exact ((phase_deriv hr h (ω * x)).comp x hx).const_mul (-c)

theorem phase_bound (hr : 0 ≤ r) (h : r < 1) (t : ℝ) :
    |phase r t| ≤ arcsin r := by
  have hp : 0 < 1 - r ^ 2 := by nlinarith
  have hv := gap_pos hr h t
  have hs := Real.sqrt_pos.2 hp
  have hsq : (|r * sin t| * √(1 - r ^ 2)) ^ 2 ≤ (r * (1 - r * cos t)) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hp.le]
    have hid : (r * (1 - r * cos t)) ^ 2 - (r * sin t) ^ 2 * (1 - r ^ 2) =
        (r * (cos t - r)) ^ 2 := by
      linear_combination -(r ^ 2 * (1 - r ^ 2)) * (sin_sq_add_cos_sq t)
    exact sub_nonneg.mp (hid.symm ▸ sq_nonneg (r * (cos t - r)))
  have hb : |r * sin t / (1 - r * cos t)| ≤ r / √(1 - r ^ 2) := by
    rw [abs_div, abs_of_pos hv, div_le_div_iff₀ hv hs]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  rw [phase, Real.arcsin_eq_arctan ⟨by linarith, h⟩, abs_le, ← arctan_neg]
  exact ⟨arctan_mono (abs_le.mp hb).1, arctan_mono (abs_le.mp hb).2⟩

theorem phase_peak (hr : 0 ≤ r) (h : r < 1) :
    phase r (arccos r) = arcsin r := by
  have hp : 0 < 1 - r ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 hp
  rw [phase, Real.sin_arccos, Real.cos_arccos (by linarith) h.le,
    Real.arcsin_eq_arctan ⟨by linarith, h⟩, ← pow_two]
  congr 1
  apply (div_eq_div_iff hp.ne' hs.ne').2
  rw [mul_assoc, ← pow_two, Real.sq_sqrt hp.le]

/-- A lift of a circle interval can cross the origin. -/
def arcValues (f : ℝ → ℝ → ℝ) : Set ℝ :=
  {z | ∃ a b, a ≤ b ∧ b - a ≤ 1 ∧ |f a b| = z}

/-- All real endpoint pairs obey the bound, with no restriction on winding. -/
theorem integral_bound (hr : 0 ≤ r) (h : r < 1) (hc : 0 ≤ c) (ω a b : ℝ) :
    |∫ x in a..b, density r c ω x| ≤ 2 * c * arcsin r := by
  rw [integral_density hr h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
  linarith [mul_le_mul_of_nonneg_left (phase_bound hr h (ω * b)) hc,
    mul_le_mul_of_nonneg_left (phase_bound hr h (ω * a)) hc]

/-- Exact maximum. One maximizing arc is centered at zero with radius arccos(r)/ω. -/
theorem greatest_arc (hr : 0 ≤ r) (h : r < 1) (hc : 0 ≤ c) (hw : 2 * π ≤ ω) :
    IsGreatest (arcValues (fun a b => ∫ x in a..b, density r c ω x))
      (2 * c * arcsin r) := by
  have hw' : 0 < ω := by linarith [Real.pi_pos]
  let u := arccos r / ω
  have hu : 0 ≤ u := div_nonneg (arccos_nonneg _) hw'.le
  have ht : u ≤ 1 / 2 := (div_le_iff₀ hw').mpr (by linarith [arccos_le_pi r])
  have he : ω * u = arccos r := mul_div_cancel₀ _ hw'.ne'
  have hneg : phase r (-arccos r) = -phase r (arccos r) := by
    simp only [phase, sin_neg, cos_neg, mul_neg, neg_div, arctan_neg]
  constructor
  · refine ⟨-u, u, by linarith, by linarith, ?_⟩
    change |∫ x in (-u)..u, density r c ω x| = _
    rw [integral_density hr h, mul_neg ω u, he, hneg, phase_peak hr h,
      show -c * arcsin r - -c * -arcsin r = -(2 * c * arcsin r) by ring,
      abs_neg, abs_of_nonneg (by have := arcsin_nonneg.mpr hr; positivity)]
  · rintro z ⟨a, b, _, _, rfl⟩
    exact integral_bound hr h hc ω a b

/-- Uniform additive error is preserved by the discrepancy operation, with
constant one and no assumption that the observed maximum is attained. -/
theorem discrepancy_error {f g : ℝ → ℝ → ℝ} {M ε : ℝ}
    (peak : IsGreatest (arcValues g) M)
    (e : ∀ a b, a ≤ b → b - a ≤ 1 → |f a b - g a b| ≤ ε) :
    |sSup (arcValues f) - M| ≤ ε := by
  have hu : ∀ z ∈ arcValues f, z ≤ M + ε := by
    rintro z ⟨a, b, hab, hl, rfl⟩
    have hg : |g a b| ≤ M := peak.2 ⟨a, b, hab, hl, rfl⟩
    linarith [abs_sub_abs_le_abs_sub (f a b) (g a b), e a b hab hl]
  obtain ⟨a, b, hab, hl, hM⟩ := peak.1
  have hf : |f a b| ∈ arcValues f := ⟨a, b, hab, hl, rfl⟩
  have hs := le_csSup (show BddAbove (arcValues f) from ⟨M + ε, fun z hz => hu z hz⟩) hf
  have hv := abs_sub_abs_le_abs_sub (g a b) (f a b)
  rw [abs_sub_comm (g a b) (f a b)] at hv
  exact abs_le.mpr ⟨by linarith [e a b hab hl], by linarith [csSup_le ⟨_, hf⟩ hu]⟩

end FSZInterval

end
