import RiemannResearch.Analysis.DyadicCircleMass
import RiemannResearch.Analysis.DyadicTentMultiplier
import RiemannResearch.Analysis.PrimePassageFejerMoment
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp inner tent comparison on the Haar circle

Use reflection in the auxiliary circle variable before estimating the two
tent values. The general metric estimate supplies positivity and the exterior
bound via the first-character chord inequality and the exact circle mass.
No distributional hypothesis on the arithmetic marks enters the comparison.
-/

noncomputable section

open MeasureTheory AddCircle Finset
open scoped ComplexConjugate
open RiemannResearch.Analysis.FractionalFejer (Circle₁ four_mul_norm_le_chord)
open RiemannResearch.Analysis.DyadicTentMultiplier
open RiemannResearch.Analysis.DyadicCircleMass (phase mass_lower)

namespace RiemannResearch.Analysis.DyadicCircleLocalization

private theorem representative (x : Circle₁) :
    ∃ u : ℝ, (u : Circle₁) = x ∧ |u| = ‖x‖ := by
  let u := equivIco (1 : ℝ) (-(1 / 2) : ℝ) x
  have hu : |(u : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨u.property.1, by linarith [u.property.2]⟩
  have hx : ((u : ℝ) : Circle₁) = x := AddCircle.coe_equivIco
  refine ⟨u, hx, ?_⟩
  exact ((norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := (u : ℝ)) one_ne_zero).2
    (by simpa using hu)).symm.trans (congrArg (fun y : Circle₁ => ‖y‖) hx)

private theorem quotient_bound (u : ℝ) : ‖(u : Circle₁)‖ ≤ |u| := by
  rcases le_total |u| (1 / 2) with h | h
  · exact ((norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := u) one_ne_zero).2
      (by simpa using h)).le
  · exact (norm_le_half_period (1 : ℝ) one_ne_zero).trans (by simpa using h)

theorem reflected_distance (x z : Circle₁) :
    dist x z + dist x (-z) ≤ 2 * max ‖x‖ ‖z‖ := by
  obtain ⟨u, hu, hux⟩ := representative x
  obtain ⟨v, hv, hvz⟩ := representative z
  rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add]
  have h₁ : ‖x - z‖ ≤ |u - v| := by
    rw [← hu, ← hv]
    exact quotient_bound (u - v)
  have h₂ : ‖x + z‖ ≤ |u + v| := by
    rw [← hu, ← hv]
    exact quotient_bound (u + v)
  refine (add_le_add h₁ h₂).trans ?_
  have a := hux.le.trans (le_max_left ‖x‖ ‖z‖)
  have b := hvz.le.trans (le_max_right ‖x‖ ‖z‖)
  rw [abs_le] at a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases le_total 0 (u-v) with h | h <;>
    rcases le_total 0 (u+v) with k | k <;>
    first | rw [abs_of_nonneg h, abs_of_nonneg k]; linarith
          | rw [abs_of_nonneg h, abs_of_nonpos k]; linarith
          | rw [abs_of_nonpos h, abs_of_nonneg k]; linarith
          | rw [abs_of_nonpos h, abs_of_nonpos k]; linarith

theorem reflected_tent {b : ℝ} (hb : 0 < b) (x z : Circle₁) :
    2 * (1 - ‖x‖ / b) * tent b 0 z ≤ tent b x z + tent b x (-z) := by
  have hd := reflected_distance x z
  have hl : 2 * (b - max ‖x‖ ‖z‖) ≤ tent b x z + tent b x (-z) := by
    unfold tent
    linarith [le_max_right (0 : ℝ) (b - dist x z),
      le_max_right (0 : ℝ) (b - dist x (-z))]
  have hn : 0 ≤ tent b x z + tent b x (-z) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  have h0 : tent b 0 z = max 0 (b - ‖z‖) := by rw [tent, dist_zero_left]
  rw [h0]
  by_cases hz : b ≤ ‖z‖
  · rw [max_eq_left (sub_nonpos.mpr hz), mul_zero]
    exact hn
  rw [max_eq_right (by linarith : 0 ≤ b - ‖z‖)]
  by_cases hx : b ≤ ‖x‖
  · have h := (one_le_div hb).mpr hx
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hn
  apply le_trans _ hl
  rcases le_total ‖x‖ ‖z‖ with h | h
  · rw [max_eq_right h]
    have hq : 0 ≤ ‖x‖ / b := by positivity
    nlinarith [mul_nonneg hq (sub_nonneg.mpr (le_of_not_ge hz))]
  · rw [max_eq_left h]
    have he : 2 * (1 - ‖x‖ / b) * b = 2 * (b - ‖x‖) := by
      rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hb.ne']
    rw [← he]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hb).mpr (le_of_not_ge hx))))

theorem reflected_response {K : Circle₁ → ℝ} (hc : Continuous K)
    (hk : ∀ z, 0 ≤ K z) (he : ∀ z, K (-z) = K z) {b : ℝ} (hb : 0 < b)
    (x : Circle₁) :
    (1 - ‖x‖ / b) * response haarAddCircle K b 0 ≤ response haarAddCircle K b x := by
  let f (z : Circle₁) := K z * tent b x z
  have hi : Integrable f haarAddCircle := integrable_tent haarAddCircle hc b x
  have hi' : Integrable (fun z => f (-z)) haarAddCircle := by
    have hf : Continuous (fun z => f (-z)) := by
      unfold f tent
      fun_prop
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((integrable_tent haarAddCircle hc b 0).const_mul
      (2 * (1 - ‖x‖ / b))) (hi.add hi') (by
    intro z
    change 2 * (1 - ‖x‖ / b) * (K z * tent b 0 z) ≤ f z + f (-z)
    unfold f
    rw [he, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (reflected_tent hb x z) (hk z))
  change (∫ z, 2 * (1 - ‖x‖ / b) * (K z * tent b 0 z) ∂haarAddCircle) ≤
    ∫ z, f z + f (-z) ∂haarAddCircle at h
  rw [integral_const_mul, integral_add hi hi', integral_neg_eq_self f haarAddCircle] at h
  change 2 * (1 - ‖x‖ / b) * response haarAddCircle K b 0 ≤
    response haarAddCircle K b x + response haarAddCircle K b x at h
  linarith

theorem kernel_even (M d : ℕ) (z : Circle₁) :
    kernel phase M d (-z) = kernel phase M d z := by
  have hp : phase (-z) = conj (phase z) := by
    change fourier 1 (-z) = conj (fourier 1 z)
    rw [← fourier_neg, fourier_apply, fourier_apply, neg_smul, smul_neg]
  rw [kernel, kernel, hp]
  simp only [← map_pow, ← map_sum, Complex.norm_conj]

theorem circle_bounds {M d : ℕ} {b : ℝ} (hM : 0 < M) (hd : 0 < d)
    (hb : 0 < b) (hm : 4 ≤ M * b)
    (he : 3 * (((d * (M - 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ (2 * d)) ≤ 1) :
    let V := response haarAddCircle (kernel phase M d) b
    0 < V 0 ∧ (∀ x, 1 - ‖x‖ / b ≤ V x / V 0) ∧
      (∀ x, ‖x‖ ≤ b / 2 → 1 / 2 ≤ V x / V 0) ∧
      (∀ x, 2 * b ≤ ‖x‖ → V x / V 0 ≤
        ((d * (M - 1) + 1 : ℕ) : ℝ) * (1 / 8) ^ (2 * d)) := by
  have hχ : Continuous phase := (fourier (T := (1 : ℝ)) 1).continuous
  have hu : ∀ z, ‖phase z‖ = 1 := fun z => Circle.norm_coe _
  have hc : ∀ z, 4 * dist (0 : Circle₁) z ≤ ‖phase z - 1‖ := by
    intro z
    rw [dist_zero_left]
    exact four_mul_norm_le_chord z
  obtain ⟨hp, _, hout⟩ := normalized_bounds haarAddCircle hχ hu hc hM hd hb hm
    (by positivity : (0 : ℝ) < ((d * (M - 1) + 1 : ℕ) : ℝ)) (mass_lower hM d) he
  have hK : Continuous (kernel phase M d) := by
    unfold kernel
    fun_prop
  have hk : ∀ z, 0 ≤ kernel phase M d z := by
    intro z
    unfold kernel
    positivity
  let V := response haarAddCircle (kernel phase M d) b
  have hr (x : Circle₁) : 1 - ‖x‖ / b ≤ V x / V 0 :=
    (le_div_iff₀ hp).mpr (reflected_response hK hk (kernel_even M d) hb x)
  refine ⟨hp, hr, ?_, ?_⟩
  · intro x hx
    apply le_trans _ (hr x)
    have h : ‖x‖ / b ≤ 1 / 2 := (div_le_iff₀ hb).mpr (by linarith)
    linarith
  · intro x hx
    exact hout x (by rwa [dist_zero_left])

/--
info: 'RiemannResearch.Analysis.DyadicCircleLocalization.reflected_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_distance

/--
info: 'RiemannResearch.Analysis.DyadicCircleLocalization.reflected_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_tent

/--
info: 'RiemannResearch.Analysis.DyadicCircleLocalization.reflected_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_response

/--
info: 'RiemannResearch.Analysis.DyadicCircleLocalization.kernel_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_even

/--
info: 'RiemannResearch.Analysis.DyadicCircleLocalization.circle_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms circle_bounds

end RiemannResearch.Analysis.DyadicCircleLocalization
