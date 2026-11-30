import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circle Lipschitz discrepancy from the centered empirical primitive

For a finite sample on the unit circle, integrating the counting primitive
against the derivative gives its exact signed discrepancy on every Lipschitz
test. Subtracting an arbitrary constant from the primitive is permitted by
periodicity. This converts an averaged centered interval bound into a dual
Wasserstein bound for the actual zeta zero occurrences at any real slope.
The indicator convention at the sample points does not affect the integral.
For the circle discrepancy and its height normalization, see Ford--Zaharescu,
https://arxiv.org/abs/math/0405459, Section 2.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace RiemannResearch.Analysis.OrdinateCircleTransport

/-- Count of sample points strictly before the current cut, less its Haar mean. -/
def empiricalPrimitive {ι : Type*} (s : Finset ι) (x : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ s, (if x i < t then (1 : ℝ) else 0)) - s.card * t

/-- Oriented arcs are half open. A wrapping arc contributes its complement
length exactly once, including when zero occurrences coincide at a boundary. -/
theorem primitive_arc_increment {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a b : ℝ) :
    empiricalPrimitive s x b - empiricalPrimitive s x a =
      (∑ i ∈ s, if (if a ≤ b then a ≤ x i ∧ x i < b else a ≤ x i ∨ x i < b)
        then (1 : ℝ) else 0) -
      (s.card : ℝ) * (b - a + (if a ≤ b then 0 else 1)) := by
  classical
  have hi (i : ι) :
      (if x i < b then (1 : ℝ) else 0) - (if x i < a then 1 else 0) =
        (if (if a ≤ b then a ≤ x i ∧ x i < b else a ≤ x i ∨ x i < b) then 1 else 0) -
        (if a ≤ b then 0 else 1) := by
    split_ifs <;> grind
  have hs := Finset.sum_congr (s₁ := s) rfl (fun i _ => hi i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  unfold empiricalPrimitive
  linarith

private theorem integral_step {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ y in (0 : ℝ)..1, (Ioi x).indicator g y) = ∫ y in x..1, g y := by
  have he : Ioc (0 : ℝ) 1 ∩ Ioi x = Ioc x 1 := by
    ext t
    change (0 < t ∧ t ≤ 1) ∧ x < t ↔ x < t ∧ t ≤ 1
    constructor
    · rintro ⟨⟨_, h1⟩, hxt⟩
      exact ⟨hxt, h1⟩
    · rintro ⟨hxt, h1⟩
      exact ⟨⟨hx.1.trans_lt hxt, h1⟩, hxt⟩
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le hx.2,
    MeasureTheory.setIntegral_indicator measurableSet_Ioi, he]

private theorem step_integrable {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (x : ℝ) :
    IntervalIntegrable ((Ioi x).indicator g) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hg ⊢
  exact hg.indicator measurableSet_Ioi

/-- The centered cumulative count pairs exactly with minus the test derivative.
Multiplicity is represented by repeated values of the sample map. -/
theorem signed_lipschitz_primitive {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Icc 0 1) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (hp : f 1 = f 0) (c : ℝ) :
    (∑ i ∈ s, f (x i)) - (s.card : ℝ) * (∫ t in (0 : ℝ)..1, f t) =
      -(∫ t in (0 : ℝ)..1, (empiricalPrimitive s x t - c) * deriv f t) := by
  classical
  have hac (a b : ℝ) : AbsolutelyContinuousOnInterval f a b :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hd := (hac 0 1).intervalIntegrable_deriv
  have hstep (i : ι) := step_integrable hd (x i)
  have hsum : IntervalIntegrable (fun t => ∑ i ∈ s, (Ioi (x i)).indicator (deriv f) t) volume 0 1 := by
    have he : (fun t => ∑ i ∈ s, (Ioi (x i)).indicator (deriv f) t) =
        (∑ i ∈ s, (Ioi (x i)).indicator (deriv f)) := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum s fun i _ => hstep i
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
    (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hpart := hid.integral_mul_deriv_eq_deriv_mul (hac 0 1)
  have ht : (∫ t in (0 : ℝ)..1, t * deriv f t) = f 1 - ∫ t in (0 : ℝ)..1, f t := by
    simpa using hpart
  have hxint : IntervalIntegrable (fun t : ℝ => t * deriv f t) volume 0 1 := by
    simpa only [mul_comm] using hd.mul_continuousOn (g := fun t : ℝ => t) continuousOn_id
  have heq : (fun t => (empiricalPrimitive s x t - c) * deriv f t) =
      fun t => ((∑ i ∈ s, (Ioi (x i)).indicator (deriv f) t) -
        (s.card : ℝ) * (t * deriv f t)) - c * deriv f t := by
    funext t
    unfold empiricalPrimitive
    simp only [sub_mul, Finset.sum_mul, Set.indicator_apply, Set.mem_Ioi, ite_mul, one_mul,
      zero_mul, mul_assoc]
  rw [heq, intervalIntegral.integral_sub (hsum.sub (hxint.const_mul _)) (hd.const_mul _),
    intervalIntegral.integral_sub hsum (hxint.const_mul _), intervalIntegral.integral_finsetSum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ht,
    (hac 0 1).integral_deriv_eq_sub, hp, sub_self, mul_zero, sub_zero]
  · have hreplace : (∑ i ∈ s, ∫ t in (0 : ℝ)..1, (Ioi (x i)).indicator (deriv f) t) =
        ∑ i ∈ s, (f 0 - f (x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_step (hx i hi), (hac (x i) 1).integral_deriv_eq_sub, hp]
    rw [hreplace, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · exact fun i _ => hstep i

/-- A common absolute centered-primitive budget bounds every periodic one-Lipschitz test. -/
theorem lipschitz_test_le_centered_primitive {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Icc 0 1) {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hp : f 1 = f 0) (c : ℝ) :
    |(∑ i ∈ s, f (x i)) - (s.card : ℝ) * (∫ t in (0 : ℝ)..1, f t)| ≤
      ∫ t in (0 : ℝ)..1, |empiricalPrimitive s x t - c| := by
  rw [signed_lipschitz_primitive s x hx hf hp c, abs_neg]
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hsum := IntervalIntegrable.sum s (fun i _ => step_integrable hone (x i))
  have hprim : IntervalIntegrable (fun t => empiricalPrimitive s x t - c) volume 0 1 := by
    have hlin := (continuous_id.intervalIntegrable (μ := volume) 0 1).const_mul (s.card : ℝ)
    simpa only [empiricalPrimitive, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, id_eq,
      Set.indicator_apply, Set.mem_Ioi] using
      (hsum.sub hlin).sub (intervalIntegrable_const (c := c))
  have habs : IntervalIntegrable (fun t => |empiricalPrimitive s x t - c|) volume 0 1 := by
    simpa only [Real.norm_eq_abs] using hprim.norm
  have hh := intervalIntegral.norm_integral_le_abs_of_norm_le
    (f := fun t => (empiricalPrimitive s x t - c) * deriv f t)
    (Filter.Eventually.of_forall (fun t => show ‖(empiricalPrimitive s x t - c) * deriv f t‖ ≤
        |empiricalPrimitive s x t - c| from by
      rw [Real.norm_eq_abs, abs_mul]
      have hd := norm_deriv_le_of_lipschitz (x₀ := t) hf
      simpa only [Real.norm_eq_abs, NNReal.coe_one, mul_one] using
        mul_le_mul_of_nonneg_left hd (abs_nonneg (empiricalPrimitive s x t - c)))) habs
  rwa [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ => abs_nonneg _))] at hh

open ActualZeroOrdinate Zeta23 in
/-- The transport estimate with the exact fractional parts of the zero copies. -/
theorem actual_ordinate_lipschitz_test (T α c : ℝ) (hN : 0 < Ncount 0 T)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (hp : f 1 = f 0) :
    let x : Copies T → ℝ := fun z => Int.fract (α * copyOrdinate T z)
    |(∑ z, f (x z)) / (Ncount 0 T : ℝ) - (∫ t in (0 : ℝ)..1, f t)| ≤
      (∫ t in (0 : ℝ)..1, |empiricalPrimitive Finset.univ x t - c|) / (Ncount 0 T : ℝ) := by
  dsimp only
  let x : Copies T → ℝ := fun z => Int.fract (α * copyOrdinate T z)
  have hh := lipschitz_test_le_centered_primitive (Finset.univ : Finset (Copies T)) x
    (fun z _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hf hp c
  rw [Finset.card_univ, card_copies] at hh
  have hn : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hN
  have he : (∑ z, f (x z)) / (Ncount 0 T : ℝ) - (∫ t in (0 : ℝ)..1, f t) =
      ((∑ z, f (x z)) - (Ncount 0 T : ℝ) * (∫ t in (0 : ℝ)..1, f t)) / (Ncount 0 T : ℝ) := by
    field_simp
  rw [he, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right hh hn.le

open Filter ActualZeroOrdinate Zeta23 in
/-- The first absolute centered-primitive moment is sufficient for the sharp
circle Lipschitz upper rate, uniformly in the potential. The only additional
input is the displayed interval-moment estimate for the chosen slope. -/
theorem actual_ordinate_transport_rate_of_primitive (α B : ℝ) (hB : 0 ≤ B)
    (center : ℝ → ℝ)
    (hbudget : ∀ᶠ T : ℝ in atTop,
      (∫ t in (0 : ℝ)..1, |empiricalPrimitive (Finset.univ : Finset (Copies T))
        (fun z => Int.fract (α * copyOrdinate T z)) t - center T|) ≤ B * T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, LipschitzWith 1 f → f 1 = f 0 →
      |(∑ z : Copies T, f (Int.fract (α * copyOrdinate T z))) / (Ncount 0 T : ℝ) -
        (∫ t in (0 : ℝ)..1, f t)| ≤ C / Real.log T := by
  obtain ⟨b, hb, hcount⟩ := exists_count_normalization
  refine ⟨B / b, div_nonneg hB hb.le, ?_⟩
  filter_upwards [hbudget, hcount, eventually_gt_atTop (1 : ℝ)] with T hT hc hgt
  have hlog := Real.log_pos hgt
  have ht : 0 < T := by linarith
  have hn : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hc
  intro f hf hp
  refine (actual_ordinate_lipschitz_test T α (center T) (by exact_mod_cast hn) hf hp).trans ?_
  calc _ ≤ (B * T) / (Ncount 0 T : ℝ) := div_le_div_of_nonneg_right hT hn.le
       _ ≤ (B * T) / (b * T * Real.log T) :=
          div_le_div_of_nonneg_left (mul_nonneg hB ht.le) (by positivity) hc
       _ = B / b / Real.log T := by field_simp

open Filter ActualZeroOrdinate Zeta23 in
/-- The same cumulative budget gives the sharp circle rate on a dyadic
height window, by subtracting the actual signed statistics at its two ends. -/
theorem actual_dyadic_ordinate_transport_rate_of_primitive (α B : ℝ) (hB : 0 ≤ B)
    (center : ℝ → ℝ)
    (hbudget : ∀ᶠ T : ℝ in atTop,
      (∫ t in (0 : ℝ)..1, |empiricalPrimitive (Finset.univ : Finset (Copies T))
        (fun z => Int.fract (α * copyOrdinate T z)) t - center T|) ≤ B * T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, LipschitzWith 1 f → f 1 = f 0 →
      let evaluation := fun U : ℝ => ∑ z : Copies U, f (Int.fract (α * copyOrdinate U z))
      |(evaluation (2 * T) - evaluation T) / (Ncount T (2*T) : ℝ) -
        (∫ t in (0 : ℝ)..1, f t)| ≤ C / Real.log T := by
  let b := 1 / (4 * Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 / (2 * Real.pi) := by
    dsimp [b]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_pos])
  have hc := Assembly.eventually_N_ge_log_of_lt zetaZeroConfig
    (RvM.riemannVonMangoldt gammaFacts) hb'
  have h2 := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hbudget
  refine ⟨3 * B / b, by positivity, ?_⟩
  filter_upwards [hbudget, h2, hc, eventually_gt_atTop (1 : ℝ)] with T h1 h2T hN hT
  rw [zetaZeroConfig_N] at hN
  have ht : 0 < T := by linarith
  have hl := Real.log_pos hT
  have hn : (0 : ℝ) < Ncount T (2*T) := lt_of_lt_of_le (by positivity) hN
  have hadd : (Ncount 0 (2*T) : ℝ) = (Ncount 0 T : ℝ) + (Ncount T (2*T) : ℝ) := by
    exact_mod_cast Ncount_add (a := 0) (b := T) (c := 2*T) ht.le (by linarith)
  intro f hf hp
  let ev := fun U : ℝ => ∑ z : Copies U, f (Int.fract (α * copyOrdinate U z))
  let mu := ∫ t in (0 : ℝ)..1, f t
  have hraw (U : ℝ) :
      |ev U - (Ncount 0 U : ℝ) * mu| ≤
      ∫ t in (0 : ℝ)..1, |empiricalPrimitive (Finset.univ : Finset (Copies U))
          (fun z => Int.fract (α * copyOrdinate U z)) t - center U| := by
    simpa only [ev, mu, Finset.card_univ, card_copies] using
      lipschitz_test_le_centered_primitive (Finset.univ : Finset (Copies U))
        (fun z => Int.fract (α * copyOrdinate U z))
        (fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hf hp (center U)
  change |(ev (2*T) - ev T) / (Ncount T (2*T) : ℝ) - mu| ≤ _
  have he : (ev (2*T) - ev T) / (Ncount T (2*T) : ℝ) - mu =
      ((ev (2*T) - (Ncount 0 (2*T) : ℝ) * mu) - (ev T - (Ncount 0 T : ℝ) * mu)) /
        (Ncount T (2*T) : ℝ) := by rw [hadd]; field_simp; ring
  rw [he, abs_div, abs_of_pos hn]
  apply le_trans (div_le_div_of_nonneg_right (abs_sub _ _) hn.le)
  calc _ ≤ (3 * B * T) / (Ncount T (2*T) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn.le
          have k1 := (hraw T).trans h1
          have k2 := (hraw (2*T)).trans h2T
          simp only [id_eq] at k2
          linarith
       _ ≤ (3 * B * T) / (b * T * Real.log T) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN
       _ = (3 * B / b) / Real.log T := by field_simp

end RiemannResearch.Analysis.OrdinateCircleTransport
