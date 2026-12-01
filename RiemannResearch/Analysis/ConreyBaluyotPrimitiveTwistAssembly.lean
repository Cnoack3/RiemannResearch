/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotGaussianPoleReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Collecting the signed mollifier weights of each primitive rational twist

For the actual Estermann formula for the Gaussian mollified moment, one pair of
opposite rays per reduced fraction suffices. The angle may be chosen separately
for each reduced fraction and depend on every moment parameter. In particular
this regrouping and choice of positive ray require no uniform angle-limit
domination as the mollifier length varies. The signed pole is retained.

The analytic identity expanded here is the rational-twist Gaussian identity
in the parent module, in the setting of S. Baluyot, *On the Zeros of
Riemann’s Zeta-function* (Rochester dissertation), §3.6. The regrouping below is
finite algebra. It does not assert a bound for the resulting arithmetic sum.
-/

noncomputable section

open Complex Set
open scoped BigOperators Finset

namespace RiemannResearch.Analysis.ConreyBaluyot

/-- The unique positive primitive pair of an ordered pair of positive indices. -/
def primitiveTwistIndex (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)

/-- Both signed rays for a numerator and denominator already reduced. -/
def primitiveGaussianRayPair (l Δ u φ : ℝ) (q : ℕ × ℕ) : ℂ :=
  if hk : 0 < q.2 then
    letI : NeZero q.2 := ⟨hk.ne'⟩
    gaussianEstermannRay (K := q.2) q.1 l Δ u φ 1 +
      gaussianEstermannRay (K := q.2) q.1 l Δ u φ (-1)
  else 0

theorem primitiveGaussianRayPair_eq_reduced (l Δ u φ : ℝ) {p : ℕ × ℕ}
    (hp : 0 < p.1 ∧ 0 < p.2) :
    primitiveGaussianRayPair l Δ u φ (primitiveTwistIndex p) =
      reducedGaussianEstermannPair l Δ u φ p.1 p.2 := by
  simp [primitiveGaussianRayPair, primitiveTwistIndex, reducedGaussianEstermannPair, hp,
    Nat.div_gcd_pos_of_pos_right p.1 hp.2]

/-- The full complex coefficient of a reduced fraction, before estimating it. -/
def primitiveTwistWeight (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    (q : ℕ × ℕ) : ℂ :=
  ∑ p ∈ s.filter (fun p => primitiveTwistIndex p = q), w p

/-- Collecting equal rational twists never increases the coefficient variation. -/
theorem primitiveTwistWeight_totalVariation_le (s : Finset (ℕ × ℕ))
    (w : ℕ × ℕ → ℂ) :
    ∑ q ∈ s.image primitiveTwistIndex, ‖primitiveTwistWeight s w q‖ ≤
      ∑ p ∈ s, ‖w p‖ := by
  calc
    _ ≤ ∑ q ∈ s.image primitiveTwistIndex,
          ∑ p ∈ s.filter (fun p => primitiveTwistIndex p = q), ‖w p‖ :=
      Finset.sum_le_sum fun q _ => norm_sum_le _ _
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _

/-- Exact regrouping for arbitrary finite support and complex coefficients.
Only the angles of populated primitive classes have to lie in (0,π). -/
theorem finite_reducedGaussianEstermannPair_eq_primitive
    (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ) (l u : ℝ) {Δ φ : ℝ}
    (hΔ : 0 < Δ) (hφ : φ ∈ Ioo 0 Real.pi)
    (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (ψ : ℕ × ℕ → ℝ)
    (hψ : ∀ q ∈ s.image primitiveTwistIndex, ψ q ∈ Ioo 0 Real.pi) :
    ∑ p ∈ s, w p * reducedGaussianEstermannPair l Δ u φ p.1 p.2 =
      ∑ q ∈ s.image primitiveTwistIndex,
        primitiveTwistWeight s w q * primitiveGaussianRayPair l Δ u (ψ q) q := by
  symm
  calc
    _ = ∑ q ∈ s.image primitiveTwistIndex,
          ∑ p ∈ s.filter (fun p => primitiveTwistIndex p = q),
            w p * reducedGaussianEstermannPair l Δ u φ p.1 p.2 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [primitiveTwistWeight, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hps, hi⟩ := Finset.mem_filter.mp hp
      have hangle : ψ (primitiveTwistIndex p) ∈ Ioo 0 Real.pi := by simpa only [hi] using hψ q hq
      rw [← hi, primitiveGaussianRayPair_eq_reduced l Δ u _ (hs p hps)]
      rw [reducedGaussianEstermannPair_angle_independent l u hΔ
        hangle hφ p.1 p.2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _

/-- The indices retained by the actual Conrey–Baluyot mollifier. -/
def gaussianMollifierIndexPairs (y ε : ℝ) : Finset (ℕ × ℕ) :=
  let s := Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊
  s ×ˢ s

/-- The original complex arithmetic coefficient multiplying a pair of rays. -/
def gaussianMollifierTwistWeight (σ y l : ℝ) (p : ℕ × ℕ) : ℂ :=
  (mollifierCoefficient σ y p.1 * mollifierCoefficient σ y p.2) *
    (p.1 : ℂ) ^ ((1 - 2*l : ℝ) : ℂ) / (p.2 : ℂ)

/-- Along a reduced fraction h/k, a common multiplier contributes no
alternating Möbius sign. It survives precisely when squarefree and coprime
to h and k, except that the shared factor μ(h)μ(k) can itself vanish. -/
theorem moebius_common_multiplier_product (d h k : ℕ) :
    ArithmeticFunction.moebius (d*h) * ArithmeticFunction.moebius (d*k) =
      if Squarefree d ∧ d.Coprime h ∧ d.Coprime k
      then ArithmeticFunction.moebius h * ArithmeticFunction.moebius k else 0 := by
  by_cases hd : Squarefree d
  · by_cases hdh : d.Coprime h
    · by_cases hdk : d.Coprime k
      · rw [if_pos ⟨hd, hdh, hdk⟩,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdh,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdk]
        calc
          _ = ArithmeticFunction.moebius d ^ 2 *
              (ArithmeticFunction.moebius h * ArithmeticFunction.moebius k) := by ring
          _ = _ := by rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd, one_mul]
      · have hk : ¬ Squarefree (d*k) := fun hs => hdk (Nat.coprime_of_squarefree_mul hs)
        simp [hdk, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
    · have hh : ¬ Squarefree (d*h) := fun hs => hdh (Nat.coprime_of_squarefree_mul hs)
      simp [hdh, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh]
  · have hh : ¬ Squarefree (d*h) := fun hs => hd (Nat.squarefree_mul_iff.mp hs).2.1
    simp [hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hh]

/-- Exact support mask and common Möbius sign for the actual complex
coefficient of (d h,d k). The remaining smooth weights are left intact. -/
theorem gaussianMollifierTwistWeight_common_multiplier (σ y l : ℝ) (d h k : ℕ) :
    gaussianMollifierTwistWeight σ y l (d*h,d*k) =
      ((if Squarefree d ∧ d.Coprime h ∧ d.Coprime k
        then ArithmeticFunction.moebius h * ArithmeticFunction.moebius k else 0 : ℤ) : ℂ) *
        ((weight σ (y / (d*h : ℕ)) / weight σ y) *
          (weight σ (y / (d*k : ℕ)) / weight σ y) *
          ((d*h : ℕ) : ℂ) ^ ((1 - 2*l : ℝ) : ℂ) / ((d*k : ℕ) : ℂ)) := by
  rw [← moebius_common_multiplier_product, Int.cast_mul]
  unfold gaussianMollifierTwistWeight mollifierCoefficient
  ring

/-- Exact equality of the full finite Estermann sum and its primitive-fraction
form, with no restrictions on the mollifier cutoff or evaluation abscissa. -/
theorem mollifiedGaussianEstermannValue_eq_primitiveTwists (σ y ε l u : ℝ) {Δ φ : ℝ}
    (hΔ : 0 < Δ) (hφ : φ ∈ Ioo 0 Real.pi)
    (ψ : ℕ × ℕ → ℝ)
    (hψ : ∀ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
      ψ q ∈ Ioo 0 Real.pi) :
    mollifiedGaussianEstermannValue σ y ε l Δ u φ =
      ∑ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
        primitiveTwistWeight (gaussianMollifierIndexPairs y ε)
          (gaussianMollifierTwistWeight σ y l) q *
            primitiveGaussianRayPair l Δ u (ψ q) q := by
  have hs : ∀ p ∈ gaussianMollifierIndexPairs y ε, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨h, k⟩ := Finset.mem_product.mp hp
    exact ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp k).1⟩
  have hh := finite_reducedGaussianEstermannPair_eq_primitive
    (gaussianMollifierIndexPairs y ε) (gaussianMollifierTwistWeight σ y l) l u hΔ hφ hs ψ hψ
  simpa only [gaussianMollifierIndexPairs, Finset.sum_product, gaussianMollifierTwistWeight,
    mollifiedGaussianEstermannValue] using hh

/-- The actual zeta moment uses one pair of oppositely signed rays per primitive
fraction, evaluated at its own positive angle, and the unchanged signed pole. -/
theorem mollifiedGaussianMoment_eq_primitiveTwists (σ ε u : ℝ) {y l Δ : ℝ}
    (hy : 0 < y) (hl : 0 < l) (hl' : l < 1) (hΔ : 0 < Δ)
    (ψ : ℕ × ℕ → ℝ)
    (hψ : ∀ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
      ψ q ∈ Ioo 0 Real.pi) :
    (mollifiedGaussianMoment σ y ε l Δ u : ℂ) =
      (∑ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
        primitiveTwistWeight (gaussianMollifierIndexPairs y ε)
          (gaussianMollifierTwistWeight σ y l) q *
            primitiveGaussianRayPair l Δ u (ψ q) q) -
        ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) * mollifiedGaussianPoleCoeff σ y ε l Δ u := by
  have hφ : Real.pi/2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [mollifiedGaussianMoment_eq_estermann σ ε u hy hl hl' hΔ hφ]
  congr 1
  exact mollifiedGaussianEstermannValue_eq_primitiveTwists σ y ε l u hΔ hφ ψ hψ

/-- The original uniform moment condition is equivalent to a one-sided bound
on the real part of a single primitive-fraction sum. Positive ray angles may
depend on the height, abscissa, center and primitive fraction, with no uniform
positive lower bound. -/
theorem uniformGaussianMollifiedMoment_iff_primitiveTwists {θ ε δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδhi : δ ≤ 1)
    (ψ : ℝ → ℝ → ℝ → ℕ × ℕ → ℝ)
    (hψ : ∀ T σ u : ℝ, 1 < T → ∀ q ∈
      (gaussianMollifierIndexPairs (T ^ θ) ε).image primitiveTwistIndex,
      ψ T σ u q ∈ Ioo 0 Real.pi) :
    UniformGaussianMollifiedMoment θ ε δ ↔
      ∃ η C H : ℝ, 0 < η ∧ 0 ≤ C ∧ 1 < H ∧
        ∀ T : ℝ, H ≤ T → ∀ σ : ℝ,
          1 / 2 + 1 / Real.log (T ^ θ) ≤ σ → σ ≤ 1 / 2 + η →
          ∀ u ∈ Icc (T - T ^ (1 - δ) * Real.log T) (2*T + T ^ (1 - δ) * Real.log T),
            (∑ q ∈ (gaussianMollifierIndexPairs (T ^ θ) ε).image primitiveTwistIndex,
              primitiveTwistWeight (gaussianMollifierIndexPairs (T ^ θ) ε)
                (gaussianMollifierTwistWeight σ (T ^ θ) σ) q *
                  primitiveGaussianRayPair σ (T ^ (1 - δ)) u (ψ T σ u q) q).re ≤
              1 + C * T ^ (-(2*θ) * (σ - 1/2)) := by
  have hφ : Real.pi/2 ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [uniformGaussianMollifiedMoment_iff_estermann_real hθ hδ hδhi hφ]
  constructor <;> rintro ⟨η, C, H, hη, hC, hH, hsum⟩ <;>
    refine ⟨η, C, H, hη, hC, hH, ?_⟩ <;>
    intro T hT σ hσ hση u hu <;>
    have ht : 1 < T := hH.trans_le hT <;>
    have he := mollifiedGaussianEstermannValue_eq_primitiveTwists
      σ (T^θ) ε σ u (Real.rpow_pos_of_pos (zero_lt_one.trans ht) (1-δ)) hφ
        (ψ T σ u) (hψ T σ u ht)
  · rw [← he]
    exact hsum T hT σ hσ hση u hu
  · rw [he]
    exact hsum T hT σ hσ hση u hu

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformGaussianMollifiedMoment_iff_primitiveTwists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformGaussianMollifiedMoment_iff_primitiveTwists

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.mollifiedGaussianMoment_eq_primitiveTwists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mollifiedGaussianMoment_eq_primitiveTwists

end RiemannResearch.Analysis.ConreyBaluyot
