import RiemannResearch.Analysis.FSZDiagonal
import RiemannResearch.Analysis.FSZSmallFrequency
import Mathlib.Tactic.FieldSimp

/-!
# Comparing the two real-coefficient form factors

Ford–Soundararajan–Zaharescu, arXiv:0805.2745v3, Conjecture 10 counts
positive heights. A. Perelli, A survey of the Selberg class of L-functions,
II, Proposition 7.1 counts both signs. Signed copies use disjoint sums, so
even repeated ordinates are retained. The central contribution is optional.
-/

noncomputable section
namespace FSZSelberg
open Finset Filter Topology

variable {ι κ : Type*}

def reciprocalMass (s : Finset ι) (γ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, 1 / (1 + γ i)

def signWeight (u x : ℝ) : ℝ := 4 * Real.cos (x * u) / (4 + x^2)

private theorem signWeight_neg (u x : ℝ) : signWeight u (-x) = signWeight u x := by
  simp [signWeight, neg_mul, Real.cos_neg]

theorem cross_weight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : ℝ) :
    |signWeight u (x+y)| ≤ 4 * (1/(1+x)) * (1/(1+y)) := by
  have h : (1+x)*(1+y) ≤ 4 + (x+y) ^ 2 := by
    nlinarith [sq_nonneg (x-1/2), sq_nonneg (y-1/2), mul_nonneg hx hy]
  unfold signWeight
  rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ)<4 by norm_num),
    abs_of_pos (show 0 < 4+(x+y) ^ 2 by positivity)]
  calc
    _ ≤ 4 / ((1+x)*(1+y)) := by
      apply div_le_div₀ (by norm_num) _ (by positivity) h
      linarith [Real.abs_cos_le_one ((x+y)*u)]
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem cross_bound (s : Finset ι) (γ : ι → ℝ) (u : ℝ)
    (hγ : ∀ i ∈ s, 0 ≤ γ i) :
    |∑ i ∈ s, ∑ j ∈ s, signWeight u (γ i + γ j)| ≤
      4 * reciprocalMass s γ ^ 2 := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  unfold reciprocalMass
  rw [sq, ← mul_assoc, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun j hj => ?_
  rw [add_comm (γ i) (γ j)]
  exact cross_weight (hγ j hj) (hγ i hi) u

/-- Both signs of the nonzero ordinates and a finite index for the central zeros. -/
def allPair (s : Finset ι) (γ : ι → ℝ) (z : Finset κ) (u : ℝ) : ℝ :=
  pair ((s.disjSum s).disjSum z)
    (Sum.elim (Sum.elim γ (fun i => -γ i)) (fun _ => 0)) u

private theorem pair_as_weight {α : Type*} (r : Finset α) (g : α → ℝ) (u : ℝ) :
    pair r g u = ∑ i ∈ r, ∑ j ∈ r, signWeight u (g i - g j) := rfl

theorem allPair_eq (s : Finset ι) (γ : ι → ℝ) (z : Finset κ) (u : ℝ) :
    allPair s γ z u = 2 * pair s γ u +
      2 * (∑ i ∈ s, ∑ j ∈ s, signWeight u (γ i + γ j)) +
      4 * (z.card : ℝ) * (∑ i ∈ s, signWeight u (γ i)) + (z.card : ℝ) ^ 2 := by
  have h₁ (x y : ℝ) : signWeight u (-x - y) = signWeight u (x+y) := by
    rw [show -x-y = -(x+y) by ring, signWeight_neg]
  have h₂ (x y : ℝ) : signWeight u (-x - -y) = signWeight u (x-y) := by
    rw [show -x - -y = -(x-y) by ring, signWeight_neg]
  have h₃ : signWeight u 0 = 1 := by norm_num [signWeight]
  unfold allPair
  simp only [pair_as_weight, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
    h₂, h₁, sub_zero, zero_sub, signWeight_neg, neg_neg, h₃, sum_const,
    nsmul_eq_mul, mul_one, ← mul_sum]
  simp only [sub_neg_eq_add]
  ring

theorem allPair_error (s : Finset ι) (γ : ι → ℝ) (z : Finset κ) (u : ℝ)
    (hγ : ∀ i ∈ s, 0 ≤ γ i) :
    |allPair s γ z u - 2 * pair s γ u| ≤
      8 * (reciprocalMass s γ + (z.card : ℝ)) ^ 2 := by
  have hr : |∑ i ∈ s, signWeight u (γ i)| ≤ 4 * reciprocalMass s γ := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    unfold reciprocalMass
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simpa using cross_weight (hγ i hi) (le_refl (0:ℝ)) u
  rw [allPair_eq, abs_le]
  have hc := abs_le.mp (cross_bound s γ u hγ)
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 (Nat.cast_nonneg (α := ℝ) z.card)
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 (Nat.cast_nonneg (α := ℝ) z.card)
  constructor <;> nlinarith only [hc.1, hc.2, hp, hm, sq_nonneg (z.card : ℝ)]

/-- Take w(T) = π/(d T log T). The count normalization is 2 w(T) N(T) → 1.
The error hypothesis follows from a reciprocal sum of order log² T and
bounded central multiplicity. There is no condition on the frequency u(T). -/
theorem allPair_limit (s : ℝ → Finset ι) (γ : ι → ℝ) (z : Finset κ)
    (w u : ℝ → ℝ) {θ : ℝ}
    (hγ : ∀ᶠ T in atTop, ∀ i ∈ s T, 0 ≤ γ i)
    (hN : Tendsto (fun T => w T * 2 * ((s T).card : ℝ)) atTop (𝓝 1))
    (hR : Tendsto (fun T => |w T| * (reciprocalMass (s T) γ + (z.card : ℝ)) ^ 2)
      atTop (𝓝 0))
    (hD : Tendsto (fun T => pair (s T) γ (u T) / (s T).card) atTop (𝓝 θ)) :
    Tendsto (fun T => w T * allPair (s T) γ z (u T)) atTop (𝓝 θ) := by
  have hm : Tendsto (fun T => w T * (2 * pair (s T) γ (u T))) atTop (𝓝 θ) := by
    have hh := hN.mul hD
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_nhds zero_lt_one)] with T ht
    have hne : ((s T).card : ℝ) ≠ 0 := by
      intro he
      change 0 < w T * 2 * ((s T).card : ℝ) at ht
      rw [he, mul_zero] at ht
      exact lt_irrefl _ ht
    field_simp
  have he : Tendsto (fun T =>
      w T * (allPair (s T) γ z (u T) - 2 * pair (s T) γ (u T))) atTop (𝓝 0) := by
    have ht := hR.const_mul 8
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hγ] with T hg
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (allPair_error (s T) γ z (u T) hg)
      (abs_nonneg (w T))).trans_eq (by ring)
  have hh := he.add hm
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun T => by ring)

/-- At any single subcritical power the positive-height law, together with
the two-sided Murty–Perelli formula and the ordinary count estimates, forces
divergent prime mass. Here a n is the absolute logarithmic derivative coefficient. -/
theorem positive_slope_obstruction (s : ℝ → Finset ι) (γ : ι → ℝ) (z : Finset κ)
    (w : ℝ → ℝ) {a : ℕ → ℝ} {θ d : ℝ}
    (hd : 0 < d) (hθ : 0 < θ) (ha : ∀ n, |a n| ≤ d * ArithmeticFunction.vonMangoldt n)
    (hγ : ∀ᶠ T in atTop, ∀ i ∈ s T, 0 ≤ γ i)
    (hN : Tendsto (fun T => w T * 2 * ((s T).card : ℝ)) atTop (𝓝 1))
    (hR : Tendsto (fun T => |w T| * (reciprocalMass (s T) γ + (z.card : ℝ)) ^ 2)
      atTop (𝓝 0))
    (hMP : Tendsto (fun T : ℝ =>
      w T * allPair (s T) γ z (θ * d * Real.log T) -
        (∑' n, mpTerm a (T ^ (θ * d)) n) / (d * T ^ (θ * d) * Real.log T)) atTop (𝓝 0))
    (hp : Summable (fun p : Nat.Primes => logMass a p)) :
    ¬ Tendsto (fun T => pair (s T) γ (θ * d * Real.log T) / (s T).card) atTop (𝓝 θ) := by
  intro hD
  exact slope_forces_divergence hd hθ ha hMP
    (allPair_limit s γ z w (fun T => θ * d * Real.log T) hγ hN hR hD) hp

end FSZSelberg

end
