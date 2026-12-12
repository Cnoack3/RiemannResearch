import RiemannResearch.Analysis.FMZPrimeDerivativeRate
import RiemannResearch.Analysis.FMZWeightedRow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Interpolation of the exact signed FMZ row

The larger of the two endpoint weights is used separately below and above
an arbitrary radius. These estimates apply to the actual signed statistic.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem eventually_distinct_prime_bare_dual {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      rowMass T (primeHom p) weight ≤ K * (Real.log T) ^ (-(2 * cubeExponent d)) := by
  obtain ⟨C, hC, hb⟩ := eventually_distinct_prime_signed_rate p hp hinj hslope hD
  refine ⟨C ^ 2, pow_pos hC _, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hb hT
  obtain ⟨a, ha, hu, hval⟩ := (isGreatest_signedError (zero_lt_one.trans hT) (primeHom p)
    weight weight_pos (inverse_summable d)).1
  change (∑' k, energy a k) ≤ 1 at hu
  have hN : energyNorm a ≤ 1 := by simpa only [energyNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hL := Real.log_pos hT
  have h0 : 0 ≤ rowMass T (primeHom p) weight :=
    tsum_nonneg fun k => div_nonneg (sq_nonneg _) (weight_pos k).le
  have h1 : Real.sqrt (rowMass T (primeHom p) weight) ≤ C / (Real.log T) ^ cubeExponent d := by
    change ‖signedError T (primeHom p) a‖ = Real.sqrt (rowMass T (primeHom p) weight) at hval
    rw [← hval]
    exact (hb a ha).trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hN hC.le).trans_eq (mul_one C)) (Real.rpow_nonneg hL.le _))
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt h0, div_pow] at h
  refine h.trans_eq ?_
  rw [← Real.rpow_natCast ((Real.log T) ^ cubeExponent d) 2, ← Real.rpow_mul hL.le,
    Real.rpow_neg hL.le, div_eq_mul_inv]
  congr 3 <;> push_cast <;> ring

theorem derivative_dominates {d : ℕ} (k : Mode d) : weight k ≤ derivativeWeight k := by
  rw [derivativeWeight_eq]
  exact le_mul_of_one_le_right (weight_pos k).le <| one_le_pow₀
    (by linarith [norm_nonneg k] : (1 : ℝ) ≤ 1 + ‖k‖)

theorem power_dominates {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Mode d) : weight k ≤ powerWeight s k :=
  le_mul_of_one_le_right (weight_pos k).le <| Real.one_le_rpow
    (by linarith [norm_nonneg k]) (by positivity)

theorem log_dominates {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (k : Mode d) : weight k ≤ logWeight q k :=
  le_mul_of_one_le_right (weight_pos k).le <| Real.one_le_rpow
    (by linarith [Real.log_nonneg (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖)]) (by positivity)

/-- A two-region comparison of signed dual masses. The multipliers A and B
can depend on height or on the chosen cutoff. -/
theorem rowMass_split {d : ℕ} {T A B : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    (w : Mode d → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomp : ∀ k, 0 < w k ∧ 1 / w k ≤ A / weight k + B / derivativeWeight k) :
    rowMass T v w ≤ A * rowMass T v weight + B * rowMass T v derivativeWeight := by
  let z := fun k => ‖signedMode T (v k)‖ ^ 2
  have h0 := summable_signed_dual hT v weight weight_pos (inverse_summable d)
  have h1 := summable_signed_dual hT v derivativeWeight derivativeWeight_pos
    (inverse_summable_of_weight_le derivative_dominates)
  let g := fun k => A * (z k / weight k) + B * (z k / derivativeWeight k)
  have hg : Summable g := (h0.mul_left A).add (h1.mul_left B)
  have h (k) : z k / w k ≤ g k := by
    have hh := mul_le_mul_of_nonneg_left (hcomp k).2 (sq_nonneg ‖signedMode T (v k)‖)
    dsimp only [g, z]
    rw [mul_add] at hh
    simpa only [div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using hh
  have H : rowMass T v w ≤ ∑' k, g k := by
    apply Real.tsum_le_of_sum_le (fun k => div_nonneg (sq_nonneg _) (hcomp k).1.le)
    intro s
    refine (Finset.sum_le_sum (fun k _ => h k)).trans
      (hg.sum_le_tsum s (fun k _ => (div_nonneg (sq_nonneg _) (hcomp k).1.le).trans (h k)))
  exact H.trans_eq (by dsimp only [g, z, rowMass]; rw [(h0.mul_left A).tsum_add (h1.mul_left B),
    tsum_mul_left, tsum_mul_left])

theorem power_row_split {d : ℕ} {T H s : ℝ} (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (v : Mode d → ℝ) :
    rowMass T v (powerWeight s) ≤ (H ^ (2 * s))⁻¹ * rowMass T v weight +
      H ^ (2 * (1 - s)) * rowMass T v derivativeWeight := by
  apply rowMass_split hT v _ (by positivity) (by positivity)
  intro k
  let x := 1 + ‖k‖
  have hx : 0 < x := by dsimp [x]; positivity
  have hw := weight_pos k
  refine ⟨mul_pos hw (Real.rpow_pos_of_pos hx _), ?_⟩
  by_cases h : H ≤ x
  · apply le_trans _ (le_add_of_nonneg_right (div_nonneg (by positivity) (derivativeWeight_pos k).le))
    have hpow := Real.rpow_le_rpow hH.le h (by positivity : 0 ≤ 2 * s)
    calc
      _ ≤ 1 / (weight k * H ^ (2 * s)) := one_div_le_one_div_of_le
        (mul_pos hw (Real.rpow_pos_of_pos hH _)) (mul_le_mul_of_nonneg_left hpow hw.le)
      _ = _ := by ring
  · apply le_trans _ (le_add_of_nonneg_left (div_nonneg (by positivity) hw.le))
    rw [derivativeWeight_eq]
    change 1 / (weight k * x ^ (2 * s)) ≤ H ^ (2 * (1 - s)) / (weight k * x ^ 2)
    have hp := Real.rpow_le_rpow hx.le (le_of_not_ge h) (by linarith : 0 ≤ 2 * (1 - s))
    have he : (x ^ 2 : ℝ) = x ^ (2 * s) * x ^ (2 * (1 - s)) := by
      rw [← Real.rpow_add hx, ← Real.rpow_two]; congr 1; ring
    apply (div_le_div_iff₀ (mul_pos hw (Real.rpow_pos_of_pos hx _)) (mul_pos hw (pow_pos hx _))).2
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hw.le (Real.rpow_nonneg hx.le (2 * s)))]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
