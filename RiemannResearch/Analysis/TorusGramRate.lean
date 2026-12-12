/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TorusGramUniform
import RiemannResearch.Analysis.TorusGramIdentity
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.FMZPrimeCriticalEndpoint
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Explicit uniform covariance rates for integer logarithms

For p = min(s, 2), interpolation of the rational-mode log-log estimate
with the total occurrence bound costs (log log T)^p / (log T)^(p-1).
The constants are independent of the rank and the amplitude list.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZQuantitativeEndpoint PrimeTorusHaar

variable {d : ℕ}

def logDirection (b : Fin d → ℕ) (i : Fin d) : ℝ := Real.log (b i : ℝ) / (2 * Real.pi)

def gramRate (s T : ℝ) : ℝ :=
  (Real.log (Real.log T)) ^ (min s 2) / (Real.log T) ^ (min s 2 - 1)

theorem gramRate_zero {s : ℝ} (hs : 1 < s) : Tendsto (gramRate s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop (min s 2)
    (sub_pos.mpr (lt_min hs (by norm_num)))).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop

/-- The cap by the total number of actual occurrences saves a fractional
power of log log T compared with applying the raw quadratic estimate alone. -/
theorem integer_mode_rate (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Mode d,
      ‖signedMode T (angularHom (logDirection b) k)‖ ≤ C * gramRate s T * cost s k := by
  obtain ⟨A, hA, hcount⟩ := exists_normalized_ordinate_bound
  obtain ⟨K, hK, hmode⟩ := eventually_prime_mode_loglog b hb
  let B := 1 / (Real.pi * Real.exp 1)
  let C := A + B + K
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmode, eventually_ge_atTop (9 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T h hT hL hq k
  let L := Real.log T
  let q := Real.log L
  let z := 1 + ‖k‖
  let p := min s 2
  let v := angularHom (logDirection b) k
  have hp : 1 < p := lt_min hs (by norm_num)
  change 1 ≤ q at hq
  change 1 ≤ L at hL
  have hL' := zero_lt_one.trans_le hL
  have hq' := zero_lt_one.trans_le hq
  have hz : 1 ≤ z := by simp [z]
  have hz' := zero_lt_one.trans_le hz
  have hm := le_min (mul_nonneg hq'.le hz'.le) hL'.le
  have he : ‖signedMode T v‖ ≤ C / L * (min (q * z) L) ^ 2 := by
    rcases le_total (q * z) L with hle | hle
    · rw [min_eq_left hle]
      have hh : ‖signedMode T v‖ ≤ K * (q^2 / L) * z^2 := h k
      refine hh.trans ?_
      calc
        _ = K / L * (q * z) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by unfold C; linarith) hL'.le) (sq_nonneg _)
    · rw [min_eq_right hle, show C / L * L^2 = C * L by field_simp]
      have hu : ‖signedMode T v‖ ≤ A*L+B := (norm_signedMode_le_raw T v).trans
        (add_le_add (hcount T v hT) le_rfl)
      unfold C
      nlinarith only [hu, mul_le_mul_of_nonneg_left hL hB.le, mul_pos hK hL']
  refine he.trans ((cap_bound hC.le hp (min_le_right ..) hL' hm
    (min_le_right ..) (min_le_left ..)).trans ?_)
  rw [Real.mul_rpow hq'.le hz'.le]
  change C / L^(p-1) * (q^p * z^p) ≤ C * (q^p / L^(p-1)) * z^s
  refine (le_of_eq (show C / L^(p-1) * (q^p * z^p) =
    C * (q^p / L^(p-1)) * z^p by ring)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz (min_le_left ..))
    (by positivity)

/-- All positive integer bases, including repetitions and bases equal to one. -/
theorem integer_laws (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) {s : ℝ} (hs : 1 < s)
    {L : Type*} (k : L → Mode d) :
    CovarianceLaw (logDirection b) k s ∧ SecondMomentLaw (logDirection b) k s := by
  obtain ⟨C, _, h⟩ := integer_mode_rate b hb hs
  have hu : Uniform (angularHom (logDirection b)) (cost s) := by
    intro ε hε
    have ht := (gramRate_zero hs).const_mul C
    rw [mul_zero] at ht
    filter_upwards [h, ht.eventually (ge_mem_nhds hε)] with T hh hr m
    exact (hh m).trans (mul_le_mul_of_nonneg_right hr (cost_pos _ _).le)
  have hp : PairSmall (logDirection b) k s := by
    intro ε hε
    filter_upwards [hu.small ε hε] with X hX p h1 h2
    exact (hX (k p.1 - k p.2) h1 h2).trans
      (mul_le_mul_of_nonneg_left (cost_sub_le (by linarith) _ _) hε.le)
  exact ⟨(covariance_iff_small _ _ hs).mpr hp, (secondMoment_iff_small _ _ hs).mpr hp⟩

/-- A single threshold and a single constant work for every finite matrix,
with arbitrary rank, frequencies, amplitudes and translation at each height. -/
theorem integer_gram_rate (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (I : Type) [Fintype I] [DecidableEq I] (k : I → Mode d) (a : I → ℂ)
        (x : Torus (Fin d)),
      hsSq (residual (logDirection b) k a x T) ≤
          (C * gramRate s T) ^ 2 * (budget s k a) ^ 2 ∧
        |traceError (logDirection b) k a x T| ≤
          C * gramRate s T * (1 + 2 * (1 / (Real.pi * Real.exp 1))) * (budget s k a) ^ 2 := by
  obtain ⟨C, hC, h⟩ := integer_mode_rate b hb hs
  have ht := (gramRate_zero hs).const_mul C
  rw [mul_zero] at ht
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, ht.eventually (ge_mem_nhds zero_lt_one), eventually_count_pos,
    eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hh hr hn hT hL I _ _ k a x
  have hδ : 0 ≤ C * gramRate s T :=
    mul_nonneg hC.le (div_nonneg (Real.rpow_nonneg (Real.log_nonneg hL) _)
      (Real.rpow_nonneg (zero_le_one.trans hL) _))
  have hs' : 0 ≤ s := by linarith
  have hp (i j : I) : ‖signedMode T (gap (logDirection b) k i j)‖ ≤
      C * gramRate s T * (cost s (k i) * cost s (k j)) :=
    (hh (k i - k j)).trans (mul_le_mul_of_nonneg_left (cost_sub_le hs' _ _) hδ)
  rw [hsSq_residual _ _ _ _ hn, traceError_eq _ _ _ _ hn hT]
  constructor
  · refine (le_abs_self _).trans (abs_pairSum_le _ _ _ (s := s) ?_)
    intro i j
    rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp i j) 2
  · exact abs_pairSum_le _ _ _ (s := s) (fun i j => powerError_le hr
      (one_le_mul_of_one_le_of_one_le (one_le_cost hs' _) (one_le_cost hs' _)) (hp i j))

/-- info: 'RiemannResearch.Analysis.OrbitGram.integer_gram_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_gram_rate

end RiemannResearch.Analysis.OrbitGram
