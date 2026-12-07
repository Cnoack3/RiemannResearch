import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import RiemannResearch.Analysis.MellinDifferenceBounds
import RiemannResearch.Analysis.ModFourFiniteMellin

/-!
# Paired midpoint corrections for the Dirichlet beta function

Two consecutive corrections to the centered alternating head form a second
difference of the Mellin power. A backward integral comparison sums their
norms. This is the analytic tail bound used in the conductor-four rectangle
and disk computations in `FINITE_ARITHMETIC_CHECKS_20261207.md`.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace RiemannResearch.ImprimitiveEuler.ModFourTrial

private def powerAt (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)

private theorem edge_power (s : ℂ) (n : ℕ) :
    ((oddEdge n : ℝ) : ℂ) ^ s = powerAt s (2 * (n : ℝ) + 1) := by
  let d : ℝ := 2 * (n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  change ((1 / d : ℝ) : ℂ) ^ s = (d : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hd).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'),
    ← Complex.ofReal_log (one_div_pos.mpr hd).le, ← Complex.ofReal_log hd.le,
    one_div, Real.log_inv, Complex.ofReal_neg]
  congr 1
  ring

private theorem bit_succ (n : ℕ) : cellBit (n + 1) = 1 - cellBit n := by
  by_cases hn : n % 2 = 0
  · simp [cellBit, hn, show (n + 1) % 2 ≠ 0 by omega]
  · simp [cellBit, hn, show (n + 1) % 2 = 0 by omega]

private theorem bit_sign (n : ℕ) : cellBit n - 1 / 2 = (-1 : ℂ) ^ n / 2 := by
  induction n with
  | zero => norm_num [cellBit]
  | succ n ih =>
    rw [bit_succ, pow_succ]
    linear_combination -ih

/-- The recursive Mellin head equals the alternating Dirichlet polynomial
with half weight on its last odd term. -/
theorem centeredHead_eq_odd_sum (s : ℂ) (n : ℕ) :
    centeredHead s n = (∑ k ∈ Finset.range n,
      (-1 : ℂ) ^ k * ((2 * (k : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
      ((-1 : ℂ) ^ n / 2) * ((2 * (n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
  induction n with
  | zero => norm_num [centeredHead]
  | succ n ih =>
    rw [centeredHead, ih, Finset.sum_range_succ, bit_sign, pow_succ, edge_power, edge_power]
    unfold powerAt
    ring

/-- The signed increment of the midpoint head over two odd cells. -/
theorem centeredHead_pair_sub (s : ℂ) (n : ℕ) :
    centeredHead s (n + 2) - centeredHead s n =
      ((-1 : ℂ) ^ n / 2) *
        (((oddEdge n : ℝ) : ℂ) ^ s - 2 * ((oddEdge (n + 1) : ℝ) : ℂ) ^ s +
          ((oddEdge (n + 2) : ℝ) : ℂ) ^ s) := by
  rw [show centeredHead s (n + 2) = centeredHead s (n + 1) + _ from rfl,
    show centeredHead s (n + 1) = centeredHead s n + _ from rfl, bit_sign, bit_sign, pow_succ]
  ring

private theorem second_power_bound {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖powerAt s a - 2 * powerAt s (a + 2) + powerAt s (a + 4)‖ ≤
      4 * (‖s * (s + 1)‖ * a ^ (-s.re - 2)) := by
  let D := fun x : ℝ => powerAt s x - 2 * powerAt s (x + 1) + powerAt s (x + 2)
  have hd (x : ℝ) (hx : a ≤ x) : ‖D x‖ ≤ ‖s * (s + 1)‖ * a ^ (-s.re - 2) := by
    apply RiemannResearch.Analysis.Cesaro.norm_second_difference_le (powerAt s)
      (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
      (fun t : ℝ => s * (s + 1) * (t : ℂ) ^ (-s - 2))
    · exact fun t ht => RiemannResearch.Analysis.Cesaro.power_hasDerivAt s hs t
        (ha.trans_le (hx.trans ht.1))
    · exact fun t ht => RiemannResearch.Analysis.Cesaro.power_derivative_hasDerivAt s hs t
        (ha.trans_le (hx.trans ht.1))
    · intro t ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le (hx.trans ht.1))]
      simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha (hx.trans ht.1) (by linarith)) (norm_nonneg _)
  have hsum : powerAt s a - 2 * powerAt s (a + 2) + powerAt s (a + 4) =
      (D a + D (a + 1)) + (D (a + 1) + D (a + 2)) := by
    dsimp only [D]
    rw [show a + 1 + 1 = a + 2 by ring, show a + 1 + 2 = a + 3 by ring,
      show a + 2 + 1 = a + 3 by ring, show a + 2 + 2 = a + 4 by ring]
    ring
  rw [hsum]
  calc
    _ ≤ (‖D a‖ + ‖D (a + 1)‖) + (‖D (a + 1)‖ + ‖D (a + 2)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by linarith only [hd a le_rfl, hd (a + 1) (by linarith), hd (a + 2) (by linarith)]

private theorem pair_bound {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖centeredHead s (n + 2) - centeredHead s n‖ ≤
      2 * (‖s * (s + 1)‖ * (2 * (n : ℝ) + 1) ^ (-s.re - 2)) := by
  have hb : ‖(-1 : ℂ) ^ n / 2‖ = 1 / 2 := by simp [norm_pow]
  rw [centeredHead_pair_sub, norm_mul, hb, edge_power, edge_power, edge_power]
  push_cast
  rw [show 2 * ((n : ℝ) + 1) + 1 = (2 * n + 1) + 2 by ring,
    show 2 * ((n : ℝ) + 2) + 1 = (2 * n + 1) + 4 by ring]
  linarith only [second_power_bound hs (by positivity : 0 < 2 * (n : ℝ) + 1)]

private theorem backward_step {σ d : ℝ} (hσ : 0 < σ) (hd : 4 < d) :
    4 * (σ + 1) * d ^ (-σ - 2) ≤ (d - 4) ^ (-σ - 1) - d ^ (-σ - 1) := by
  have hpos : 0 < d - 4 := by linarith
  let f := fun t : ℝ => t ^ (-σ - 1)
  have hder (t : ℝ) (ht : d - 4 ≤ t) : HasDerivAt f ((-σ - 1) * t ^ (-σ - 2)) t := by
    simpa only [f, show -σ - 1 - 1 = -σ - 2 by ring] using
      (Real.hasDerivAt_rpow_const (x := t) (p := -σ - 1) (Or.inl (hpos.trans_le ht).ne'))
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (f := f)
    (f' := fun t : ℝ => (-σ - 1) * t ^ (-σ - 2)) (show d - 4 < d by linarith)
    (fun t ht => (hder t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hder t ht.1.le)
  have hpow := Real.rpow_le_rpow_of_nonpos (hpos.trans hc.1) hc.2.le
    (show -σ - 2 ≤ 0 by linarith)
  have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ σ + 1 by linarith)
  dsimp only [f] at he
  rw [show d - (d - 4) = 4 by ring] at he
  linarith only [he, hh]

private def tailBound (s : ℂ) (n : ℕ) : ℝ :=
  (‖s * (s + 1)‖ / (2 * (s.re + 1))) * (2 * (n : ℝ) - 3) ^ (-s.re - 1)

private theorem pair_le_budget_drop {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 2 ≤ n) :
    ‖centeredHead s (n + 2) - centeredHead s n‖ ≤ tailBound s n - tailBound s (n + 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let d : ℝ := 2 * (n : ℝ) + 1
  have hd : 4 < d := by dsimp [d]; linarith
  have h := mul_le_mul_of_nonneg_left (backward_step hs hd)
    (div_nonneg (norm_nonneg (s * (s + 1))) (by positivity : 0 ≤ 2 * (s.re + 1)))
  apply (pair_bound hs n).trans
  unfold tailBound
  push_cast
  rw [show 2 * ((n : ℝ) + 2) - 3 = d by dsimp [d]; ring, show 2 * (n : ℝ) - 3 = d - 4 by dsimp [d]; ring]
  change 2 * (‖s * (s + 1)‖ * d ^ (-s.re - 2)) ≤ _
  calc
    _ = (‖s * (s + 1)‖ / (2 * (s.re + 1))) * (4 * (s.re + 1) * d ^ (-s.re - 2)) := by
      field_simp [show s.re + 1 ≠ 0 by linarith]
      ring
    _ ≤ _ := h.trans_eq (by ring)

private theorem head_converges {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    Tendsto (centeredHead s) atTop (𝓝 (chiFour.LFunction s)) := by
  have hf : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ 2 * k + 1 by
      linarith [Nat.cast_nonneg (α := ℝ) k]) tendsto_natCast_atTop_atTop
  have h0 : Tendsto oddEdge atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0)
    simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hf)
  have hp : Tendsto (fun k : ℕ => oddEdge k ^ s.re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp h0)
  have hmajor : Tendsto (fun k : ℕ => ‖s‖ * (oddEdge k ^ s.re / (2 * s.re)))
      atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero] using ((hp.div_const (2 * s.re)).const_mul ‖s‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hmajor
  intro k
  rw [norm_sub_rev]
  exact centeredHead_error hs hs' k

/-- The paired tail loses one additional power of the odd cutoff, uniformly
in the truncation index for each point of the open critical strip. -/
theorem centeredHead_accelerated_error {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖chiFour.LFunction s - centeredHead s n‖ ≤
      ‖s * (s + 1)‖ / (2 * (s.re + 1) * (2 * (n : ℝ) - 3) ^ (s.re + 1)) := by
  have htel (k : ℕ) : ‖centeredHead s (n + 2 * k) - centeredHead s n‖ ≤
      tailBound s n - tailBound s (n + 2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + 2 * (k + 1) = (n + 2 * k) + 2 by omega]
      have h := pair_le_budget_drop (s := s) hs (show 2 ≤ n + 2 * k by omega)
      have ht := dist_triangle (centeredHead s ((n + 2 * k) + 2)) (centeredHead s (n + 2 * k)) (centeredHead s n)
      simp only [dist_eq_norm] at ht
      exact ht.trans ((add_le_add h ih).trans_eq (by ring))
  have hindex : Tendsto (fun k : ℕ => n + 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => show k ≤ n + 2 * k by omega) tendsto_id
  have hlim : Tendsto (fun k : ℕ => ‖centeredHead s (n + 2 * k) - centeredHead s n‖)
      atTop (𝓝 ‖chiFour.LFunction s - centeredHead s n‖) := by
    simpa only [Function.comp_def] using
      (((head_converges hs hs').comp hindex).sub_const (centeredHead s n)).norm
  have hB (k : ℕ) : 0 ≤ tailBound s (n + 2 * k) := by
    have hk : (2 : ℝ) ≤ (n + 2 * k : ℕ) := by exact_mod_cast (show 2 ≤ n + 2 * k by omega)
    unfold tailBound
    exact mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (Real.rpow_nonneg (by linarith) _)
  have h := le_of_tendsto' hlim (fun k => (htel k).trans (sub_le_self _ (hB k)))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply h.trans_eq
  unfold tailBound
  rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg (by linarith : 0 ≤ 2 * (n : ℝ) - 3)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms centeredHead_eq_odd_sum
#print axioms centeredHead_pair_sub
#print axioms centeredHead_accelerated_error

end RiemannResearch.ImprimitiveEuler.ModFourTrial
