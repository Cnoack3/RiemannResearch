import RiemannResearch.Analysis.IntegratedThetaPrimeWindows
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponent comparison for the ordinary-prime passage

The power upper estimate for the arithmetic reward and the growing positive
windows are hypotheses. Under them the complete passage has the asserted
growth exponent, including the bounded and subpower subsequence tests.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open ActualInfinitePrimeTorus PrimePhasePassage.SharedArray

/-- Q is the last ordinary prime of the n by 3n³ array. -/
def cutoff (n : ℕ) : ℝ := topPrime n (n^3)

theorem cutoff_two_le (n : ℕ) : 2 ≤ cutoff n := primeValue_two_le _

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have h : n ≤ (n * (3 * n ^ 3) - 1) + 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hm : 1 ≤ 3 * n ^ 3 := by
        have := pow_pos (Nat.pos_of_ne_zero hn) 3
        omega
      have hprod := Nat.mul_le_mul_left n hm
      rw [Nat.mul_one] at hprod
      omega
  change (n : ℝ) ≤ (Nat.nth Nat.Prime (n * (3 * n ^ 3) - 1) : ℝ)
  exact_mod_cast h.trans (Nat.add_two_le_nth_prime _)

def exponent (n : ℕ) : ℝ := Real.log (1 + max 0 (primePassage n)) / Real.log (cutoff n)

theorem exponent_nonneg (n : ℕ) : 0 ≤ exponent n := by
  have hQ : 1 < cutoff n := by linarith [cutoff_two_le n]
  exact div_nonneg (Real.log_nonneg (by linarith [le_max_left 0 (primePassage n)]))
    (Real.log_pos hQ).le

/-- A short interval containing enough primes with a power-sized reward,
uniformly for large n. It is a statement about prime counts and real
integrated-theta values, independent of the path optimizer. -/
def PowerWindows (d : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → q < d → ∀ᶠ n : ℕ in atTop, ∃ u v : ℝ,
    0 ≤ v ∧ v ≤ cutoff n ∧
    Nat.primeCounting' ⌈u⌉₊ + 2 * (3 * n ^ 3) ≤ Nat.primeCounting ⌊v⌋₊ ∧
    ∀ y : ℝ, u ≤ y → y ≤ v → cutoff n ^ q ≤ reward y

/-- The deterministic consequence of the windows, with full path optimization. -/
theorem eventually_primePassage_ge_power {d q : ℝ} (hw : PowerWindows d) (hq : 0 < q)
    (hqd : q < d) : ∀ᶠ n : ℕ in atTop, cutoff n ^ q ≤ primePassage n := by
  filter_upwards [hw q hq hqd, eventually_gt_atTop (0 : ℕ)] with n h hn
  obtain ⟨u, v, hv, hcap, hcount, hslope⟩ := h
  exact value_ge_of_prime_window hn (pow_pos hn 3) hv hcap hcount hslope

/-- A pointwise arithmetic estimate of order x^d bounds the optimizer over
every nonempty array by the same constant times Q^d. -/
theorem primePassage_le_cutoff_power {d C : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (ha : ∀ x : ℝ, 2 ≤ x → reward x ≤ C * x ^ d) {n : ℕ} (hn : 0 < n) :
    primePassage n ≤ C * cutoff n ^ d := by
  apply value_le_of_slope_upper hn (pow_pos hn 3)
  intro j hj r hr
  let m := n ^ 3
  have hidx : j * (3*m) + m + r ≤ n * (3*m) - 1 := by
    have hmul := Nat.mul_le_mul_right (3*m) (show j+1 ≤ n by omega)
    rw [Nat.add_mul, one_mul] at hmul
    change r < m at hr
    omega
  have hQ := primeValue_mono hidx
  exact (ha _ (primeValue_two_le _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [primeValue_two_le (j*(3*m)+m+r)])
      hQ hd) hC)

theorem exponent_le {d C : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (ha : ∀ x : ℝ, 2 ≤ x → reward x ≤ C * x ^ d) {n : ℕ} (hn : 0 < n) :
    exponent n ≤ d + Real.log (1+C) / Real.log (cutoff n) := by
  have hQ : 1 < cutoff n := by linarith [cutoff_two_le n]
  have hQ0 := zero_lt_one.trans hQ
  have hqd := Real.one_le_rpow hQ.le hd
  have h1 := primePassage_le_cutoff_power hd hC ha hn
  have h2 : max 0 (primePassage n) ≤ C * cutoff n ^ d :=
    max_le (mul_nonneg hC (by linarith)) h1
  have h3 : 1 + max 0 (primePassage n) ≤ (1+C) * cutoff n ^ d := by
    rw [add_mul, one_mul]
    exact add_le_add hqd h2
  have hpos : 0 < 1 + max 0 (primePassage n) := by linarith [le_max_left 0 (primePassage n)]
  have hlog := Real.log_le_log hpos h3
  rw [Real.log_mul (by linarith : (1+C) ≠ 0) (Real.rpow_pos_of_pos hQ0 d).ne',
    Real.log_rpow hQ0] at hlog
  unfold exponent
  apply (div_le_iff₀ (Real.log_pos hQ)).2
  rw [add_mul, div_mul_cancel₀ _ (Real.log_pos hQ).ne']
  linarith

theorem exponent_ge_of_power {n : ℕ} {q : ℝ} (h : cutoff n ^ q ≤ primePassage n) :
    q ≤ exponent n := by
  have hQ : 1 < cutoff n := by linarith [cutoff_two_le n]
  have hQ0 := zero_lt_one.trans hQ
  have h2 : cutoff n ^ q ≤ 1 + max 0 (primePassage n) := by
    linarith [le_max_right 0 (primePassage n)]
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hQ0 q) h2
  rw [Real.log_rpow hQ0] at hl
  exact (le_div_iff₀ (Real.log_pos hQ)).2 hl

/-- The exponent assertion under the two arithmetic estimates in the argument. -/
theorem tendsto_exponent {d : ℝ} (hd : 0 ≤ d)
    (hupper : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → reward x ≤ C * x ^ d)
    (hw : PowerWindows d) : Tendsto exponent atTop (𝓝 d) := by
  obtain ⟨C, hC, ha⟩ := hupper
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha'
    by_cases haneg : a < 0
    · exact Eventually.of_forall fun n => haneg.trans_le (exponent_nonneg n)
    · have hq : 0 < (a+d)/2 := by linarith
      have hqd : (a+d)/2 < d := by linarith
      filter_upwards [eventually_primePassage_ge_power hw hq hqd] with n hn
      exact (show a < (a+d)/2 by linarith).trans_le (exponent_ge_of_power hn)
  · intro b hb
    have ht : Tendsto (fun n => Real.log (1+C) / Real.log (cutoff n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp cutoff_tendsto)
    have he := (tendsto_order.mp ht).2 (b-d) (by linarith)
    filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hl := exponent_le hd hC ha hn
    linarith

/-- Cofinal boundedness of the actual positive passage is equivalent to RH
under the sign implication and off-line positive power windows. -/
theorem bounded_subsequence_iff (hs : JohnstonSign) (hw : PowerWindows maximalDisplacement) :
    (∃ C : ℝ, ∃ᶠ n : ℕ in atTop, max 0 (primePassage n) ≤ C) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hRH
    have hdne : maximalDisplacement ≠ 0 := fun h => hRH (maximalDisplacement_eq_zero_iff_RH.mp h)
    have hd : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg hdne.symm
    have hq : 0 < maximalDisplacement/2 := by linarith
    have hqd : maximalDisplacement/2 < maximalDisplacement := by linarith
    have hp : Tendsto (fun n => cutoff n ^ (maximalDisplacement/2)) atTop atTop :=
      (tendsto_rpow_atTop hq).comp cutoff_tendsto
    apply hC
    filter_upwards [eventually_primePassage_ge_power hw hq hqd, hp.eventually_gt_atTop C]
      with n hn h
    exact not_le.mpr ((h.trans_le hn).trans_le (le_max_right 0 _))
  · intro hRH
    refine ⟨0, Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact max_le le_rfl (primePassage_nonpos_of_sign hs hRH hn)

/-- Subpower growth along one unbounded subsequence is equivalent to RH
under precisely the exponent's upper estimate and power windows. -/
theorem subpower_subsequence_iff
    (hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → reward x ≤ C * x ^ maximalDisplacement)
    (hw : PowerWindows maximalDisplacement) :
    (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (exponent ∘ s) atTop (𝓝 0)) ↔
      RiemannHypothesis := by
  have he := tendsto_exponent maximalDisplacement_nonneg hu hw
  constructor
  · rintro ⟨s, hs, h⟩
    exact maximalDisplacement_eq_zero_iff_RH.mp (tendsto_nhds_unique (he.comp hs) h)
  · intro h
    rw [maximalDisplacement_eq_zero_iff_RH.mpr h] at he
    exact ⟨id, tendsto_id, he⟩

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
