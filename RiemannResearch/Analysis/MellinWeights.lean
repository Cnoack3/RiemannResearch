import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.RealDeriv

import RiemannResearch.Analysis.MellinProgressions

/-!
# From the twisted progression bound to a weighted integral

Abel summation for both orientations of a shifted prime uses the same positive
block. The frequency remains inside the main phase. Only the residual weight
contributes its endpoint sizes and its integrated absolute derivative.
-/
noncomputable section
open scoped BigOperators Topology Interval
open ArithmeticFunction Complex Filter Finset MeasureTheory
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open RiemannResearch.Analysis.MellinProgressions

namespace RiemannResearch.Analysis.MellinWeights

/-- Logarithmically weighted genuine primes in one residue class. -/
def coeff (q a : ℕ) (u : ℝ) (k : ℕ) : ℂ :=
  if k % q = a % q then
    if k.Prime then (Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I) else 0
  else 0

def phase (q : ℕ) (u t : ℝ) := (t : ℂ) ^ ((u : ℂ) * I) / (q.totient : ℂ)

def primitive (q : ℕ) (u t : ℝ) : ℂ :=
  ((t : ℂ) ^ (1 + (u : ℂ) * I) / (1 + (u : ℂ) * I)) / (q.totient : ℂ)

theorem prefix_eq (q a x : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.Icc 0 x, coeff q a u k) =
      ∑ k ∈ ((Finset.range (x+1)).filter (fun k => k % q = a % q)).filter Nat.Prime,
        (Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I) := by
  have hr : Finset.Icc 0 x = Finset.range (x+1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hr, Finset.sum_filter, Finset.sum_filter]
  rfl

theorem phase_norm (q : ℕ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖phase q u t‖ ≤ 1 := by
  rw [phase, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_natCast]
  simp only [mul_I_re, ofReal_im, neg_zero, Real.rpow_zero]
  by_cases hq : q.totient = 0
  · simp [hq]
  have hone : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  exact div_le_self zero_le_one hone

theorem primitive_integral (q : ℕ) (u a b : ℝ) :
    (∫ t in a..b, phase q u t) = primitive q u b - primitive q u a := by
  unfold phase primitive
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_cpow (Or.inl (by simp)),
    add_comm ((u : ℂ) * I)]
  ring

theorem primitive_nat (q x : ℕ) (u : ℝ) :
    primitive q u x = pole x u / (q.totient : ℂ) := by
  simp only [primitive, pole, ofReal_natCast]

theorem primitive_step (q : ℕ) (u : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ‖primitive q u t - primitive q u ⌊t⌋₊‖ ≤ 1 := by
  rw [← primitive_integral]
  have ht0 : 0 ≤ t := by linarith
  have hfloor := Nat.floor_le ht0
  have hb : ∀ x ∈ Set.uIoc (⌊t⌋₊ : ℝ) t, ‖phase q u x‖ ≤ 1 := by
    intro x hx
    rw [Set.uIoc_of_le hfloor] at hx
    exact phase_norm _ _ ((Nat.cast_nonneg _).trans_lt hx.1)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hfloor)]
  linarith [Nat.lt_floor_add_one t]

/-- The same discrepancy bound holds at every real endpoint in the block. -/
theorem realBlock (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q a X : ℕ) (u t : ℝ),
      0 < q → Nat.Coprime a q → 2 ≤ X → q ≤ X → |u| ≤ X →
      (X : ℝ) ≤ t → t ≤ 2 * (X : ℝ) + 2 →
      ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, coeff q a u k) - primitive q u t‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
  obtain ⟨C, hC, h⟩ := primeBlock hGRH
  refine ⟨C + 4, by positivity, ?_⟩
  intro q a X u t hq ha hX hqX hu hlo hhi
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hfl : X ≤ ⌊t⌋₊ := Nat.le_floor hlo
  have hfu : ⌊t⌋₊ ≤ 2 * X + 2 := by
    have hft := (Nat.floor_le (by linarith : 0 ≤ t)).trans hhi
    exact_mod_cast hft
  have hlog : 1 / 2 ≤ Real.log X := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    exact (by linarith : 1 / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hXR)
  have hone : 1 ≤ 4 * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
    have hroot : 1 ≤ Real.sqrt (X : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ (X : ℝ))
    calc
      _ = 4 * (1 : ℝ) * (1 / 2) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hs := h q a X ⌊t⌋₊ u hq ha hX hfl hfu hqX hu
  rw [prefix_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (primitive q u ⌊t⌋₊) _).trans ?_
  rw [norm_sub_rev (primitive q u ⌊t⌋₊)]
  have hs' := primitive_step q u (by linarith : 1 ≤ t)
  rw [primitive_nat] at hs' ⊢
  exact (add_le_add hs (hs'.trans hone)).trans_eq (by ring)

theorem primitive_deriv (q : ℕ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive q u) (phase q u t) t := by
  let s := 1 + (u : ℂ) * I
  have hs : s ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [s] at h
  have hd : HasDerivAt (fun z : ℂ => z ^ s) (s * (t : ℂ) ^ (s - 1) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)
  have h := (hd.comp_ofReal.div_const s).div_const (q.totient : ℂ)
  rw [mul_one, mul_div_cancel_left₀ _ hs, show s - 1 = (u : ℂ) * I by dsimp [s]; ring] at h
  exact h

theorem phase_integrable (q : ℕ) (u a b : ℝ) :
    IntervalIntegrable (phase q u) volume a b := by
  have hi : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) * I)) volume a b :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))
  change IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) * I) / (q.totient : ℂ))
    volume a b
  simp_rw [div_eq_mul_inv]
  exact hi.mul_const (q.totient : ℂ)⁻¹

/-- The quantity used in the error estimate for a differentiable multiplier. -/
def variationCost (f : ℝ → ℂ) (m n : ℕ) :=
  ‖f n‖ + ‖f m‖ + ∫ t in Set.Ioc (m : ℝ) n, ‖deriv f t‖

/-- Exact partial summation with continuous reference density and discrete data. -/
theorem abelIdentity {m n : ℕ} (hmn : m ≤ n) (c : ℕ → ℂ)
    (f F g : ℝ → ℂ)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) n, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc (m : ℝ) n))
    (hF : ∀ t ∈ Set.Icc (m : ℝ) n, HasDerivAt F (g t) t)
    (hg : IntervalIntegrable g volume (m : ℝ) n) :
    let E (t : ℝ) := (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - F t
    (∑ k ∈ Finset.Ioc m n, f k * c k) - (∫ t in (m : ℝ)..n, f t * g t) =
      f n * E n - f m * E m - ∫ t in Set.Ioc (m : ℝ) n, deriv f t * E t := by
  intro E
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hFC : ContinuousOn F (Set.Icc (m : ℝ) n) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hdf : ∀ t ∈ Set.uIcc (m : ℝ) n, HasDerivAt f (deriv f t) t := by
    rw [Set.uIcc_of_le hmn']
    exact fun t ht => (hf t ht).hasDerivAt
  have hdF : ∀ t ∈ Set.uIcc (m : ℝ) n, HasDerivAt F (g t) t := by
    rw [Set.uIcc_of_le hmn']
    exact hF
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdf hdF
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hmn').mpr hi) hg
  rw [intervalIntegral.integral_of_le hmn'] at hparts
  have hsum := sum_mul_eq_sub_sub_integral_mul' c hmn hf hi
  have ha := (integrableOn_mul_sum_Icc c (m := 0) (Nat.cast_nonneg m) hi).mono_set
    Set.Ioc_subset_Icc_self
  have hb := (hi.mul_continuousOn hFC isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [hsum, intervalIntegral.integral_of_le hmn', hparts]
  simp only [E, Nat.floor_natCast, mul_sub]
  rw [integral_sub ha hb, intervalIntegral.integral_of_le hmn']
  ring

set_option maxHeartbeats 800000 in
-- The common discrepancy function appears in two endpoint terms and one integral.
/-- Bounded cumulative discrepancy transfers with cost given by the two endpoints
and the integrated absolute derivative. -/
theorem abelBound {m n : ℕ} (hmn : m ≤ n) (c : ℕ → ℂ)
    (f F g : ℝ → ℂ) (B : ℝ)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) n, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc (m : ℝ) n))
    (hF : ∀ t ∈ Set.Icc (m : ℝ) n, HasDerivAt F (g t) t)
    (hg : IntervalIntegrable g volume (m : ℝ) n)
    (hB : ∀ t ∈ Set.Icc (m : ℝ) n, ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - F t‖ ≤ B) :
    ‖(∑ k ∈ Finset.Ioc m n, f k * c k) - (∫ t in (m : ℝ)..n, f t * g t)‖ ≤
      variationCost f m n * B := by
  let E (t : ℝ) := (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - F t
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he (t : ℝ) (ht : t ∈ Set.Icc (m : ℝ) n) :
      ‖f t * E t‖ ≤ ‖f t‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)
  have hd : Integrable (deriv f) (volume.restrict (Set.Ioc (m : ℝ) n)) :=
    hi.mono_set Set.Ioc_subset_Icc_self
  have herr : ‖∫ t in Set.Ioc (m : ℝ) n, deriv f t * E t‖ ≤
      (∫ t in Set.Ioc (m : ℝ) n, ‖deriv f t‖) * B := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hd.norm.mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
  rw [abelIdentity hmn c f F g hf hi hF hg, variationCost, add_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (he n ⟨hmn', le_rfl⟩) (he m ⟨le_rfl, hmn'⟩))) herr)

/-- With m=X or m=X+2, and n=m+X, this is the same estimate for the prime
at either endpoint of the pair. All constants are independent of the frequency
and multiplier. -/
theorem weightedPrimeBlock (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q a X m n : ℕ) (u : ℝ) (f : ℝ → ℂ),
      0 < q → Nat.Coprime a q → 2 ≤ X → q ≤ X → |u| ≤ X →
      X ≤ m → m ≤ n → n ≤ 2 * X + 2 →
      (∀ t ∈ Set.Icc (m : ℝ) n, DifferentiableAt ℝ f t) →
      IntegrableOn (deriv f) (Set.Icc (m : ℝ) n) →
      ‖(∑ k ∈ ((Finset.Ioc m n).filter (fun k => k % q = a % q)).filter Nat.Prime,
          f k * ((Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I))) -
        (∫ t in (m : ℝ)..n, f t * phase q u t)‖ ≤
        variationCost f m n * (D * Real.sqrt (X : ℝ) * Real.log X ^ 2) := by
  obtain ⟨D, hD, h⟩ := realBlock hGRH
  refine ⟨D, hD, ?_⟩
  intro q a X m n u f hq ha hX hqX hu hm hmn hn hf hi
  have hx : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hm' : (X : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ 2 * (X : ℝ) + 2 := by exact_mod_cast hn
  have hb := abelBound hmn (coeff q a u) f (primitive q u) (phase q u)
    (D * Real.sqrt (X : ℝ) * Real.log X ^ 2) hf hi
    (fun t ht => primitive_deriv q u (by linarith [ht.1]))
    (phase_integrable q u m n)
    (fun t ht => h q a X u t hq ha hX hqX hu (hm'.trans ht.1) (ht.2.trans hn'))
  simpa only [Finset.sum_filter, coeff, mul_ite, mul_zero] using hb

#print axioms weightedPrimeBlock


end RiemannResearch.Analysis.MellinWeights
