import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ParetoPrimeHaar
import RiemannResearch.RH.ChebyshevParetoEnergy
import RiemannResearch.RH.ParetoWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual FMZ covariance and Pareto reconstruction of the Chebyshev error

Source: user-provided argument, Prime-power vector spaces, zeta-zero sampling,
and the topology of the RH obstruction (2026), sections 4 and 7, for the
centering convention and energy target. We keep the empirical mean product
and decode every jump from actual ordinate sums. All cutoffs are fixed
before the height limit. No local spacing law is used.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.FMZPareto
open ActualZeroOrdinate ParetoPrimeHaar
open RiemannResearch.RH.Pareto RiemannResearch.RH.ChebyshevMidpoint
open RiemannResearch.ChebyshevCell

def response (T : ℝ) (n m : ℕ) : ℂ :=
  centeredRationalOrdinate T n m / (T : ℂ)

def scale (T : ℝ) : ℂ := (T : ℂ) / (Ncount 0 T : ℂ)

def moment (T : ℝ) (n m : ℕ) : ℂ :=
  ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (Ncount 0 T : ℂ)

def covariance (T : ℝ) (n m : ℕ) : ℂ :=
  moment T n m - moment T n 1 * conj (moment T m 1)

theorem moment_exact (T : ℝ) (n m : ℕ) (ht : T ≠ 0) (hc : 0 < Ncount 0 T) :
    moment T n m = (if n = m then 1 else 0) + scale T * response T n m := by
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hz : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold moment scale response centeredRationalOrdinate
  by_cases h : n = m <;> simp only [h, if_true, if_false] <;> field_simp <;> ring

/-- The rank-one subtraction survives at every positive height with samples. -/
theorem covariance_exact (T : ℝ) {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (ht : T ≠ 0) (hc : 0 < Ncount 0 T) :
    covariance T n m - (if n = m then 1 else 0) =
      scale T * (response T n m -
        scale T * response T n 1 * conj (response T m 1)) := by
  have hs : conj (scale T) = scale T := by simp [scale]
  unfold covariance
  rw [moment_exact T n m ht hc, moment_exact T n 1 ht hc, moment_exact T m 1 ht hc,
    if_neg hn.ne', if_neg hm.ne', zero_add, zero_add, map_mul, hs]
  ring

theorem response_limit {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Tendsto (fun T => response T n m) atTop (𝓝 (rationalFMZMain n m)) :=
  tendsto_centeredRationalOrdinate_div hn hm

theorem centered_limit {n m : ℕ} (hn : 1 < n) (hm : 1 < m) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ) / (T : ℂ)) *
      (covariance T n m - (if n = m then 1 else 0))) atTop
        (𝓝 (rationalFMZMain n m)) := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_complex_height_div_count
  have h := (response_limit hn.le hm.le).sub
    ((hs.mul (response_limit hn.le le_rfl)).mul (response_limit hm.le le_rfl).star)
  simp only [zero_mul, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hc ht
  have hnz : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have htz : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [covariance_exact T hn hm ht.ne' hc]
  change _ = _ * (scale T * _)
  rw [← mul_assoc, show (Ncount 0 T : ℂ) / (T : ℂ) * scale T = 1 by
    unfold scale
    field_simp, one_mul]
  rfl

/-- The true empirical covariance for two arbitrary lists of nonconstant
integer words. Lists can be supported on one prime, or on different primes. -/
theorem polynomial_limit {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (n : ι → ℕ) (m : κ → ℕ) (a : ι → ℂ) (b : κ → ℂ)
    (hn : ∀ i ∈ s, 1 < n i) (hm : ∀ j ∈ t, 1 < m j) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ) / (T : ℂ)) *
      (∑ i ∈ s, ∑ j ∈ t, (a i * conj (b j)) *
        (covariance T (n i) (m j) - (if n i = m j then 1 else 0))))
      atTop (𝓝 (∑ i ∈ s, ∑ j ∈ t, (a i * conj (b j)) * rationalFMZMain (n i) (m j))) := by
  simp_rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro j hj
  apply ((centered_limit (hn i hi) (hm j hj)).const_mul (a i * conj (b j))).congr'
  filter_upwards with T
  exact mul_left_comm _ _ _

/-- An unequal pair of positive integer words in a logarithmic band must
have a large product. This is the finite separation step for GUE tests. -/
theorem near_ratio_cost {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {R : ℝ} (hr : 0 < R) (h : Real.log ((b : ℝ) / a) ≤ R) :
    1 ≤ 4 * R ^ 2 * ((a : ℝ) * b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (lt_trans ha hab)
  have hg : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hl := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hl
  rw [Real.log_div hb'.ne' ha'.ne'] at h
  have hw : 1 - (a : ℝ) / b ≤ R := by linarith
  have hu : (1 : ℝ) ≤ 2 * a * R := by
    have he : (b : ℝ) - a ≤ R * b := by
      have hd : ((b : ℝ) - a) / b ≤ R := by
        rwa [sub_div, div_self hb'.ne']
      exact (div_le_iff₀ hb').mp hd
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    by_cases hba : (b : ℝ) ≤ 2 * a
    · nlinarith [mul_le_mul_of_nonneg_left hba hr.le]
    · have hhalf : (1 : ℝ) / 2 ≤ R := by
        apply le_of_mul_le_mul_right _ hb'
        linarith
      nlinarith
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hu 2
  nlinarith [mul_nonneg (sq_nonneg R) (mul_nonneg ha'.le (show 0 ≤ (b:ℝ)-a by linarith))]

def readJump (T : ℝ) (n : ℕ) : ℂ :=
  -(((2 * Real.pi) * Real.sqrt (n : ℝ) : ℝ) : ℂ) * response T n 1

theorem jump_limit (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun T => readJump T n) atTop (𝓝 (ArithmeticFunction.vonMangoldt n : ℂ)) := by
  have h := (response_limit hn le_rfl).const_mul
    (-(((2 * Real.pi) * Real.sqrt (n : ℝ) : ℝ) : ℂ))
  unfold readJump
  convert h using 2
  rcases hn.eq_or_lt with he | ht
  · subst n
    simp [rationalFMZMain]
  · rw [rationalFMZMain, if_pos ht, rationalLandauMain_eq_vonMangoldt_div_sqrt le_rfl ht,
      if_pos (one_dvd _), Nat.div_one, Nat.cast_one, div_one, Complex.ofReal_div]
    have hz : (((2 * Real.pi) * Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp

def readPsi (T : ℝ) (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, readJump T (j + 1)

theorem psi_limit (n : ℕ) :
    Tendsto (fun T => readPsi T n) atTop (𝓝 (psiNat n : ℂ)) := by
  induction n with
  | zero => simp [readPsi]
  | succ n ih =>
    simpa only [readPsi, Finset.sum_range_succ, psiNat_succ, Complex.ofReal_add, jump]
      using ih.add (jump_limit (n + 1) (Nat.succ_pos n))

theorem midpoint_limit (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun T => readPsi T n - readJump T n / 2) atTop (𝓝 (psiMid n : ℂ)) := by
  simpa only [psiMid, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    using (psi_limit n).sub ((jump_limit n hn).div_const 2)

def window (N : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < N then f (n+1) - (center ((n : ℝ)+1) : ℂ) else 0

theorem window_finite (N : ℕ) (f : ℕ → ℂ) : FiniteEnergy (window N f) := by
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  simp only [Finset.mem_range] at hn
  simp [window, hn]

theorem window_norm (N : ℕ) (f : ℕ → ℂ) :
    ‖encode haar (window N f)‖ ^ 2 =
      ∑ n ∈ Finset.range N, paretoWeight n * ‖f (n+1) - (center ((n : ℝ)+1) : ℂ)‖ ^ 2 := by
  rw [encode_norm haar _ (window_finite N f), tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp [window, Finset.mem_range.mp hn]
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp [window, hn]

/-- An actual Haar coefficient recovers each complete arithmetic cell. -/
theorem decode_limit {n N : ℕ} (h : n < N) :
    Tendsto (fun T => inner ℂ (vector haar n) (encode haar (window N (readPsi T))) /
      (Real.sqrt (paretoWeight n) : ℂ) + (center ((n : ℝ)+1) : ℂ))
      atTop (𝓝 (psiNat (n+1) : ℂ)) := by
  simp_rw [decode haar _ (window_finite N _) n]
  simpa only [window, if_pos h, sub_add_cancel] using psi_limit (n+1)

theorem energy_exact (N : ℕ) :
    ‖encode haar (window N (fun n => psiNat n))‖ ^ 2 + deterministicDefect N =
      continuousEnergy N := by
  rw [continuousEnergy_eq_shiftedPareto_add_defect, window_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    paretoWeight, one_div, inv_mul_eq_div]

/-- Fixed-window Pareto-Haar reconstruction, with the exact geometric defect. -/
theorem energy_limit (N : ℕ) :
    Tendsto (fun T => ‖encode haar (window N (readPsi T))‖ ^ 2 + deterministicDefect N)
      atTop (𝓝 (continuousEnergy N)) := by
  rw [← energy_exact]
  simp_rw [window_norm]
  apply Tendsto.add_const
  apply tendsto_finsetSum
  intro n hn
  exact (((psi_limit (n+1)).sub_const (center ((n : ℝ)+1) : ℂ)).norm.pow 2).const_mul _

/-- info: 'RiemannResearch.Analysis.FMZPareto.centered_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_limit

/-- info: 'RiemannResearch.Analysis.FMZPareto.polynomial_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polynomial_limit

/-- info: 'RiemannResearch.Analysis.FMZPareto.near_ratio_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_ratio_cost

/-- info: 'RiemannResearch.Analysis.FMZPareto.midpoint_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_limit

/-- info: 'RiemannResearch.Analysis.FMZPareto.decode_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_limit

/-- info: 'RiemannResearch.Analysis.FMZPareto.energy_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_limit

end RiemannResearch.Analysis.FMZPareto
