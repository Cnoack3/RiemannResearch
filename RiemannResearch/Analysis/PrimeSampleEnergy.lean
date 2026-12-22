import RiemannResearch.Analysis.PrimeSamplePoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordinary-prime mean square by the cubic jump formula

Source: Prime samples and Poisson peaks for zeta multiplicities, p. 2,
equation (4). We use integer upper endpoints, including the jump there.
The finite formula uses no RH or estimate of the number of primes.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeSamplePoisson
open SelbergSharp

def ell (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def level (b x : ℝ) := b - x + Real.sqrt x

def primitive (b x : ℝ) := (level b x)^3 / (3*x^2)

def density (b x : ℝ) := (level b x / x)^2

def remainder (b x : ℝ) :=
  (level b x)^2 / (2*x^2*Real.sqrt x) - 2*(level b x)^3 / (3*x^3)

def cubicJump (p : ℕ) : ℝ :=
  ell p / (p : ℝ)^2 * ((discrepancy p - ell p/2)^2 + (ell p)^2/12)

def primeEnergyTerm (p : ℕ) : ℝ :=
  ell p / (p : ℝ)^2 * discrepancy p ^ 2

def primeEnergy (n : ℕ) : ℝ := (∑ p ∈ Finset.Icc 1 n, primeEnergyTerm p) / Real.log n

theorem cubic_derivative (b x : ℝ) (hx : 0 < x) :
    HasDerivAt (primitive b) (remainder b x - density b x) x := by
  have hf : HasDerivAt (level b) (-1 + 1 / (2 * Real.sqrt x)) x :=
    ((hasDerivAt_id' x).const_sub b).add ((hasDerivAt_id' x).sqrt hx.ne')
  have hd := (hf.pow 3).div (((hasDerivAt_id' x).pow 2).const_mul 3)
    (show 3*x^2 ≠ 0 by positivity)
  have hm : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  convert hd using 1 <;> try rfl
  unfold density remainder
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem theta_succ (n : ℕ) :
    chebyshev (↑(n+1 : ℕ) : ℝ) = chebyshev (n : ℝ) + ell (n+1) := by
  simp only [chebyshev, Nat.floor_natCast, ell]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem theta_cell {n : ℕ} {x : ℝ} (h : x ∈ Set.Ioo (n : ℝ) (↑(n + 1 : ℕ) : ℝ)) :
    chebyshev x = chebyshev n := by
  have he : ⌊x⌋₊ = n := Nat.floor_eq_iff (by linarith [h.1, Nat.cast_nonneg (α := ℝ) n]) |>.mpr
    ⟨h.1.le,by simpa only [Nat.cast_add,Nat.cast_one] using h.2⟩
  simp only [chebyshev,he,Nat.floor_natCast]

theorem primitive_jump (n : ℕ) :
    primitive (chebyshev (↑(n+1:ℕ) : ℝ)) (n+1 : ℕ) -
      primitive (chebyshev n) (n+1 : ℕ) = cubicJump (n+1) := by
  unfold primitive cubicJump discrepancy level
  rw [theta_succ]
  ring

private theorem cell {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ → ℝ)
    (hc : ∀ b : ℝ, ∀ x : ℝ, 0 < x → ContinuousAt (f b) x) :
    IntervalIntegrable (fun x => f (chebyshev x) x) volume (n:ℝ) (n+1 : ℕ) ∧
    (∫ x in (n:ℝ)..(↑(n+1 : ℕ):ℝ), f (chebyshev x) x) =
      ∫ x in (n:ℝ)..(↑(n+1 : ℕ):ℝ), f (chebyshev n) x := by
  have hb : (n:ℝ) ≤ (↑(n+1 : ℕ):ℝ) := by norm_cast; omega
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi : IntervalIntegrable (f (chebyshev n)) volume (n:ℝ) (n+1:ℕ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    exact fun x hx => (hc _ _ (hp.trans_le hx.1)).continuousWithinAt
  have he : Set.EqOn (f (chebyshev n)) (fun x => f (chebyshev x) x)
      (Set.Ioo (n : ℝ) (↑(n + 1 : ℕ) : ℝ)) := fun x hx => by simp only [theta_cell hx]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb] at hi ⊢
    exact hi.congr_fun he measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo he.symm

private theorem density_cont (b x : ℝ) (hx : 0 < x) : ContinuousAt (density b) x := by
  unfold density level
  fun_prop (disch := positivity)

private theorem rem_cont (b x : ℝ) (hx : 0 < x) : ContinuousAt (remainder b) x := by
  unfold remainder level
  fun_prop (disch := positivity)

private theorem step {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (n:ℝ)..(↑(n+1:ℕ):ℝ), density (chebyshev x) x) =
    cubicJump (n+1) - primitive (chebyshev (↑(n+1:ℕ):ℝ)) (n+1:ℕ)
     + primitive (chebyshev n) n +
       ∫ x in (n:ℝ)..(↑(n+1:ℕ):ℝ), remainder (chebyshev x) x := by
  rw [(cell hn density density_cont).2, (cell hn remainder rem_cont).2]
  have hb : (n:ℝ) ≤ (↑(n+1 : ℕ):ℝ) := by norm_cast; omega
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : ∀ x ∈ Set.uIcc (n:ℝ) (↑(n+1:ℕ):ℝ), 0 < x := by
    rw [Set.uIcc_of_le hb]
    exact fun _ hx => hp.trans_le hx.1
  have hd : IntervalIntegrable (density (chebyshev n)) volume (n:ℝ) (n+1:ℕ) :=
    ContinuousOn.intervalIntegrable (fun x hx =>
      (density_cont _ _ (hc x hx)).continuousWithinAt)
  have hr : IntervalIntegrable (remainder (chebyshev n)) volume (n:ℝ) (n+1:ℕ) :=
    ContinuousOn.intervalIntegrable (fun x hx =>
      (rem_cont _ _ (hc x hx)).continuousWithinAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => cubic_derivative (chebyshev n) x (hc x hx)) (hr.sub hd)
  rw [intervalIntegral.integral_sub hr hd] at h
  linarith [primitive_jump n]


private theorem on_prefix {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ → ℝ)
    (hc : ∀ b : ℝ, ∀ x : ℝ, 0 < x → ContinuousAt (f b) x) :
    IntervalIntegrable (fun x => f (chebyshev x) x) volume 1 (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => exact ih.trans (cell hn f hc).1

/-- The complete jump formula (4) with the signed integral and endpoint. -/
theorem cubic_identity {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (1:ℝ)..(n:ℝ), density (chebyshev x) x) =
      (∑ p ∈ Finset.Icc 1 n, cubicJump p) - primitive (chebyshev n) n +
      ∫ x in (1:ℝ)..(n:ℝ), remainder (chebyshev x) x := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [primitive,level,cubicJump,ell,chebyshev]
  | succ n hn ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (on_prefix hn density density_cont) (cell hn density density_cont).1,
      ← intervalIntegral.integral_add_adjacent_intervals
      (on_prefix hn remainder rem_cont) (cell hn remainder rem_cont).1,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, step hn]
    ring

def correction (n : ℕ) :=
  (∑ p ∈ Finset.Icc 1 n, (cubicJump p - primeEnergyTerm p))
    - primitive (chebyshev n) n +
  ∫ x in (1:ℝ)..(n:ℝ), remainder (chebyshev x) x

theorem energy_exact {n : ℕ} (hn : 1 ≤ n) :
    meanSquare n = primeEnergy n + correction n / Real.log n := by
  change (∫ x in (1:ℝ)..(n:ℝ), density (chebyshev x) x) / Real.log n = _
  rw [cubic_identity hn, primeEnergy, correction, Finset.sum_sub_distrib]
  ring

/-- Sufficient estimates on the three explicit error terms. In particular
this does not postulate a mean square or its leading coefficient. -/
def CorrectionBounds : Prop := ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
  (∑ p ∈ Finset.Icc 1 n, |cubicJump p - primeEnergyTerm p|) +
    |primitive (chebyshev n) n| +
    |∫ x in (1:ℝ)..(n:ℝ), remainder (chebyshev x) x| ≤ K

theorem correction_small (hc : CorrectionBounds) :
    Tendsto (fun n : ℕ => correction n / Real.log n) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hc
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => K / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_gt_atTop 0)] with n hn h
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  unfold correction
  refine (abs_add_le _ _).trans (le_trans ?_ (hK n hn))
  exact add_le_add_left ((abs_sub _ _).trans
    (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)) _

theorem prime_parseval {L : ℝ} (hc : CramerIdentity L) (hb : CorrectionBounds) :
    HasSum energy L ∧ Tendsto primeEnergy atTop (𝓝 L) := by
  refine ⟨hc.1,?_⟩
  have h := (hc.2.comp tendsto_natCast_atTop_atTop).sub (correction_small hb)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,energy_exact hn,add_sub_cancel_right]

def PrimeEnergyCap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, primeEnergy n ≤ baseline + ε

theorem prime_energy_iff (rh : RiemannHypothesis) {L : ℝ} (hc : CramerIdentity L)
    (hb : CorrectionBounds) : PrimeEnergyCap ↔ Simple := by
  have ht := (prime_parseval hc hb).2
  rw [simple_iff_sharp rh (hadamard rh) hc, sharp_iff_limit hc]
  constructor
  · intro he
    by_contra! h
    have hh := ht.eventually (lt_mem_nhds (show baseline + (L-baseline)/2 < L by linarith))
    exact (he _ (half_pos (sub_pos.mpr h))) (hh.mono fun _ h' => not_le.mpr h')
  · intro h ε hε
    exact (ht.eventually (Iic_mem_nhds (show L < baseline+ε by linarith))).frequently

end RiemannResearch.Analysis.PrimeSamplePoisson
end
