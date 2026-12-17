import RiemannResearch.Analysis.ActualRationalFMZRate
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Recovering Gram entries with one auxiliary prime

Source: user-provided Haar–FMZ auxiliary prime identity. The rational
ordinate estimate is used uniformly, even as the labels change. We retain
the signed finite-height error before bounding its norm.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.AuxiliaryPrime
open ActualZeroOrdinate ZeroOrdinate ArithmeticFunction

def bias (p : ℕ) : ℝ := Real.log p / ((2 * Real.pi) * Real.sqrt p)

theorem bias_pos {p : ℕ} (hp : p.Prime) : 0 < bias p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact div_pos (Real.log_pos h) (by positivity)

theorem diagonal_main {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    rationalFMZMain (p * n) n = -(bias p : ℂ) := by
  have hh : n < p * n := lt_mul_of_one_lt_left hn hp.one_lt
  rw [rationalFMZMain, if_pos hh, rationalLandauMain_eq_vonMangoldt_div_sqrt hn hh,
    if_pos (dvd_mul_left n p), Nat.mul_div_cancel _ hn, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity), vonMangoldt_apply_prime hp]
  rfl

private theorem off_axis {p n m : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ n) (hm : ¬ p ∣ m) (hne : n ≠ m) (hd : m ∣ p * n) :
    vonMangoldt (p * n / m) = 0 := by
  by_contra h
  obtain ⟨q,k,hq,hk,he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp h)
  have heq : p * n = m * q^k := by rw [he, Nat.mul_div_cancel' hd]
  have hdq : p ∣ q^k := (hp.dvd_mul.mp (heq ▸ dvd_mul_right p n :
    p ∣ m * q^k)).resolve_left hm
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdq)
  subst q
  cases k with
  | zero => omega
  | succ k =>
    have hnm : n = m * p^k := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [heq, pow_succ]
      ring
    cases k with
    | zero => simp [hne] at hnm
    | succ k =>
      apply hn
      rw [hnm, pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _

theorem tagged_main {p n m : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (hm : ¬ p ∣ m) :
    rationalFMZMain (p * n) m = if n = m then -(bias p : ℂ) else 0 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  by_cases hne : n = m
  · subst m
    simpa using diagonal_main hp hn0
  rw [if_neg hne, rationalFMZMain]
  split_ifs with h h'
  · rw [rationalLandauMain_eq_vonMangoldt_div_sqrt hm0 h]
    split_ifs with hd
    · simp [off_axis hp hn hm hne hd]
    · simp
  · have hnd : ¬ p * n ∣ m := fun hd => hm (dvd_trans (dvd_mul_right p n) hd)
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (Nat.mul_pos hp.pos hn0) h', if_neg hnd]
    simp
  · rfl

/-- Finite prime-word polynomial along the logarithmic orbit. -/
def poly {ι : Type*} (s : Finset ι) (a : ι → ℂ) (u : ι → ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, a i * phase (Real.log (u i)) t

/-- A complex sample. No real part is taken in the reconstruction. -/
def reading {ι : Type*} (p : ℕ) (s : Finset ι) (u : ι → ℕ)
    (a b : ι → ℂ) (T : ℝ) : ℂ :=
  (-(bias p : ℂ))⁻¹ * (ActualZeroOrdinate.sum T (fun ρ =>
    phase (Real.log p) ρ.im * poly s a u ρ.im * conj (poly s b u ρ.im)) / (T : ℂ))

def entry (p n m : ℕ) (T : ℝ) : ℂ :=
  (-(bias p : ℂ))⁻¹ *
    (ordinateSum T (Real.log (((p * n : ℕ) : ℝ) / (m : ℝ))) / (T : ℂ))

private theorem phase_ratio {p n m : ℕ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) (t : ℝ) :
    phase (Real.log p) t * phase (Real.log n) t * conj (phase (Real.log m) t) =
      phase (Real.log (((p * n : ℕ) : ℝ) / (m : ℝ))) t := by
  rw [Nat.cast_mul, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [phase, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

theorem entry_error {p n m : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (hm : ¬ p ∣ m) (T : ℝ) :
    entry p n m T - (if n = m then 1 else 0) =
      (-(bias p : ℂ))⁻¹ *
        (centeredRationalOrdinate T (p * n) m / (T : ℂ) - rationalFMZMain (p * n) m) := by
  have hne : p * n ≠ m := fun h => hm (h ▸ dvd_mul_right p n)
  have hb : (bias p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bias_pos hp).ne'
  rw [entry, centeredRationalOrdinate, if_neg hne, sub_zero, tagged_main hp hn hm, mul_sub]
  split_ifs <;> simp [hb]

/-- The constant and the height threshold are independent of the labels. -/
theorem entry_rate {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, ¬ p ∣ n → ¬ p ∣ m →
      ‖entry p n m T - (if n = m then 1 else 0)‖ ≤
        (C / Real.log T) * rationalModeWeight (p * n) m ^ 2 := by
  obtain ⟨K,hK,h⟩ := eventually_centeredRationalOrdinate_remainder_rate zero_lt_one
    uniformSelbergDensity_one
  have hb := bias_pos hp
  refine ⟨(bias p)⁻¹ * K, by positivity, ?_⟩
  filter_upwards [h] with T hT n m hn hm
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  rw [entry_error hp hn hm, norm_mul, norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left (hT _ _ (Nat.mul_pos hp.pos hn0) hm0)
    (inv_pos.mpr hb).le).trans_eq (by ring)

/-- Exact finite-height expansion, including every mixed term. -/
theorem reading_eq {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) (u : ι → ℕ)
    (hu : ∀ i ∈ s, 0 < u i) (a b : ι → ℂ) (T : ℝ) :
    reading p s u a b T =
      ∑ i ∈ s, ∑ j ∈ s, a i * conj (b j) * entry p (u i) (u j) T := by
  classical
  have hex (t : ℝ) : phase (Real.log p) t * poly s a u t * conj (poly s b u t) =
      ∑ i ∈ s, ∑ j ∈ s, a i * conj (b j) *
        phase (Real.log (((p * u i : ℕ) : ℝ) / (u j : ℝ))) t := by
    rw [poly, poly, Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, ← phase_ratio hp (hu _ hi) (hu _ hj)]
    ring
  unfold reading
  simp_rw [hex, ActualZeroOrdinate.sum_eq_copies]
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry, ordinateSum, ActualZeroOrdinate.sum_eq_copies, ← Finset.mul_sum]
  ring

/-- The exact error against the diagonal Gram sum. -/
theorem reading_sub {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) (u : ι → ℕ)
    (hu : ∀ i ∈ s, 0 < u i) (a b : ι → ℂ) (T : ℝ) [DecidableEq ι] :
    reading p s u a b T - (∑ i ∈ s, a i * conj (b i)) =
      ∑ i ∈ s, ∑ j ∈ s, a i * conj (b j) *
        (entry p (u i) (u j) T - if i = j then 1 else 0) := by
  rw [reading_eq hp s u hu, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp [mul_ite, hi]

theorem reading_bound {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) (u : ι → ℕ)
    (hu : ∀ i ∈ s, 0 < u i) (a b : ι → ℂ) (T E : ℝ) [DecidableEq ι]
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖entry p (u i) (u j) T - (if i = j then 1 else 0)‖ ≤ E) :
    ‖reading p s u a b T - (∑ i ∈ s, a i * conj (b i))‖ ≤
      E * (∑ i ∈ s, ‖a i‖) * (∑ j ∈ s, ‖b j‖) := by
  rw [reading_sub hp s u hu, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc, Finset.mul_sum]
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left (h i hi j hj) (by positivity : 0 ≤ ‖a i‖ * ‖b j‖)).trans_eq
    (by ring)

/-- Auxiliary-prime Gram reconstruction for arbitrary finite sets of distinct
positive integer labels avoiding p, without a restriction on the other primes. -/
theorem gram_limit {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (u : ι → ℕ)
    (hu : ∀ i ∈ s, ¬ p ∣ u i) (hi : Set.InjOn u s) (a b : ι → ℂ) :
    Tendsto (reading p s u a b) atTop (𝓝 (∑ i ∈ s, a i * conj (b i))) := by
  classical
  obtain ⟨C,_,h⟩ := entry_rate hp
  have hv (i) (hmem : i ∈ s) : 0 < u i :=
    Nat.pos_of_ne_zero fun e => hu i hmem (by simp [e])
  apply tendsto_sub_nhds_zero_iff.mp
  simp_rw [reading_sub hp.pos s u hv]
  have hlim (i) (h₁ : i ∈ s) (j) (h₂ : j ∈ s) :
      Tendsto (fun T => a i * conj (b j) *
        (entry p (u i) (u j) T - if i = j then 1 else 0)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop
    have hc := ht.mul_const (rationalModeWeight (p * u i) (u j) ^ 2)
    rw [zero_mul] at hc
    have hm : Tendsto (fun T => entry p (u i) (u j) T - if i = j then 1 else 0)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hc
      filter_upwards [h] with T hT
      have he : u i = u j ↔ i = j := ⟨fun e => hi h₁ h₂ e, congrArg u⟩
      simpa only [he] using hT _ _ (hu _ h₁) (hu _ h₂)
    simpa only [mul_zero] using hm.const_mul (a i * conj (b j))
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum s (fun i h₁ => tendsto_finsetSum s (hlim i h₁))

end RiemannResearch.Analysis.AuxiliaryPrime
