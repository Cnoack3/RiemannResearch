import RiemannResearch.RH.NymanContinuousSpace
import RiemannResearch.RH.NymanGeneratorModulus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective prime-denominator approximation of Nyman trials

Source: user-provided jump-interval argument. The physical-generator modulus
in `NymanGeneratorModulus` gives explicit errors for floor-rounded trials
and a sufficient logarithmic denominator cutoff. These approximation results
do not assert that the Nyman distance to the unit vector is zero.
-/

noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- Monotonicity of the squared parameter modulus on `(0,1]`. -/
theorem generatorModulus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 * x * (4 + Real.log (1 / x)) ≤ 2 * y * (4 + Real.log (1 / y)) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hl := Real.log_le_sub_one_of_pos (div_pos hy0 hx)
  rw [Real.log_div hy0.ne' hx.ne'] at hl
  have hm : x * (Real.log y - Real.log x) ≤ y - x := by
    calc
      _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hl hx.le
      _ = y - x := by field_simp
  have hlog : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy
  have hr : 0 ≤ (y - x) * (3 - Real.log y) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  simp only [one_div, Real.log_inv]
  nlinarith

/-- Replacing the parameter error by the reciprocal denominator. -/
theorem generatorModulus_le_denominator {δ p : ℝ} (hδ : 0 < δ)
    (hp : 1 ≤ p) (hδp : δ ≤ 1 / p) :
    2 * δ * (4 + Real.log (1 / δ)) ≤ 2 * (4 + Real.log p) / p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
  have hm := generatorModulus_mono hδ hδp hi
  simpa only [one_div, inv_inv, mul_inv_rev, mul_one, div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using hm

/-- Abstract finite-sum transfer, before choosing the grid error at each site. -/
theorem finiteTrial_norm_sub_le {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (a b e : ι → ℝ)
    (he : ∀ i ∈ s, ‖generator (b i) - generator (a i)‖ ≤ e i) :
    ‖(∑ i ∈ s, c i • generator (b i)) - (∑ i ∈ s, c i • generator (a i))‖ ≤
      ∑ i ∈ s, ‖c i‖ * e i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ i ∈ s, ‖c i • (generator (b i) - generator (a i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖c i‖ * ‖generator (b i) - generator (a i)‖ := by simp only [norm_smul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _))

/-- Rounding down on a denominator grid, before restricting the denominator to primes. -/
def primeRoundedParameter (a : ℝ) (p : ℕ) : ℝ := (⌊a * (p : ℝ)⌋₊ : ℝ) / p

theorem primeRoundedParameter_bounds {a : ℝ} (ha : 0 ≤ a) {p : ℕ} (hp : 0 < p) :
    0 ≤ primeRoundedParameter a p ∧ primeRoundedParameter a p ≤ a ∧
      a - primeRoundedParameter a p < 1 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hprod : 0 ≤ a * (p : ℝ) := mul_nonneg ha hp0.le
  have hlo := Nat.floor_le hprod
  have hhi := Nat.lt_floor_add_one (a * (p : ℝ))
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp0.le, ?_, ?_⟩
  · exact (div_le_iff₀ hp0).mpr hlo
  · unfold primeRoundedParameter
    apply (lt_div_iff₀ hp0).mpr
    field_simp
    linarith

/-- A sufficiently large denominator produces a nonzero proper numerator. -/
theorem primeRoundedNumerator_proper {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {p : ℕ} (hp : 0 < p) (hlarge : 1 < a * (p : ℝ)) :
    0 < ⌊a * (p : ℝ)⌋₊ ∧ ⌊a * (p : ℝ)⌋₊ < p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlo := Nat.floor_le (mul_nonneg ha.1.le hp0.le)
  have hhi := Nat.lt_floor_add_one (a * (p : ℝ))
  constructor
  · by_contra! hz
    have he : ⌊a * (p : ℝ)⌋₊ = 0 := Nat.eq_zero_of_le_zero hz
    rw [he] at hhi
    norm_num at hhi
    linarith
  · have hr : (⌊a * (p : ℝ)⌋₊ : ℝ) < p := hlo.trans_lt (by nlinarith [ha.2])
    exact_mod_cast hr

/-- The grid norm bound includes exact rounding (`a=b`). -/
theorem generator_rounding_norm_le
    {a b p : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hp : 1 ≤ p) (hgap : a - b ≤ 1 / p) :
    ‖generator b - generator a‖ ≤ Real.sqrt (2 * (4 + Real.log p) / p) := by
  rcases hba.eq_or_lt with h | h
  · rw [h, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  have hs := (generator_sub_norm_sq_le hb h ha).trans (generatorModulus_le_denominator (sub_pos.mpr h) hp hgap)
  have hn : ‖generator a - generator b‖ ≤ Real.sqrt (2 * (4 + Real.log p) / p) := by
    have h0 : 0 ≤ 2 * (4 + Real.log p) / p := le_trans (sq_nonneg _) hs
    have hr := Real.sq_sqrt h0
    have hpos := Real.sqrt_nonneg (2 * (4 + Real.log p) / p)
    nlinarith [norm_nonneg (generator a - generator b)]
  simpa only [norm_sub_rev] using hn

/-- Explicit coefficient-weighted rounding cost. -/
theorem finiteTrial_prime_rounding_norm_le
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a b : ι → ℝ) (p : ι → ℕ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i)
    (ha : ∀ i ∈ s, a i ≤ 1) (hp : ∀ i ∈ s, 1 ≤ p i)
    (hgap : ∀ i ∈ s, a i - b i ≤ 1 / (p i : ℝ)) :
    ‖(∑ i ∈ s, c i • generator (b i)) - (∑ i ∈ s, c i • generator (a i))‖ ≤
      ∑ i ∈ s, ‖c i‖ * Real.sqrt (2 * (4 + Real.log (p i)) / (p i)) := by
  apply finiteTrial_norm_sub_le
  intro i hi
  exact generator_rounding_norm_le (hb i hi) (hba i hi) (ha i hi)
    (by exact_mod_cast hp i hi) (hgap i hi)

/-- The stated error for the actual floor-rounded parameters. -/
theorem primeRoundedTrial_error
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ℝ) (p : ι → ℕ)
    (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, 0 < p i) :
    ‖(∑ i ∈ s, c i • generator (primeRoundedParameter (a i) (p i))) -
      (∑ i ∈ s, c i • generator (a i))‖ ≤
      ∑ i ∈ s, ‖c i‖ * Real.sqrt (2 * (4 + Real.log (p i)) / (p i)) := by
  have hb i hi := primeRoundedParameter_bounds (ha i hi).1 (hp i hi)
  exact finiteTrial_prime_rounding_norm_le s c a
    (fun i => primeRoundedParameter (a i) (p i)) p
    (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2.1)
    (fun i hi => (ha i hi).2) (fun i hi => hp i hi)
    (fun i hi => (hb i hi).2.2.le)

/-- A rounded trial inherits a certified residual with the rounding cost added. -/
theorem trial_residual_transfer {x y u : Hilbert} {E : ℝ} (h : ‖y - x‖ ≤ E) :
    ‖u - y‖ ≤ ‖u - x‖ + E := by
  have hid : u - y = (u - x) + (x - y) := by abel
  rw [hid]
  have hh : ‖x - y‖ ≤ E := by simpa only [norm_sub_rev] using h
  linarith [norm_add_le (u - x) (x - y)]

/-- The squared residual bound corresponding to the norm transfer. -/
theorem trial_residual_sq_transfer {x y u : Hilbert} {E : ℝ} (h : ‖y - x‖ ≤ E) :
    ‖u - y‖ ^ 2 ≤ (‖u - x‖ + E) ^ 2 := by
  simpa only [pow_two] using
    mul_self_le_mul_self (norm_nonneg (u - y)) (trial_residual_transfer (u := u) h)

/-- A directly checkable effective denominator condition for one error budget. -/
theorem denominator_error_le_of_budget {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (hbudget : 2 * (4 + Real.log p) ≤ ε ^ 2 * p) :
    Real.sqrt (2 * (4 + Real.log p) / p) ≤ ε := by
  have hq : 2 * (4 + Real.log p) / p ≤ ε ^ 2 := (div_le_iff₀ hp).mpr hbudget
  calc
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hq
    _ = ε := Real.sqrt_sq hε

/-- A logarithmic sufficient cutoff for a reciprocal error `1/q`. -/
def effectiveDenominatorCutoff (q : ℝ) : ℝ := 16 * q ^ 2 * (1 + Real.log q)

theorem effectiveDenominatorCutoff_ge_one {q : ℝ} (hq : 1 ≤ q) :
    1 ≤ effectiveDenominatorCutoff q := by
  have hl := Real.log_nonneg hq
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  unfold effectiveDenominatorCutoff
  nlinarith [mul_nonneg (sq_nonneg q) hl]

/-- The cutoff has size `O(q² log q)` with all constants explicit. -/
theorem effectiveDenominatorCutoff_budget {q : ℝ} (hq : 1 ≤ q) :
    2 * (4 + Real.log (effectiveDenominatorCutoff q)) * q ^ 2 ≤ effectiveDenominatorCutoff q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hl : 0 ≤ Real.log q := Real.log_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith
  have h16 : Real.log (16 : ℝ) ≤ 4 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num at *
    linarith
  have haux : Real.log (1 + Real.log q) ≤ Real.log q := by
    have h := Real.log_le_sub_one_of_pos hl0
    linarith
  have he : Real.log (effectiveDenominatorCutoff q) =
      Real.log 16 + 2 * Real.log q + Real.log (1 + Real.log q) := by
    unfold effectiveDenominatorCutoff
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hq0.ne')) hl0.ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ hq0.ne'), Real.log_pow]
    norm_num
  have hb : 2 * (4 + Real.log (effectiveDenominatorCutoff q)) ≤ 16 * (1 + Real.log q) := by
    rw [he]
    linarith
  calc
    _ ≤ 16 * (1 + Real.log q) * q ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg q)
    _ = _ := by unfold effectiveDenominatorCutoff; ring

/-- Taking any larger denominator preserves the effective error bound. -/
theorem denominator_error_le_effective {q p : ℝ} (hq : 1 ≤ q)
    (hp : effectiveDenominatorCutoff q ≤ p) :
    Real.sqrt (2 * (4 + Real.log p) / p) ≤ 1 / q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hP1 := effectiveDenominatorCutoff_ge_one hq
  have hP0 : 0 < effectiveDenominatorCutoff q := lt_of_lt_of_le zero_lt_one hP1
  have hp0 : 0 < p := hP0.trans_le hp
  have hm := generatorModulus_mono (div_pos zero_lt_one hp0)
    (one_div_le_one_div_of_le hP0 hp) ((div_le_one hP0).mpr hP1)
  have he : 2 * (4 + Real.log p) / p ≤
      2 * (4 + Real.log (effectiveDenominatorCutoff q)) / effectiveDenominatorCutoff q := by
    simpa only [one_div, inv_inv, one_mul, mul_one, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm] using hm
  have hb := effectiveDenominatorCutoff_budget hq
  have hcut : 2 * (4 + Real.log (effectiveDenominatorCutoff q)) /
      effectiveDenominatorCutoff q ≤ (1 / q) ^ 2 := by
    apply (div_le_iff₀ hP0).mpr
    field_simp
    exact hb
  calc
    _ ≤ Real.sqrt ((1 / q) ^ 2) := Real.sqrt_le_sqrt (he.trans hcut)
    _ = 1 / q := Real.sqrt_sq (div_nonneg zero_le_one hq0.le)

/-- The convenient choice `q=max(1,C/ε)` meets the coefficient budget. -/
theorem effectiveDenominator_coefficient_budget {C ε : ℝ} (hε : 0 < ε) :
    C ≤ ε * max 1 (C / ε) := by
  have h := (div_le_iff₀ hε).mp (le_max_right (1 : ℝ) (C / ε))
  simpa only [mul_comm] using h

/-- Uniform explicit denominator selection for a whole finite trial. -/
theorem finiteTrial_effective_rounding
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a b : ι → ℝ) (p : ι → ℕ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i)
    (ha : ∀ i ∈ s, a i ≤ 1) (hp : ∀ i ∈ s, 1 ≤ p i)
    (hgap : ∀ i ∈ s, a i - b i ≤ 1 / (p i : ℝ))
    {q ε : ℝ} (hq : 1 ≤ q)
    (hdenom : ∀ i ∈ s, effectiveDenominatorCutoff q ≤ (p i : ℝ))
    (hcoeff : (∑ i ∈ s, ‖c i‖) ≤ ε * q) :
    ‖(∑ i ∈ s, c i • generator (b i)) - (∑ i ∈ s, c i • generator (a i))‖ ≤ ε := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  calc
    _ ≤ ∑ i ∈ s, ‖c i‖ * Real.sqrt (2 * (4 + Real.log (p i)) / (p i)) :=
      finiteTrial_prime_rounding_norm_le s c a b p hb hba ha hp hgap
    _ ≤ ∑ i ∈ s, ‖c i‖ * (1 / q) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (denominator_error_le_effective hq (hdenom i hi)) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) / q := by
      rw [← Finset.sum_mul]
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ ε := (div_le_iff₀ hq0).mpr hcoeff

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeRoundedTrial_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeRoundedTrial_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.denominator_error_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms denominator_error_le_effective

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.finiteTrial_effective_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTrial_effective_rounding


/-- A sharper norm bound for any downward grid rounding in the legal interval. -/
theorem generator_rounding_norm_le_sharper {a b p : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hp : 1 ≤ p) (hgap : a-b ≤ 1/p) :
    ‖generator b - generator a‖ ≤ Real.sqrt ((5+Real.log p)/p) := by
  rcases hba.eq_or_lt with h | h
  · rw [h, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  have hd : 0 < a-b := sub_pos.mpr h
  have hd1 : a-b ≤ 1 := by linarith
  have hsq : (a-b)^2 ≤ 1 := by
    simpa using (sq_le_sq₀ hd.le zero_le_one).mpr hd1
  have hstep : (a-b)*(3+(a-b)+(a-b)^2+Real.log (1/(a-b))) ≤
      (a-b)*(5+Real.log (1/(a-b))) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    linarith
  have hh := generatorModulus_le_denominator hd hp hgap
  have hhalf : (a-b)*(4+Real.log (1/(a-b))) ≤ (4+Real.log p)/p := by
    calc
      _ = (2*(a-b)*(4+Real.log (1/(a-b))))/2 := by ring
      _ ≤ (2*(4+Real.log p)/p)/2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by ring
  have he : (a-b)*(5+Real.log (1/(a-b))) ≤ (5+Real.log p)/p := by
    calc
      _ = (a-b)*(4+Real.log (1/(a-b)))+(a-b) := by ring
      _ ≤ (4+Real.log p)/p+1/p := add_le_add hhalf hgap
      _ = _ := by ring
  have hnorm := ((generator_sub_norm_sq_le_sharper hb h ha).trans hstep).trans he
  have hnonneg : 0 ≤ (5+Real.log p)/p := (sq_nonneg _).trans hnorm
  rw [norm_sub_rev]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt hnonneg])

/-- The smaller grid bound propagates through a finite coefficient sum. -/
theorem primeRoundedTrial_error_sharper
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ℝ) (p : ι → ℕ)
    (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, 0 < p i) :
    ‖(∑ i ∈ s, c i • generator (primeRoundedParameter (a i) (p i))) -
      (∑ i ∈ s, c i • generator (a i))‖ ≤
      ∑ i ∈ s, ‖c i‖ * Real.sqrt ((5+Real.log (p i))/(p i)) := by
  apply finiteTrial_norm_sub_le
  intro i hi
  obtain ⟨hb, hba, hgap⟩ := primeRoundedParameter_bounds (ha i hi).1 (hp i hi)
  exact generator_rounding_norm_le_sharper hb hba (ha i hi).2
    (by exact_mod_cast hp i hi) hgap.le

/-- Half the previous explicit cutoff suffices with the sharper grid error. -/
theorem denominator_error_le_effective_sharper {q p : ℝ} (hq : 1 ≤ q)
    (hp : effectiveDenominatorCutoff q / 2 ≤ p) :
    Real.sqrt ((5+Real.log p)/p) ≤ 1/q := by
  let P := effectiveDenominatorCutoff q / 2
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hl := Real.log_nonneg hq
  have hL : 0 < 1+Real.log q := by linarith
  have hq2 : 1 ≤ q^2 := by nlinarith
  have hP : P = 8*q^2*(1+Real.log q) := by
    dsimp [P, effectiveDenominatorCutoff]
    ring
  have hP1 : 1 ≤ P := by
    rw [hP]
    nlinarith [mul_nonneg (sq_nonneg q) hl]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hp0 : 0 < p := hP0.trans_le hp
  have h8 : Real.log (8:ℝ) ≤ 3 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num at *
    linarith
  have hlogP : Real.log P = Real.log 8 + 2*Real.log q + Real.log (1+Real.log q) := by
    rw [hP, Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hq0.ne')) hL.ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ hq0.ne'), Real.log_pow]
    norm_num
  have hbudget : 5 + Real.log P ≤ 8*(1+Real.log q) := by
    rw [hlogP]
    linarith [Real.log_le_sub_one_of_pos hL]
  have hPsq : (5+Real.log P)/P ≤ (1/q)^2 := by
    apply (div_le_iff₀ hP0).mpr
    calc
      _ ≤ 8*(1+Real.log q) := hbudget
      _ = (1/q)^2*P := by rw [hP]; field_simp <;> ring
  have hi := one_div_le_one_div_of_le hP0 hp
  have hmono := generatorModulus_le_denominator (div_pos zero_lt_one hp0) hP1 hi
  have hmono' : 2*(4+Real.log p)/p ≤ 2*(4+Real.log P)/P := by
    convert hmono using 1
    simp only [one_div, inv_inv]
    ring
  have hbound : (5+Real.log p)/p ≤ (5+Real.log P)/P := by
    calc
      _ = (2*(4+Real.log p)/p)/2+1/p := by ring
      _ ≤ (2*(4+Real.log P)/P)/2+1/P :=
        add_le_add (div_le_div_of_nonneg_right hmono' (by norm_num)) hi
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt ((1/q)^2) := Real.sqrt_le_sqrt (hbound.trans hPsq)
    _ = 1/q := Real.sqrt_sq (div_nonneg zero_le_one hq0.le)

#print axioms primeRoundedTrial_error_sharper
#print axioms denominator_error_le_effective_sharper

end RiemannResearch.RH.Burnol.ContinuousNyman
