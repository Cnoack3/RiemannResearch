import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the extra primes of an induced Dirichlet character

Source: the user's 5 December 2026 Euler-factor argument. The centered sum
uses its actual period mean, including at conductor one. Counting starts at
one. The character L-function and primitive functional equation are those
of Mathlib's `NumberTheory.LSeries.DirichletContinuation`.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.ImprimitiveEuler

def exceptionalPrimes (M N : ℕ) : Finset ℕ := N.primeFactors.filter fun p => ¬ p ∣ M

def multiplier {M : ℕ} (χ : DirichletCharacter ℂ M) (S : Finset ℕ)
    (s : ℂ) : ℂ := ∏ p ∈ S, (1 - χ (p : ZMod M) * (p : ℂ) ^ (-s))

theorem term_norm_lt_one {M p : ℕ} (χ : DirichletCharacter ℂ M) (hp : 1 < p)
    {s : ℂ} (hs : 0 < s.re) : ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ < 1 := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (lt_trans Nat.zero_lt_one hp),
    Complex.neg_re]
  calc
    _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_lt_zero.mpr hs)

theorem multiplier_ne_zero {M N : ℕ} (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 0 < s.re) : multiplier χ (exceptionalPrimes M N) s ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp h
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hlt := term_norm_lt_one χ hp'.one_lt hs
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem natChar_zero {M n : ℕ} (χ : DirichletCharacter ℂ M)
    (h : ¬ n.Coprime M) : χ (n : ZMod M) = 0 :=
  χ.map_nonunit (fun hu => h ((ZMod.isUnit_iff_coprime n M).mp hu))

theorem euler_factor_formula {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1) :
    (χ.changeLevel hMN).LFunction s = χ.LFunction s * multiplier χ (exceptionalPrimes M N) s := by
  classical
  rw [DirichletCharacter.LFunction_changeLevel hMN χ h]
  congr 1
  unfold multiplier exceptionalPrimes
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  by_cases hpm : p ∣ M
  · have hz := natChar_zero χ (fun hc =>
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hc hpm)
    simp [hpm, hz]
  · simp [hpm]

theorem remove_euler_factors {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re)
    (h : χ ≠ 1 ∨ s ≠ 1) :
    (χ.changeLevel hMN).LFunction s / multiplier χ (exceptionalPrimes M N) s = χ.LFunction s := by
  rw [euler_factor_formula hMN χ h, mul_div_cancel_right₀ _ (multiplier_ne_zero χ hs)]

theorem zero_changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re)
    (h : χ ≠ 1 ∨ s ≠ 1) :
    (χ.changeLevel hMN).LFunction s = 0 ↔ χ.LFunction s = 0 := by
  rw [euler_factor_formula hMN χ h, mul_eq_zero]
  simp [multiplier_ne_zero χ hs]

/-- Integer cutoff, without counting the residue zero at the left endpoint. -/
def sumThrough (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => sumThrough a n + a (n+1)

def coeff {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) : ℂ := χ (n : ZMod M)
def characterSum {M : ℕ} (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ := sumThrough (coeff χ) ⌊x⌋₊
def periodMean {M : ℕ} (χ : DirichletCharacter ℂ M) : ℂ := sumThrough (coeff χ) M / M
def centered {M : ℕ} (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  characterSum χ x - periodMean χ * x

/-- An ordered enumeration represents the finite product of commuting dilations. -/
def applyFactors (a : ℕ → ℂ) : List ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], f => f
  | p :: ps, f => fun x => applyFactors a ps f x - a p * applyFactors a ps f (x / p)

def meanFactor (a : ℕ → ℂ) (ps : List ℕ) : ℂ :=
  (ps.map fun p => 1 - a p / (p : ℂ)).prod

private def sift (a : ℕ → ℂ) (ps : List ℕ) (n : ℕ) : ℂ :=
  if ∀ p ∈ ps, ¬p ∣ n then a n else 0

private theorem sift_cons (a : ℕ → ℂ) (p : ℕ) (ps : List ℕ) (n : ℕ) :
    sift a (p::ps) n = if p ∣ n then 0 else sift a ps n := by
  classical
  by_cases h : p ∣ n <;> simp [sift, h]

private theorem sift_mul {M : ℕ} (χ : DirichletCharacter ℂ M) {p : ℕ}
    (hp : p.Prime) {ps : List ℕ} (hpout : p ∉ ps) (hps : ∀ r ∈ ps, r.Prime) (k : ℕ) :
    sift (coeff χ) ps (p*k) = coeff χ p * sift (coeff χ) ps k := by
  have he : (∀ r ∈ ps, ¬r ∣ p*k) ↔ ∀ r ∈ ps, ¬r ∣ k := by
    constructor
    · intro h r hr hd
      exact h r hr (dvd_mul_of_dvd_right hd p)
    · intro h r hr hd
      rcases (hps r hr).dvd_mul.mp hd with hd | hd
      · have hne : r ≠ p := by rintro rfl; exact hpout hr
        exact ((hps r hr).coprime_iff_not_dvd.mp ((Nat.coprime_primes (hps r hr) hp).mpr hne)) hd
      · exact h r hr hd
  classical
  by_cases h : ∀ r ∈ ps, ¬r ∣ k <;> simp [sift, he, h, coeff, Nat.cast_mul, map_mul]

private theorem prefix_delete (b : ℕ → ℂ) {p : ℕ} (c : ℂ)
    (hm : ∀ k, b (p * k) = c * b k) (n : ℕ) :
    sumThrough (fun j => if p ∣ j then 0 else b j) n = sumThrough b n - c * sumThrough b (n/p) := by
  induction n with
  | zero => simp [sumThrough]
  | succ n ih =>
    rw [sumThrough, ih, sumThrough]
    by_cases h : p ∣ n+1
    · have hv : b (n+1) = c * b (n/p+1) := by
        have ha : n+1 = p * (n/p+1) := by
          rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
        exact (congrArg b ha).trans (hm _)
      rw [if_pos h, Nat.succ_div_of_dvd h, sumThrough, hv]
      ring
    · rw [if_neg h, Nat.succ_div_of_not_dvd h]
      ring

private theorem sift_prefix {M : ℕ} (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hn : ps.Nodup) (hps : ∀ p ∈ ps, p.Prime) (x : ℝ) :
    sumThrough (sift (coeff χ) ps) ⌊x⌋₊ = applyFactors (coeff χ) ps (characterSum χ) x := by
  induction ps generalizing x with
  | nil =>
    have he : sift (coeff χ) [] = coeff χ := by funext j; simp [sift]
    simp [he, applyFactors, characterSum]
  | cons p ps ih =>
    have hh := List.nodup_cons.mp hn
    have hp := hps p (by simp)
    have ht : ∀ r ∈ ps, r.Prime := fun r hr => hps r (by simp [hr])
    rw [show sift (coeff χ) (p::ps) = _ from funext (sift_cons (coeff χ) p ps),
      prefix_delete _ _ (sift_mul χ hp hh.1 ht), applyFactors, ← Nat.floor_div_natCast,
      ih hh.2 ht x, ih hh.2 ht (x/p)]

private theorem coeff_sift {M N : ℕ} [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (n : ℕ) :
    coeff (χ.changeLevel hMN) n = sift (coeff χ) (exceptionalPrimes M N).toList n := by
  classical
  by_cases h : n.Coprime N
  · have hg : ∀ p ∈ (exceptionalPrimes M N).toList, ¬p ∣ n := by
      intro p hp hn
      have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
      exact (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp'.1).one_lt hn
        (Nat.dvd_of_mem_primeFactors hp'.1)) h
    rw [sift, if_pos hg]
    simpa [coeff] using χ.changeLevel_eq_cast_of_dvd' hMN (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.mpr h)
  · rw [coeff, natChar_zero _ h]
    obtain ⟨p,hp,hn,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases hM : p ∣ M
    · have hz := natChar_zero χ (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hn hM)
      simp [sift, coeff, hz]
    · have hm : p ∈ (exceptionalPrimes M N).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hN, NeZero.ne _⟩, hM⟩)
      exact (if_neg (fun ha => ha p hm hn)).symm

theorem partial_changeLevel {M N : ℕ} [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) :
    characterSum (χ.changeLevel hMN) =
      applyFactors (coeff χ) (exceptionalPrimes M N).toList (characterSum χ) := by
  funext x
  unfold characterSum
  rw [show coeff (χ.changeLevel hMN) = _ from funext (coeff_sift hMN χ)]
  exact sift_prefix χ _ (Finset.nodup_toList _) (fun _ h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1) x

private theorem prefix_period {M : ℕ} (χ : DirichletCharacter ℂ M) (k r : ℕ) :
    sumThrough (coeff χ) (M*k+r) = (k:ℂ)*sumThrough (coeff χ) M + sumThrough (coeff χ) r := by
  have shift : ∀ n, sumThrough (coeff χ) (M+n) =
      sumThrough (coeff χ) M + sumThrough (coeff χ) n := by
    intro n
    induction n with
    | zero => simp [sumThrough]
    | succ n ih =>
      rw [← Nat.add_assoc, sumThrough, ih, sumThrough]
      simp [coeff, Nat.cast_add, add_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show M*k+M+r = M+(M*k+r) by omega, shift, ih, Nat.cast_succ]
    ring

theorem partial_at_multiple {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (k : ℕ) :
    characterSum χ (M*k : ℕ) = periodMean χ * (M*k : ℕ) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  unfold characterSum periodMean
  rw [Nat.floor_natCast]
  have h : sumThrough (coeff χ) (M*k) = (k:ℂ) * sumThrough (coeff χ) M := by
    simpa only [sumThrough, add_zero] using prefix_period χ k 0
  rw [h, Nat.cast_mul]
  field_simp

private theorem factors_at_multiple {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 0 < p) (k : ℕ) :
    applyFactors (coeff χ) ps (characterSum χ) (M*ps.prod*k : ℕ) =
      periodMean χ * meanFactor (coeff χ) ps * (M*ps.prod*k : ℕ) := by
  induction ps generalizing k with
  | nil => simpa [applyFactors, meanFactor] using partial_at_multiple χ k
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have ht : ∀ r ∈ ps, 0 < r := fun r hr => hps r (by simp [hr])
    have ha : M*(p::ps).prod*k = M*ps.prod*(p*k) := by simp [List.prod_cons]; ring
    have hb : ((M*(p::ps).prod*k:ℕ):ℝ)/p = (M*ps.prod*k:ℕ) := by
      rw [ha]; push_cast; field_simp
    simp only [applyFactors]
    rw [hb, ha, ih ht (p*k), ih ht k]
    simp only [meanFactor, List.map_cons, List.prod_cons, Nat.cast_mul]
    field_simp

theorem periodMean_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) : periodMean (χ.changeLevel hMN) =
      periodMean χ * meanFactor (coeff χ) (exceptionalPrimes M N).toList := by
  let ps := (exceptionalPrimes M N).toList
  have hp : ∀ p ∈ ps, 0 < p := fun _ h =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1).pos
  have hprod : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.prod := by
    intro l; induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      exact Nat.mul_pos (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))
  have hpos : 0 < ps.prod := hprod ps hp
  have hn : ((M * ps.prod * N : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne M)) hpos)
      (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  apply mul_right_cancel₀ hn
  have h := partial_at_multiple (χ.changeLevel hMN) (M*ps.prod)
  rw [Nat.mul_comm N, partial_changeLevel hMN χ] at h
  exact h.symm.trans (factors_at_multiple χ ps hp N)

private theorem factors_center (a : ℕ → ℂ) (ps : List ℕ) (f : ℝ → ℂ) (m : ℂ) (x : ℝ) :
    applyFactors a ps (fun y => f y - m*y) x =
      applyFactors a ps f x - m * meanFactor a ps * x := by
  induction ps generalizing x with
  | nil => simp [applyFactors, meanFactor]
  | cons p ps ih =>
    simp only [applyFactors, ih, meanFactor, List.map_cons, List.prod_cons]
    push_cast
    simp only [div_eq_mul_inv]
    ring

theorem centered_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) : centered (χ.changeLevel hMN) =
      applyFactors (coeff χ) (exceptionalPrimes M N).toList (centered χ) := by
  funext x
  change characterSum (χ.changeLevel hMN) x - periodMean (χ.changeLevel hMN) * x =
    applyFactors _ _ (fun y => characterSum χ y - periodMean χ*y) x
  rw [factors_center, periodMean_changeLevel hMN χ, partial_changeLevel hMN χ]

theorem periodMean_multiplier {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) : periodMean (χ.changeLevel hMN) =
      periodMean χ * multiplier χ (exceptionalPrimes M N) 1 := by
  rw [periodMean_changeLevel hMN χ]
  simp [meanFactor, multiplier, coeff, Complex.cpow_neg, div_eq_mul_inv]

theorem sumThrough_eq_range (a : ℕ → ℂ) (n : ℕ) :
    sumThrough a n = ∑ j ∈ Finset.range n, a (j+1) := by
  induction n with
  | zero => simp [sumThrough]
  | succ n ih => simp [sumThrough, ih, Finset.sum_range_succ]

theorem centered_below_one {M : ℕ} (χ : DirichletCharacter ℂ M) {x : ℝ} (hx : x < 1) :
    centered χ x = -(periodMean χ * x) := by
  simp [centered, characterSum, Nat.floor_eq_zero.mpr hx, sumThrough]

theorem centered_measurable {M : ℕ} (χ : DirichletCharacter ℂ M) : Measurable (centered χ) := by
  have hA : Measurable (characterSum χ) := (measurable_of_countable _).comp Nat.measurable_floor
  exact hA.sub (measurable_const.mul Complex.continuous_ofReal.measurable)

private theorem sumThrough_norm {M : ℕ} (χ : DirichletCharacter ℂ M) (r : ℕ) :
    ‖sumThrough (coeff χ) r‖ ≤ r := by
  induction r with
  | zero => simp [sumThrough]
  | succ r ih =>
    rw [sumThrough, Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih (χ.norm_le_one _))

private theorem mean_norm {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) : ‖periodMean χ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))).mpr (sumThrough_norm χ M)

theorem centered_bound {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {x : ℝ} (hx : 0 ≤ x) :
    ‖centered χ x‖ ≤ 2 * (M:ℝ) + 1 := by
  let n := ⌊x⌋₊
  let r := n % M
  let k := n / M
  have he : M*k+r = n := by simpa [k,r,Nat.add_comm] using Nat.mod_add_div n M
  have hE : (M:ℂ)*k+r = n := by exact_mod_cast he
  have hR : (r:ℝ) ≤ M := Nat.cast_le.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))).le
  have hm : periodMean χ * (M:ℂ) = sumThrough (coeff χ) M :=
    div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne M))
  have hfloor : ‖(n:ℂ)-(x:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one x]
  have h := prefix_period χ k r
  rw [he, ← hm] at h
  have hh : centered χ x = (sumThrough (coeff χ) r - periodMean χ * (r:ℂ)) +
      periodMean χ * ((n:ℂ) - (x:ℂ)) := by
    change sumThrough (coeff χ) n - _ = _
    rw [h, ← hE]
    ring
  rw [hh]
  calc
    _ ≤ (‖sumThrough (coeff χ) r‖ + ‖periodMean χ * (r:ℂ)‖) +
            ‖periodMean χ * ((n:ℂ)-(x:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ((r:ℝ)+1*r)+1*1 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact add_le_add (add_le_add (sumThrough_norm χ r)
        (mul_le_mul_of_nonneg_right (mean_norm χ) (Nat.cast_nonneg _)))
        (mul_le_mul (mean_norm χ) hfloor (norm_nonneg _) zero_le_one)
    _ ≤ _ := by linarith

/-- Mathlib keeps the conductor power separate in its completed-function convention. -/
theorem corrected_primitive_completion {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re)
    (hpole : χ ≠ 1 ∨ s ≠ 1) :
    (χ.changeLevel hMN).LFunction s / multiplier χ (exceptionalPrimes M N) s =
        χ.completedLFunction s / χ.gammaFactor s ∧
      χ.completedLFunction (1-s) =
        (M:ℂ)^(s-1/2) * χ.rootNumber * (χ⁻¹).completedLFunction s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  exact ⟨(remove_euler_factors hMN χ hs hpole).trans
    (χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)), hχ.completedLFunction_one_sub s⟩

open scoped Classical in
def parity {M : ℕ} (χ : DirichletCharacter ℂ M) : ℂ := if χ.Even then 0 else 1

theorem conductor_gamma_factor {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ) :
    ((M:ℂ)/(Real.pi:ℂ)) ^ ((s+parity χ)/2) * Complex.Gamma ((s+parity χ)/2) =
      (M:ℂ)^((s+parity χ)/2) * χ.gammaFactor s := by
  have hg : χ.gammaFactor s = Complex.Gammaℝ (s+parity χ) := by
    classical
    by_cases he : χ.Even <;> simp [parity, DirichletCharacter.gammaFactor, he]
  rw [hg, Complex.Gammaℝ_def, ← Complex.ofReal_natCast,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg M) Real.pi_pos.le, neg_div, Complex.cpow_neg]
  ring

theorem principal_conductor_one_mean : periodMean (1 : DirichletCharacter ℂ 1) = 1 := by
  simp only [periodMean, sumThrough, coeff, Nat.cast_one, div_one, zero_add, map_one]

theorem principal_mean_ne_zero (N : ℕ) [NeZero N] :
    periodMean (1 : DirichletCharacter ℂ N) ≠ 0 := by
  have he := periodMean_multiplier (one_dvd N) (1 : DirichletCharacter ℂ 1)
  simp only [map_one, principal_conductor_one_mean, one_mul] at he
  rw [he]
  exact multiplier_ne_zero _ (by norm_num)

theorem nonprincipal_mean_zero {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) :
    periodMean χ = 0 := by
  classical
  rcases M with _ | m
  · exact (NeZero.ne (0:ℕ) rfl).elim
  have hsum : sumThrough (coeff χ) (m+1) = ∑ j : ZMod (m+1), χ j := by
    rw [sumThrough_eq_range, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ j : ZMod (m+1), χ (j+1) := by
        apply Finset.sum_congr rfl
        intro j hj
        let z : ZMod (m+1) := j
        change χ (((j.val+1 : ℕ): ZMod (m+1))) = χ (z+1)
        have hz : (j.val : ZMod (m+1)) = z := ZMod.natCast_zmod_val z
        rw [Nat.cast_add, Nat.cast_one, hz]
      _ = _ := Equiv.sum_comp (Equiv.addRight (1 : ZMod (m+1))) (fun x => χ x)
  rw [periodMean, hsum, χ.sum_eq_zero_of_ne_one hχ, zero_div]

end RiemannResearch.ImprimitiveEuler
