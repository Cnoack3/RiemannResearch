import RiemannResearch.Analysis.ZetaFockKernel
import RiemannResearch.Analysis.LogEulerFeature
import RiemannResearch.Analysis.CoherentFock
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirichlet coherent vectors at different levels

Source: user-provided extension of the zeta Fock kernel to TP-02 and TP-06.
We keep the original levels of the vectors. Only the product character
lives at the least common multiple. The first inner-product slot is conjugated.
-/
noncomputable section
open DirichletCharacter
open scoped LSeries.notation
namespace RiemannResearch.Analysis.DirichletFockKernel
open ZetaFockKernel hiding coherent coherent_inner
variable {m n : ℕ}

def cross (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ (Nat.lcm m n) :=
  (changeLevel (Nat.dvd_lcm_left m n) χ)⁻¹ * changeLevel (Nat.dvd_lcm_right m n) ψ

lemma lift_nat {d : ℕ} (χ : DirichletCharacter ℂ m) (h : m ∣ d)
    {k : ℕ} (hk : k.Coprime d) :
    changeLevel h χ (k : ZMod d) = χ (k : ZMod m) := by
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] using
    changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime k hk)

lemma inv_star (χ : DirichletCharacter ℂ m) (a : ZMod m) : χ⁻¹ a = star (χ a) := by
  rw [MulChar.inv_apply_eq_inv', Complex.star_def]
  by_cases h : IsUnit a
  · have ha : ‖χ a‖ = 1 := χ.unit_norm_eq_one h.unit
    exact Complex.inv_eq_conj ha
  · simp [χ.map_nonunit h]

theorem cross_apply (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (k : ℕ) :
    cross χ ψ (k : ZMod (Nat.lcm m n)) = star (χ (k : ZMod m)) * ψ (k : ZMod n) := by
  by_cases h : k.Coprime (Nat.lcm m n)
  · rw [cross, MulChar.mul_apply, inv_star, lift_nat _ _ h, lift_nat _ _ h]
  rw [(cross χ ψ).map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  by_cases hm : k.Coprime m
  · have hn : ¬ k.Coprime n := fun hn =>
      h ((hm.mul_right hn).of_dvd_right (Nat.lcm_dvd_mul m n))
    rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn), mul_zero]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hm), star_zero, zero_mul]

def feature (χ : DirichletCharacter ℂ m) (s : ℂ) (p : Nat.Primes) : ℂ :=
  χ (p.val : ZMod m) * primeFeature s p

lemma feature_le (χ : DirichletCharacter ℂ m) (s : ℂ) (p : Nat.Primes) :
    ‖feature χ s p‖ ≤ ‖primeFeature s p‖ := by
  rw [feature, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

lemma feature_sq (χ : DirichletCharacter ℂ m) (s : ℂ) (hs : 1 / 2 < s.re) :
    Summable (fun p => ‖feature χ s p‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (feature_le χ s p) _)
    (primeFeature_summable_sq s hs)

def twistedLog (χ : DirichletCharacter ℂ m) (s : ℂ) (hs : 1 / 2 < s.re) :=
  LogEulerFeature.vector (feature χ s) (feature_sq χ s hs)
    (fun p => (feature_le χ s p).trans_lt (primeFeature_norm_lt_one s hs p))

def coherent (χ : DirichletCharacter ℂ m) (s : ℂ) (hs : 1 / 2 < s.re) :=
  CoherentFock.vector (twistedLog χ s hs)

lemma feature_pair (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (s w : ℂ) (p : Nat.Primes) :
    star (feature χ s p) * feature ψ w p =
      cross χ ψ (p.val : ZMod (Nat.lcm m n)) * (p.val : ℂ) ^ (-(star s + w)) := by
  rw [feature, feature, star_mul, cross_apply, ← primeFeature_cpow, ← primeFeature_pair]
  ring

theorem coherent_inner (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (s w : ℂ) (hs : 1 / 2 < s.re) (hw : 1 / 2 < w.re) :
    inner ℂ (coherent χ s hs) (coherent ψ w hw) =
      LSeries ↗(cross χ ψ) (star s + w) := by
  rw [coherent, coherent, CoherentFock.vector_inner, twistedLog, twistedLog,
    LogEulerFeature.vector_inner]
  simp_rw [feature_pair]
  apply LSeries_eulerProduct_exp_log
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  linarith

theorem coherent_L [NeZero (Nat.lcm m n)]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (s w : ℂ) (hs : 1 / 2 < s.re) (hw : 1 / 2 < w.re) :
    inner ℂ (coherent χ s hs) (coherent ψ w hw) =
      LFunction (cross χ ψ) (star s + w) := by
  rw [coherent_inner, LFunction_eq_LSeries]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  linarith

/-- Detect coincidence of the primitive sources even across distinct levels. -/
theorem cross_eq_one_iff [NeZero (Nat.lcm m n)]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    cross χ ψ = 1 ↔ ∀ a : ℤ, χ.primitiveCharacter a = ψ.primitiveCharacter a := by
  rw [cross, inv_mul_eq_one]
  let f := changeLevel (Nat.dvd_lcm_left m n) χ
  let g := changeLevel (Nat.dvd_lcm_right m n) ψ
  have hf (a : ℤ) : f.primitiveCharacter a = χ.primitiveCharacter a :=
    primitiveCharacter_changeLevel_apply _ _ _
  have hg (a : ℤ) : g.primitiveCharacter a = ψ.primitiveCharacter a :=
    primitiveCharacter_changeLevel_apply _ _ _
  change f = g ↔ _
  constructor
  · intro h a
    rw [← hf, ← hg, h]
  · intro h
    apply MulChar.ext'
    intro x
    let a : ℤ := x.val
    have ha : (a : ZMod (Nat.lcm m n)) = x := by simp [a]
    by_cases hx : IsUnit x
    · have hc : IsCoprime a (↑(Nat.lcm m n) : ℤ) := by
        rw [← DirichletCharacter.apply_ne_zero_iff f, ha]
        exact MulChar.apply_ne_zero_iff.mpr hx
      rw [← ha, ← f.primitiveCharacter_apply_of_isCoprime hc,
        ← g.primitiveCharacter_apply_of_isCoprime hc, hf, hg, h]
    · rw [f.map_nonunit hx, g.map_nonunit hx]

/-- Equal-level version with no transports between modulus types. -/
theorem same_level [NeZero m] (χ ψ : DirichletCharacter ℂ m)
    (s w : ℂ) (hs : 1 / 2 < s.re) (hw : 1 / 2 < w.re) :
    inner ℂ (coherent χ s hs) (coherent ψ w hw) =
      LFunction (χ⁻¹ * ψ) (star s + w) := by
  have h : 1 < (star s + w).re := by simp; linarith
  rw [coherent_inner, LFunction_eq_LSeries _ h]
  have hf : (fun k : ℕ => cross χ ψ (k : ZMod (Nat.lcm m m))) =
      (fun k : ℕ => (χ⁻¹ * ψ) (k : ZMod m)) := by
    funext k
    rw [cross_apply, MulChar.mul_apply, inv_star]
  exact congrArg (fun f => LSeries f (star s + w)) hf

/-- The finite Euler correction from the primitive source, without any
loss from primes already dividing its conductor. -/
theorem primitive_factor [NeZero m] (θ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗θ s = LSeries ↗(θ.primitiveCharacter) s *
      ∏ p ∈ m.primeFactors, (1 - θ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  simpa only [changeLevel_primitiveCharacter] using
    LSeries_changeLevel θ.conductor_dvd_level θ.primitiveCharacter hs

theorem conductor_bound [NeZero m] (θ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries ↗θ s‖ ≤ ‖LSeries ↗(θ.primitiveCharacter) s‖ *
      ∏ p ∈ m.primeFactors, (1 + ‖θ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re)) := by
  rw [primitive_factor θ hs, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro p hp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos
    (Nat.prime_of_mem_primeFactors hp).pos, Complex.neg_re]

end RiemannResearch.Analysis.DirichletFockKernel
