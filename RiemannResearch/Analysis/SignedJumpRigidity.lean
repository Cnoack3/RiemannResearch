import Mathlib.NumberTheory.LSeries.PrimesInAP
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Signed jump rigidity at a shift of two

Source: the user's signed jump question and Mixed TP-06 papers 4551 and 4553.
We subtract two real contour readings before applying any nonlinear test.
The contour includes the left integral, the pole and zeros with multiplicity.
All statements with a contour index take its limit at fixed arithmetic sites.
The unbounded occurrence of a small positive difference remains open.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.SignedJumpRigidity
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletContourReadout PrimorialProjection TwinPowerTransfer
open TwinCRT LogarithmicPrimePairs
open CalibratedTwins (Twins)

/-- A base for the recovered log. A missing Euler factor can set a nonprime
site to log 1. At a prime larger than the modulus this cannot happen. -/
def Base (m a : ℕ) : Prop :=
  1 ≤ a ∧ (m.Prime → a = m) ∧ (¬m.Prime → a ^ 2 ≤ m)

private theorem small_base {n a : ℕ} (hn : 32 ≤ n) (ha : a ^ 2 ≤ n + 2) :
    4 * a ≤ n := by
  by_cases h : a ≤ 5
  · omega
  · nlinarith [show 6 ≤ a by omega]

private theorem log_sandwich {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ b / a - 1 := by
  rw [← Real.log_div hb.ne' ha.ne']
  exact ⟨by simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hb ha),
    Real.log_le_sub_one_of_pos (div_pos hb ha)⟩

/-- The scale n makes a twin jump nearly 2. A competing positive jump
from a nonprime site has size at least 4. -/
theorem separation {n a b : ℕ} (hn : 32 ≤ n) (ha : Base n a) (hb : Base (n + 2) b) :
    let d := (n : ℝ) * (Real.log b - Real.log a)
    (n.Prime ∧ (n + 2).Prime → 7 / 4 ≤ d ∧ d ≤ 2) ∧
      (¬(n.Prime ∧ (n + 2).Prime) → d ≤ 0 ∨ 4 ≤ d) := by
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a from ha.1)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb.1)
  obtain ⟨hl,hu⟩ := log_sandwich ha' hb'
  have hlow := mul_le_mul_of_nonneg_left hl h0.le
  dsimp only
  constructor
  · rintro ⟨hp,hq⟩
    have hupp := mul_le_mul_of_nonneg_left hu h0.le
    rw [ha.2.1 hp, hb.2.1 hq, Nat.cast_add, Nat.cast_ofNat] at hlow hupp ⊢
    constructor
    · refine le_trans ?_ hlow
      field_simp
      linarith
    · refine le_trans hupp ?_
      field_simp
      linarith
  · intro h
    by_cases hba : b ≤ a
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos h0.le
        (sub_nonpos.mpr (Real.log_le_log hb' (by exact_mod_cast hba))))
    right
    refine le_trans ?_ hlow
    by_cases hq : (n + 2).Prime
    · have hp : ¬n.Prime := fun hp => h ⟨hp,hq⟩
      have hsmall := small_base hn ((ha.2.2 hp).trans (by omega))
      have hh : 2 * (a : ℝ) ≤ b := by
        exact_mod_cast (show 2 * a ≤ b by rw [hb.2.1 hq]; omega)
      have hh' : (a : ℝ) / b ≤ 1 / 2 := (div_le_iff₀ hb').mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hh' h0.le]
    · have hs : 4 * (b : ℝ) ≤ n := by exact_mod_cast small_base hn (hb.2.2 hq)
      have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hh h0.le]

variable {q : ℕ} [NeZero q]

/-- Real part after undoing the known character phase. -/
def jump (grh : GRH) (χ : DirichletCharacter ℂ q) (n j : ℕ) : ℝ :=
  (χ ((n : ZMod q)⁻¹) * site χ (all_sites grh χ).choose n j).re

/-- At an integer above the modulus, the limiting reading has one of the
prescribed bases, including at nonunits and proper prime powers. -/
theorem jump_limit (grh : GRH) (χ : DirichletCharacter ℂ q) {m : ℕ}
    (hm : 3 ≤ m) (hq : q < m) :
    ∃ a : ℕ, Base m a ∧ Tendsto (jump grh χ m) atTop (𝓝 (Real.log a)) := by
  have ht : Tendsto (jump grh χ m) atTop
      (𝓝 ((χ ((m : ZMod q)⁻¹) * (χ m * (Λ m : ℂ))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((all_sites grh χ).choose_spec m hm).const_mul (χ ((m : ZMod q)⁻¹)))
  by_cases hu : IsUnit (m : ZMod q)
  · rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one, one_mul,
      Complex.ofReal_re] at ht
    by_cases hp : m.Prime
    · exact ⟨m,⟨by omega,fun _ => rfl,fun h => (h hp).elim⟩,by
        rwa [vonMangoldt_apply_prime hp] at ht⟩
    by_cases hw : IsPrimePow m
    · obtain ⟨p,k,hp',hk,he⟩ := (proper_iff m).mp ⟨hw,hp⟩
      have hh : p ^ 2 ≤ m := by
        rw [← he]
        exact pow_le_pow_right₀ hp'.one_lt.le hk
      refine ⟨p,⟨hp'.one_lt.le,fun h => (hp h).elim,fun _ => hh⟩,?_⟩
      have hv : Λ m = Real.log p := by
        rw [← he, vonMangoldt_apply_pow (show k ≠ 0 by omega), vonMangoldt_apply_prime hp']
      rwa [hv] at ht
    · refine ⟨1,⟨le_rfl,fun h => (hp h).elim,fun _ => by simp; omega⟩,?_⟩
      simpa only [vonMangoldt_eq_zero_iff.mpr hw, Nat.cast_one, Real.log_one] using ht
  · have hp : ¬m.Prime := by
      intro hp
      apply hu
      rw [ZMod.isUnit_iff_coprime]
      exact hp.coprime_iff_not_dvd.mpr fun hd =>
        (not_le_of_gt hq) (Nat.le_of_dvd (NeZero.pos q) hd)
    refine ⟨1,⟨le_rfl,fun h => (hp h).elim,fun _ => by simp; omega⟩,?_⟩
    simpa [MulChar.map_nonunit χ hu] using ht

/-- Conductor one on the left, an arbitrary character on the right. -/
def signed (grh : GRH) (χ : DirichletCharacter ℂ q) (n j : ℕ) : ℝ :=
  n * (jump grh χ (n + 2) j - jump grh (1 : DirichletCharacter ℂ 1) n j)

private theorem approx (grh : GRH) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : 32 ≤ n) (hq : q < n + 2) :
    ∃ a b : ℕ, Base n a ∧ Base (n + 2) b ∧
      ∀ᶠ j in atTop, |signed grh χ n j - (n : ℝ) * (Real.log b - Real.log a)| < 1 / 4 := by
  obtain ⟨a,ha,hta⟩ := jump_limit grh (1 : DirichletCharacter ℂ 1) (m := n)
    (by omega) (by omega)
  obtain ⟨b,hb,htb⟩ := jump_limit grh χ (m := n + 2) (by omega) hq
  have ht : Tendsto (signed grh χ n) atTop
      (𝓝 ((n : ℝ) * (Real.log b - Real.log a))) :=
    (htb.sub hta).const_mul _
  refine ⟨a,b,ha,hb,?_⟩
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht (1 / 4) (by norm_num)

/-- The open interval (1,3) has a fixed safety margin on both sides.
The index j is common to the two contour exhaustions. -/
theorem actual_window (grh : GRH) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : 32 ≤ n) (hq : q < n + 2) :
    ∀ᶠ j in atTop,
      (n.Prime ∧ (n + 2).Prime →
        3 / 2 ≤ signed grh χ n j ∧ signed grh χ n j ≤ 5 / 2) ∧
      (¬(n.Prime ∧ (n + 2).Prime) →
        signed grh χ n j ≤ 1 ∨ 3 ≤ signed grh χ n j) := by
  obtain ⟨a,b,ha,hb,ht⟩ := approx grh χ hn hq
  obtain ⟨h1,h2⟩ := separation hn ha hb
  filter_upwards [ht] with j hj
  rw [abs_lt] at hj
  constructor
  · intro hp
    obtain ⟨hl,hu⟩ := h1 hp
    constructor <;> linarith
  · intro hp
    rcases h2 hp with h | h
    · left; linarith
    · right; linarith

theorem window_iff (grh : GRH) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : 32 ≤ n) (hq : q < n + 2) :
    ∀ᶠ j in atTop, (1 < signed grh χ n j ∧ signed grh χ n j < 3) ↔
      n.Prime ∧ (n + 2).Prime := by
  filter_upwards [actual_window grh χ hn hq] with j h
  constructor
  · rintro ⟨hl,hu⟩
    by_contra hp
    rcases h.2 hp with h | h <;> linarith
  · intro hp
    obtain ⟨hl,hu⟩ := h.1 hp
    constructor <;> linarith

/-- This readout is continuous and uses only the signed difference. -/
def plateau (x : ℝ) := min 1 (max 0 (2 - 2 * |x - 2|))

private theorem plateau_eq {x : ℝ} (hl : 3 / 2 ≤ x) (hu : x ≤ 5 / 2) :
    plateau x = 1 := by
  have h : |x - 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem plateau_zero {x : ℝ} (h : x ≤ 1 ∨ 3 ≤ x) : plateau x = 0 := by
  have h' : 1 ≤ |x - 2| := by
    rcases h with h | h
    · linarith [neg_le_abs (x - 2)]
    · linarith [le_abs_self (x - 2)]
  rw [plateau, max_eq_left (by linarith), min_eq_right (by norm_num)]

def mass (grh : GRH) (χ : DirichletCharacter ℂ q) (X j : ℕ) : ℝ :=
  (∑ n ∈ block X, Real.log n * Real.log (n + 2 : ℕ) * plateau (signed grh χ n j)) / X

/-- One common truncation index works on the entire given block. -/
theorem mass_eq (grh : GRH) (χ : DirichletCharacter ℂ q) {X : ℕ}
    (hx : 32 ≤ X) (hq : q ≤ X + 2) :
    ∀ᶠ j in atTop, mass grh χ X j = W X := by
  have hh := (Filter.eventually_all_finset (block X)).mpr
    (fun n hn => actual_window grh χ (n := n)
      (by have := (mem_Ioc.mp hn).1; omega) (by have := (mem_Ioc.mp hn).1; omega))
  filter_upwards [hh] with j hj
  unfold mass W primeOnlyBlock block
  congr 1
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime ∧ (n + 2).Prime
  · obtain ⟨hl,hu⟩ := (hj n hn).1 hp
    rw [plateau_eq hl hu, mul_one, if_pos hp, vonMangoldt_apply_prime hp.1,
      vonMangoldt_apply_prime hp.2]
  · rw [plateau_zero ((hj n hn).2 hp), mul_zero, if_neg hp]

/-- The signed primorial comparison equals a single continuous window on
the zeta/Dirichlet jump difference. No primality test occurs in either readout. -/
theorem signed_recovery (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ X + 2 →
      ∀ χ : DirichletCharacter ℂ q, ∀ᶠ j in atTop, ∀ s : Finset OddPrime,
        wheel s ^ 4 ≤ X → mass grh χ X j = signedWheel X s (band X) := by
  filter_upwards [eventually_ge_atTop 32, band_signed_eventually] with X hx h
  intro q inst hq χ
  filter_upwards [mass_eq grh χ hx hq] with j hj
  exact fun s hs => hj.trans (h s hs).symm

/-- A fixed character suffices. Occurrence of the window is a separate
strict arithmetic assertion. -/
theorem cofinal_iff (grh : GRH) (χ : DirichletCharacter ℂ q) :
    Twins ↔ ∀ B : ℕ, ∃ n > B, ∀ᶠ j in atTop,
      1 < signed grh χ n j ∧ signed grh χ n j < 3 := by
  constructor
  · intro h B
    obtain ⟨n,hn,hp,hp'⟩ := h (B + q + 32)
    exact ⟨n,by omega,(window_iff grh χ (n := n) (by omega) (by omega)).mono
      fun _ hj => hj.mpr ⟨hp,hp'⟩⟩
  · intro h B
    obtain ⟨n,hn,hj⟩ := h (B + q + 32)
    obtain ⟨j,h1,h2⟩ := (hj.and
      (window_iff grh χ (n := n) (by omega) (by omega))).exists
    exact ⟨n,by omega,h2.mp h1⟩

private theorem log_large {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    1 / 2 ≤ Real.log b - Real.log a := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a from ha)
  have h2 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h3 : 2 * (a : ℝ) ≤ b := by exact_mod_cast hab
  have h4 : (a : ℝ) / b ≤ 1 / 2 := (div_le_iff₀ h2).mpr (by linarith)
  linarith only [h4, (log_sandwich h1 h2).1]

private theorem isolated {n : ℕ} (hn : 32 ≤ n) (h0 : ¬n.Prime)
    (h2 : (n + 2).Prime) (h4 : ¬(n + 2 + 2).Prime)
    (grh : GRH) (χ : DirichletCharacter ℂ q) (hq : q < n + 2) :
    ∀ᶠ j in atTop, (n : ℝ) / 3 < signed grh χ n j ∧
      signed grh χ (n + 2) j < -((n : ℝ) / 3) := by
  obtain ⟨a,b,ha,hb,hab⟩ := approx grh χ hn hq
  obtain ⟨c,d,hc,hd,hcd⟩ := approx grh χ (n := n + 2) (by omega) (by omega)
  have hs := small_base hn ((ha.2.2 h0).trans (by omega))
  have ht := small_base (n := n + 2) (by omega) (hd.2.2 h4)
  have hl := log_large ha.1 (b := b) (by rw [hb.2.1 h2]; omega)
  have hu := log_large hd.1 (b := c) (by rw [hc.2.1 h2]; omega)
  have hx : (32 : ℝ) ≤ n := by exact_mod_cast hn
  filter_upwards [hab,hcd] with j hj hk
  rw [abs_lt] at hj hk
  constructor
  · linarith only [hx,hj.1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have h := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (n + 2) : (0:ℝ) ≤ ↑(n + 2 : ℕ))
    push_cast at h hk
    linarith only [hx,hk.2,h]

/-- Strict sign changes on the actual contour data are guaranteed even across
three consecutive sites where the desired coefficient vanishes. Dirichlet's
theorem at 7 modulo 15 supplies isolated primes with two composite neighbors. -/
theorem sign_change_without_hit (grh : GRH) (χ : DirichletCharacter ℂ q) (B : ℕ) :
    ∃ n > B, 32 ≤ n ∧ ∀ᶠ j in atTop,
      (n : ℝ) / 3 < signed grh χ n j ∧ signed grh χ (n + 2) j < -((n : ℝ) / 3) ∧
        plateau (signed grh χ n j) = 0 ∧ plateau (signed grh χ (n + 1) j) = 0 ∧
          plateau (signed grh χ (n + 2) j) = 0 := by
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (B + q + 36) (q := 15) (a := 7) (by decide) (by decide)
  change p % 15 = 7 % 15 at hmod
  let n := p - 2
  have hn : 32 ≤ n := by unfold n; omega
  have he : n + 2 = p := by unfold n; omega
  have h0 : ¬n.Prime := by
    intro h
    have hd : 5 ∣ n := by omega
    have := (Nat.dvd_prime h).mp hd
    omega
  have h1 : ¬(n + 1).Prime := by
    intro h
    have hd : 2 ∣ n + 1 := by
      rcases hprime.eq_two_or_odd with hh | hh <;> omega
    have := (Nat.dvd_prime h).mp hd
    omega
  have h4 : ¬(n + 2 + 2).Prime := by
    intro h
    have hd : 3 ∣ n + 2 + 2 := by omega
    have := (Nat.dvd_prime h).mp hd
    omega
  refine ⟨n,by omega,hn,?_⟩
  have h2 : (n + 2).Prime := he.symm ▸ hprime
  filter_upwards [isolated hn h0 h2 h4 grh χ (by omega),
    actual_window grh χ (n := n + 1) (by omega) (by omega)] with j hj hm
  have hx : (32 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hj.1,hj.2,plateau_zero (Or.inr (by linarith [hj.1])),
    plateau_zero (hm.2 (fun hh => h1 hh.1)),plateau_zero (Or.inl (by linarith [hj.2]))⟩

open MeasureTheory MarkedFourierTail TentFourierIntegral TentFourierInversion
open TentSpectralPairing (wave wave_add wave_norm)

/-- The plateau has a signed integrable Fourier density. -/
def density (ξ : ℝ) : ℝ :=
  2 * (tentTransform 1 ξ - tentTransform (1 / 2) ξ)

theorem density_sign : 0 < density 0 ∧ density 1 < 0 := by
  constructor
  · norm_num [density, tentTransform]
  · have he : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    simp only [density, tentTransform, if_neg one_ne_zero, mul_one, Real.sin_pi,
      he, Real.sin_pi_div_two, zero_div, zero_pow (by decide : 2 ≠ 0)]
    have hp := Real.pi_pos
    have hh : 0 < (1 / Real.pi) ^ 2 := by positivity
    linarith

private theorem two_tents (x : ℝ) :
    2 * (tent 1 (x - 2) - tent (1 / 2) (x - 2)) = plateau x := by
  unfold tent plateau
  rcases le_total |x - 2| (1 / 2) with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (show 1 / 2 - |x - 2| ≤ 0 by linarith)]
    rcases le_total |x - 2| 1 with h' | h'
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num)]
      ring

private theorem wave_int (x v : ℝ) :
    Integrable (fun ξ => wave ξ x * (tentTransform v ξ : ℂ)) := by
  have hg := tentTransform_integrable_complex v
  apply hg.norm.mono' (((show Continuous (fun ξ => wave ξ x) by
    unfold wave; fun_prop).aestronglyMeasurable).mul hg.aestronglyMeasurable)
  exact ae_of_all _ fun ξ => by simp [norm_mul,wave_norm]

/-- Real Fourier inversion on the normalized signed jump. -/
theorem inversion (x : ℝ) :
    Integrable (fun ξ => wave ξ (x - 2) * (density ξ : ℂ)) ∧
    (∫ ξ : ℝ, wave ξ (x - 2) * (density ξ : ℂ)) = (plateau x : ℂ) := by
  have he (ξ : ℝ) : wave ξ (x - 2) * (density ξ : ℂ) =
      2 * (wave ξ (x - 2) * (tentTransform 1 ξ : ℂ) -
        wave ξ (x - 2) * (tentTransform (1 / 2) ξ : ℂ)) := by
    unfold density
    push_cast
    ring
  have h1 := wave_int (x - 2) 1
  have h2 := wave_int (x - 2) (1 / 2)
  simp_rw [he]
  refine ⟨(h1.sub h2).const_mul _,?_⟩
  rw [integral_const_mul, integral_sub h1 h2, ← two_tents]
  unfold wave
  rw [integral_tentTransform_phase 1 (by norm_num),
    integral_tentTransform_phase (1 / 2) (by norm_num)]
  push_cast <;> rfl

/-- Oppositely oriented Mellin phases from the two actual contour jumps. -/
def phase (grh : GRH) (χ : DirichletCharacter ℂ q) (n j : ℕ) (ξ : ℝ) : ℂ :=
  wave ξ (n * jump grh χ (n + 2) j) *
  wave ξ (-(n * jump grh (1 : DirichletCharacter ℂ 1) n j)) * wave ξ (-2)

theorem phase_eq (grh : GRH) (χ : DirichletCharacter ℂ q) (n j : ℕ) (ξ : ℝ) :
    phase grh χ n j ξ = wave ξ (signed grh χ n j - 2) := by
  rw [phase, wave_add, wave_add, signed, mul_sub, sub_eq_add_neg, sub_eq_add_neg]

def spectrum (grh : GRH) (χ : DirichletCharacter ℂ q) (X j : ℕ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ block X, ((Real.log n * Real.log (n + 2 : ℕ) : ℝ) : ℂ) *
    (phase grh χ n j ξ * (density ξ : ℂ))

/-- Exact integral identity for finite contour readings, before taking any limit. -/
theorem spectrum_eq (grh : GRH) (χ : DirichletCharacter ℂ q) (X j : ℕ) :
    Integrable (spectrum grh χ X j) ∧
      (∫ ξ, spectrum grh χ X j ξ).re / X = mass grh χ X j := by
  unfold spectrum mass
  simp_rw [phase_eq]
  have hi (n : ℕ) (_ : n ∈ block X) :
      Integrable (fun ξ => ((Real.log n * Real.log (n + 2 : ℕ) : ℝ) : ℂ) *
        (wave ξ (signed grh χ n j - 2) * (density ξ : ℂ))) :=
    (inversion (signed grh χ n j)).1.const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, fun x => (inversion x).2]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The actual Mellin–Fourier integral stabilizes to the signed difference
of paper-4551. This identifies the coefficient without asserting its sign. -/
theorem spectral_recovery (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ X + 2 →
      ∀ χ : DirichletCharacter ℂ q, ∀ᶠ j in atTop, ∀ s : Finset OddPrime,
        wheel s ^ 4 ≤ X →
          (∫ ξ, spectrum grh χ X j ξ).re / X = signedWheel X s (band X) := by
  filter_upwards [signed_recovery grh] with X hX
  intro q inst hq χ
  filter_upwards [hX q hq χ] with j hj
  exact fun s hs => (spectrum_eq grh χ X j).2.trans (hj s hs)

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separation

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.jump_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jump_limit

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.actual_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_window

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.window_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_iff

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.mass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_eq

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.signed_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_recovery

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_iff

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.density_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_sign

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.inversion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inversion

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.spectrum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectrum_eq

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.spectral_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectral_recovery

/-- info: 'RiemannResearch.Analysis.SignedJumpRigidity.sign_change_without_hit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sign_change_without_hit

end RiemannResearch.Analysis.SignedJumpRigidity
