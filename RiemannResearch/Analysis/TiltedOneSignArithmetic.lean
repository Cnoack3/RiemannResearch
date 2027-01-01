import RiemannResearch.Analysis.TiltedWeakSingleton
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.GallagherEulerTail
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Data.Nat.Prime.Infinite
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import RiemannResearch.NumberTheory.Transcendence.FactorialPrimeSmallness
import RiemannResearch.Analysis.GallagherArithmeticInput
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Arithmetic of the one-sign tests

For the singleton the normalized count converges to one but never equals
one. For any nonempty pattern with positive singular series a nonzero
discrepancy occurs on arbitrarily large blocks. The last result treats
patterns with a local obstruction. No asymptotic for admissible patterns
of size at least two is assumed or proved here.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign
open PrimeTupleCountLaws

open Asymptotics RiemannResearch.NumberTheory.PrimeNumberTheorem in
/-- The normalization on (X, 2X] follows from the ordinary prime number theorem.
The natural cutoff step follows the proof of prime_mass_limit in GallagherPrimeGap. -/
theorem singleton_rate : HardyLittlewood {1} := by
  unfold HardyLittlewood
  rw [Weak.singleton_series]
  have hpi : Tendsto (fun X : ℕ => (X.primeCounting : ℝ) * Real.log X / X) atTop (𝓝 1) := by
    have hp := pi_alt'.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (isEquivalent_iff_tendsto_one ?_).mp hp |>.congr (fun X => ?_)
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact (div_pos (by exact_mod_cast (by omega : 0 < X))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))).ne'
    · simp [Function.comp_def, div_div_eq_mul_div]
  have hcut : Tendsto (fun X : ℕ => 2 * X) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with X hX
    omega
  have hlog : Tendsto (fun X : ℕ => Real.log 2 / Real.log (↑(2*X : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcut))
  have h := (((hpi.comp hcut).const_mul 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlog)).sub hpi
  rw [show (2:ℝ) * 1 * (1 - 0) - 1 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hs : X.primesLE ⊆ (2*X).primesLE := by
    intro n hn
    rw [Nat.mem_primesLE] at hn ⊢
    exact ⟨hn.1.trans (by omega), hn.2⟩
  have ha : actual {1} X = (2*X).primesLE \ X.primesLE := by
    ext n
    by_cases hp : n.Prime
    · simp [actual, Nat.mem_primesLE, hp]
      omega
    · simp [actual, Nat.mem_primesLE, hp]
  simp only [Function.comp_apply, rate, scale, card_singleton, pow_one, ha]
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (X : ℝ) ≠ 0 := by linarith
  have hl := (Real.log_pos (show (1:ℝ) < 2 * (X : ℝ) by linarith)).ne'
  field_simp
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx0]
  ring

open Polynomial RiemannResearch.NumberTheory.Transcendence in
/-- The one-root version of the Lindemann argument in PiLindemann.
An integral exponential value would give a small nonzero integer. -/
private theorem exp_nat_ne_nat {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    Complex.exp (a : ℂ) ≠ (m : ℂ) := by
  intro h
  let F : Polynomial ℤ := Polynomial.X - Polynomial.C (a : ℤ)
  have hf : F.eval 0 ≠ 0 := by simp [F, ha.ne']
  have hr : (a : ℂ) ∈ F.aroots ℂ := by
    unfold F
    rw [aroots_X_sub_C]
    simp
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx F hf
  obtain ⟨p,hp,hbig,hsmall⟩ := exists_prime_smallness c 1 (max (F.eval 0).natAbs m)
  obtain ⟨n,hn,g,_,hg⟩ := hc p ((le_max_left _ _).trans_lt hbig) hp
  have hb := hg hr
  rw [one_mul] at hsmall
  have hev : aeval (a : ℂ) g = ((g.eval (a : ℤ) : ℤ) : ℂ) := by
    rw [show (a : ℂ) = algebraMap ℤ ℂ (a : ℤ) by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval] <;> simp
  rw [zsmul_eq_mul, nsmul_eq_mul, h, hev] at hb
  have hj : ‖((n * (m : ℤ) - (p : ℤ) * g.eval (a : ℤ) : ℤ) : ℂ)‖ < 1 := by
    push_cast
    exact hb.trans_lt hsmall
  rw [Complex.norm_intCast] at hj
  have he : n * (m : ℤ) - (p : ℤ) * g.eval (a : ℤ) = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast hj)
  have hd : (p : ℤ) ∣ n * (m : ℤ) := ⟨_, sub_eq_zero.mp he⟩
  have hd' := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left hn
  have hpm : p ∣ m := by exact_mod_cast hd'
  exact (not_lt_of_ge (Nat.le_of_dvd hm hpm)) ((le_max_right _ _).trans_lt hbig)

/-- No exceptional block can be chosen even by passing to a sparse subsequence. -/
theorem singleton_ne {X : ℕ} (hx : 1 ≤ X) : rate {1} X ≠ tupleSingularSeries {1} := by
  intro h
  have hp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  rw [Weak.singleton_series, rate, scale, card_singleton, pow_one,
    div_mul_eq_mul_div, div_eq_iff hp.ne', one_mul, mul_comm] at h
  have he := congrArg Real.exp h
  rw [← nsmul_eq_mul, Real.exp_nsmul, Real.exp_log hp] at he
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_exp] at hc
  apply exp_nat_ne_nat (a := X) (m := X ^ (actual {1} X).card) hx (pow_pos hx _)
  rw [Nat.cast_pow]
  exact hc.symm

/-- For a nonempty pattern with positive series, exact equality on a whole
tail is impossible. Compare X with X^m for a prime larger than both X and
the count. No irrationality hypothesis on the singular series is needed. -/
theorem discrepancy_often {D : Finset ℕ} (hd : D.Nonempty)
    (hs : 0 < tupleSingularSeries D) :
    ∃ᶠ X : ℕ in atTop, rate D X ≠ tupleSingularSeries D := by
  by_contra hn
  have he : ∀ᶠ X : ℕ in atTop, rate D X = tupleSingularSeries D :=
    (not_frequently.mp hn).mono fun _ h => Classical.byContradiction h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let X := N + 2
  have hx : N ≤ X := by unfold X; omega
  have hx' : 1 < X := by unfold X; omega
  have hp : 0 < X := by omega
  have hc : 0 < (actual D X).card := by
    by_contra! h
    have e := hN X hx
    rw [rate, Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at e
    exact hs.ne' e.symm
  obtain ⟨m, hm, hprime⟩ := Nat.exists_infinite_primes (X + (actual D X).card + 1)
  have h := (hN (X^m) (hx.trans (Nat.le_self_pow hprime.ne_zero _))).trans (hN X hx).symm
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hx')
  unfold rate scale at h
  rw [Nat.cast_pow, Real.log_pow, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)] at h
  have hid : m^D.card * (actual D (X^m)).card * X = (actual D X).card * X^m := by
    have eq : (m : ℝ)^D.card * (actual D (X^m)).card * X =
        ((actual D X).card : ℝ) * (X : ℝ)^m := by
      apply mul_left_cancel₀ (pow_pos hlog D.card).ne'
      linarith only [h]
    exact_mod_cast eq
  have hv : m ∣ (actual D X).card * X^m := by
    rw [← hid]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self m (Finset.card_pos.mpr hd).ne') _) _
  rcases hprime.dvd_mul.mp hv with h1|h2
  · have := Nat.le_of_dvd hc h1
    omega
  · have := Nat.le_of_dvd hp (hprime.dvd_of_dvd_pow h2)
    omega

/-- A local obstruction already kills the entire block once X is at
least the cardinality of the pattern. The diameter need not be bounded. -/
theorem obstructed_rate_zero {D : Finset ℕ} (h₀ : 0 ∉ D) (hn : ¬ Gallagher.Admissible D)
    {X : ℕ} (hX : D.card ≤ X) : rate D X = 0 := by
  rw [Gallagher.admissible_iff_small] at hn
  push Not at hn
  obtain ⟨p,hpX,hp⟩ := hn
  have hx := hpX.trans hX
  have hall : Gallagher.residues D p = range p.val := by
    refine eq_of_subset_of_card_le ?_ (by simpa using hp)
    intro a ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ p.property.pos)
  have he : actual D X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn',ht⟩ := mem_filter.mp hn
    have hx' := (mem_Ioc.mp hn').1
    let a := (p.val - (n-1) % p.val) % p.val
    have ha : a ∈ Gallagher.residues D p := by
      rw [hall]
      exact mem_range.mpr (Nat.mod_lt _ p.property.pos)
    obtain ⟨d,hd,hde⟩ := mem_image.mp ha
    have hd' : d ≠ 0 := fun e => h₀ (e ▸ hd)
    have hpr := ht d hd
    rw [show n + (d-1) = (n-1) + d by omega] at hpr
    have hm : p.val ∣ (n-1)+d := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod,hde]
      simp only [a, Nat.add_mod_mod]
      rw [Nat.add_sub_of_le (Nat.mod_lt (n-1) p.property.pos).le, Nat.mod_self])
    have eq := (Nat.dvd_prime hpr).mp hm |>.resolve_left p.property.ne_one
    omega
  simp [rate,he]

/-- An obstructed pattern has no starts once the whole block exceeds the
obstructing prime. Compare GallagherArithmeticInput.obstructed_anchors_subset. -/
theorem hl_obstructed {D : Finset ℕ} (h₀ : 0 ∉ D) (hn : ¬ Gallagher.Admissible D) :
    HardyLittlewood D := by
  have hz := Gallagher.singular_series_zero_of_obstruction hn
  unfold HardyLittlewood
  rw [hz]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop D.card] with X hx
  exact (obstructed_rate_zero h₀ hn hx).symm

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.singleton_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_rate

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.singleton_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_ne

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.discrepancy_often' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discrepancy_often

/-- info: 'RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign.hl_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hl_obstructed

end RiemannResearch.Analysis.TiltedPrimeOrdinate.OneSign
