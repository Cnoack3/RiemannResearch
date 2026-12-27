import RiemannResearch.Analysis.TwinOccurrenceTaper
import RiemannResearch.Analysis.TwinLogRigidity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Exact compensation in the distinct-occurrence integral

Keep the pole and gamma terms, composite Mangoldt samples and linear
zero terms inside the signed integral. The resulting expression has no
asymptotic error, even on an empty window.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TwinLogFilter
open CalibratedTwins MellinPrimeResolvent

def phaseTerm (n : ℕ) (v : ℝ) := Complex.exp (Complex.I * v * Real.log n)

def compositePart (X v : ℝ) :=
  ∑ n ∈ labels X, if n.Prime then (0:ℂ) else (coeff n : ℂ) * phaseTerm n v

def correctionWave (X v : ℝ) :=
  archTerm (modulated (logTaper X) v) - compositePart X v

theorem prime_split {X : ℝ} (hx : 16 ≤ X) (v : ℝ) :
    primeTerm (modulated (logTaper X) v) =
      compositePart X v + ∑ n ∈ primes X, phaseTerm n v := by
  rw [prime_polynomial hx, compositePart, primes, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · simp [hn, prime_one hn, phaseTerm]
  · simp [hn, phaseTerm]

theorem power_complex (S : Finset ℕ) (v : ℝ) :
    ((∑ n ∈ S, phaseTerm n v) * conj (∑ n ∈ S, phaseTerm n v)).re = power S v := by
  have h (n : ℕ) : phaseTerm n v = Complex.exp (↑(v*Real.log n) * Complex.I) := by
    rw [phaseTerm, Complex.ofReal_mul]
    congr 1
    ring
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_sum,
    Complex.im_sum, h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, power]
  ring

def compensated (X v : ℝ) : ℂ :=
  let f := modulated (logTaper X) v
  let M := correctionWave X v
  offAt f + archTerm (autoTest f) - totalWave f * conj M -
    M * conj (totalWave f) + M * conj M

theorem compensated_eq (rh : RiemannHypothesis) {X : ℝ} (hx : 16 ≤ X)
    (ha : ContDiff ℝ 2 (logTaper X)) (hc : HasCompactSupport (logTaper X))
    (hn : Narrow (logTaper X)) (v : ℝ) :
    (compensated X v).re = power (primes X) v := by
  obtain ⟨hf,hc',hn'⟩ := modulated_regular ha hc hn v
  unfold compensated
  rw [← power_complex]
  dsimp only
  rw [(off_actual rh hf hc' hn').2, (total_actual rh hf hc').2, prime_split hx]
  unfold correctionWave
  simp only [map_sub, map_add]
  congr 1
  ring

def compensatedOff (X : ℝ) :=
  (∫ u, signedWeight X u * (compensated X (X*u)).re) / (2*Real.pi)

theorem compensated_integral (rh : RiemannHypothesis) :
    ∀ᶠ X in atTop,
      Integrable (fun u => signedWeight X u * (compensated X (X*u)).re) ∧
      compensatedOff X = ((hits X).card : ℝ) := by
  filter_upwards [logTaper_admissible, eventually_ge_atTop (16:ℝ)] with X ha hx
  have he : (fun u => signedWeight X u * (compensated X (X*u)).re) =
      (fun u => weight (degree X) u * energy X (primes X) u) := by
    funext u
    rw [compensated_eq rh hx ha.1 ha.2.1 ha.2.2, signedWeight, energy, mul_assoc]
  unfold compensatedOff
  rw [he, full hx]
  refine ⟨?_, rfl⟩
  refine ((weight_integrable (degree_bounds hx).1).abs.const_mul
    (((primes X).card:ℝ)^2)).mono (by
      apply Continuous.aestronglyMeasurable
      unfold weight energy power
      fun_prop) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (energy_abs _ _ _) (abs_nonneg _)).trans (le_abs_self _)

theorem compensated_iff (rh : RiemannHypothesis) :
    ((1/2:ℝ) : EReal) < upper compensatedOff ↔ Twins := by
  have he : (∃ᶠ X in atTop, 1/2 < compensatedOff X) ↔ Twins := by
    rw [← often_iff]
    have hb : ∀ᶠ X in atTop, 1/2 < compensatedOff X ↔ 1/2 < J X := by
      filter_upwards [compensated_integral rh, eventually_ge_atTop (16:ℝ)] with X hh hx
      rw [hh.2, ← crossing hx, ← card_pos]
      constructor
      · intro h
        exact_mod_cast (by linarith : (0:ℝ) < (hits X).card)
      · intro h
        have hn : (1:ℝ) ≤ (hits X).card := by exact_mod_cast h
        linarith
    exact ⟨fun h => (h.and_eventually hb).mono fun _ p => p.2.mp p.1,
      fun h => (h.and_eventually hb).mono fun _ p => p.2.mpr p.1⟩
  constructor
  · intro h
    have hf : ∃ᶠ X in atTop, ((1/2:ℝ) : EReal) < (compensatedOff X : EReal) :=
      frequently_lt_of_lt_limsup (h := h)
    exact he.mp (hf.mono fun _ p => EReal.coe_lt_coe_iff.mp p)
  · intro h
    have hu : ∃ᶠ X in atTop, ((1:ℝ) : EReal) ≤ (compensatedOff X : EReal) := by
      apply ((he.mpr h).and_eventually (compensated_integral rh)).mono
      rintro X ⟨hX,_,hh⟩
      rw [hh] at hX ⊢
      have hn : 0 < (hits X).card := by exact_mod_cast (by linarith : (0:ℝ) < (hits X).card)
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hn)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1/2:ℝ) < 1))
      (le_limsup_of_frequently_le hu)

end RiemannResearch.Analysis.TwinLogFilter
