import RiemannResearch.RH.HorizontalEnergyCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reading an individual horizontal mark from a normalized Mellin moment

For the Tracy–Widom/Mellin research agenda (4 December 2026), this module
quantifies how the growing Mellin bandwidth can counteract dilution. Use the
actual multiplicity-weighted population and one extra unit of mass at mark
zero, so the normalized moment also makes sense at an empty cutoff. Reflection
puts either sign of every horizontal mark into the one-sided exponential sum.
No convergence statement for a prime-side statistic is assumed or proved.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualMellinPeak
open ActualZeroOrdinate ZeroOrdinate

def population (T : ℝ) : ℝ := 1 + (Ncount 0 T : ℝ)

def tiltedTotal (T H : ℝ) : ℝ :=
  1 + realSum T (fun z => Real.exp (H * (z.re - 1/2)))

def logMoment (T H : ℝ) : ℝ :=
  Real.log (tiltedTotal T H / population T) / H

private theorem population_pos (T : ℝ) : 0 < population T := by
  unfold population
  positivity

private theorem total_pos (T H : ℝ) : 0 < tiltedTotal T H := by
  have h := realSum_nonneg T (fun z => Real.exp (H * (z.re - 1/2))) (fun _ _ => (Real.exp_pos _).le)
  unfold tiltedTotal
  linarith

/-- Exact normalization, including the extra mass at zero. -/
theorem logMoment_mul (T H : ℝ) (hH : H ≠ 0) :
    logMoment T H * H = Real.log (tiltedTotal T H) - Real.log (population T) := by
  rw [logMoment, div_mul_cancel₀ _ hH, Real.log_div (total_pos T H).ne' (population_pos T).ne']

private theorem exp_mark_le_total {T : ℝ} (H : ℝ) {z : ℂ} (hz : z ∈ cutoff T) :
    Real.exp (H * (z.re - 1/2)) ≤ tiltedTotal T H := by
  let f := fun w : ℂ => Real.exp (H * (w.re - 1/2))
  have hm : (1 : ℝ) ≤ (zeroMult z : ℝ) := by exact_mod_cast (show 1 ≤ zeroMult z from multiplicity_pos hz)
  have h := Finset.single_le_sum (s := cutoff T) (f := fun w => (zeroMult w : ℝ) * f w)
    (fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hz
  have hf := mul_le_mul_of_nonneg_right hm (Real.exp_pos (H * (z.re - 1/2))).le
  change f z ≤ 1 + ∑ w ∈ cutoff T, (zeroMult w : ℝ) * f w
  change 1 * f z ≤ (zeroMult z : ℝ) * f z at hf
  linarith

/-- For either sign of the mark, the finite-sample loss is at most log(N+1)/H.
The reflected root lies at the same height, so this is uniform over other labels. -/
theorem mark_le_logMoment_add_entropy {T H : ℝ} (hH : 0 < H) {z : ℂ} (hz : z ∈ cutoff T) :
    |z.re - 1/2| ≤ logMoment T H + Real.log (population T) / H := by
  have he : Real.exp (H * |z.re - 1/2|) ≤ tiltedTotal T H := by
    by_cases hs : 0 ≤ z.re - 1/2
    · rw [abs_of_nonneg hs]
      exact exp_mark_le_total H hz
    · rw [abs_of_neg (lt_of_not_ge hs)]
      have h := exp_mark_le_total H (reflect_mem hz)
      rw [reflect_re, show 1 - z.re - 1/2 = -(z.re - 1/2) by ring] at h
      exact h
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  calc
    _ ≤ Real.log (tiltedTotal T H) / H := (le_div_iff₀ hH).mpr (by linarith only [hl])
    _ = _ := by
      unfold logMoment
      rw [Real.log_div (total_pos T H).ne' (population_pos T).ne']
      ring

/-- If M bounds every mark, the normalized log moment is at most M. Together
with the preceding lemma this encloses the largest observed mark. -/
theorem logMoment_le_of_marks_le {T H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hm : ∀ z ∈ cutoff T, z.re - 1/2 ≤ M) : logMoment T H ≤ M := by
  have hsum := realSum_mono T (fun z => Real.exp (H * (z.re - 1/2)))
    (fun _ => 1 * Real.exp (H*M)) (fun z hz => by
      rw [one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm z hz) hH.le))
  rw [realSum_mul_const, realSum_one] at hsum
  have he : 1 ≤ Real.exp (H*M) := Real.one_le_exp (mul_nonneg hH.le hM)
  have ht : tiltedTotal T H / population T ≤ Real.exp (H*M) := by
    apply (div_le_iff₀ (population_pos T)).mpr
    unfold tiltedTotal population
    linarith only [hsum,he]
  have hl := Real.log_le_log (div_pos (total_pos T H) (population_pos T)) ht
  rw [Real.log_exp] at hl
  exact (div_le_iff₀ hH).mpr (by linarith only [hl])

/-- An explicit same-prime exponent makes the per-mark normalization loss at
most ε. No product of different primes is used in this choice. -/
theorem entropy_le_of_primePower_exponent (T : ℝ) {p k : ℕ} (hp : p.Prime)
    {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (hcut : ⌈Real.log (population T) / (ε * Real.log (p : ℝ))⌉₊ ≤ k) :
    Real.log (population T) / ((k : ℝ) * Real.log (p : ℝ)) ≤ ε := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := Real.log_pos hp'
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := (Nat.le_ceil (Real.log (population T) / (ε * Real.log (p : ℝ)))).trans
    (by exact_mod_cast hcut : (⌈Real.log (population T) / (ε * Real.log (p : ℝ))⌉₊ : ℝ) ≤ k)
  have hmul := (div_le_iff₀ (mul_pos hε hl)).mp h
  exact (div_le_iff₀ (mul_pos hk' hl)).mpr (by linarith only [hmul])

/-- The single-height Mellin score can be tested at arbitrarily large cutoffs
once the frequency dominates the logarithm of the sample size. -/
theorem cofinal_logMoment_small_iff_RH (H : ℝ → ℝ) (hpos : ∀ᶠ T in atTop, 0 < H T)
    (hcost : Tendsto (fun T => Real.log (population T) / H T) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ logMoment T (H T) < ε) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply RiemannResearch.RH.riemannHypothesis_iff_cofinal_horizontalEnergy_small.mpr
    have hline (B : ℝ) (z : ℂ) (hz : z ∈ cutoff B) : z.re = 1/2 := by
      by_contra hn
      let d := |z.re - 1/2|
      have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hn)
      obtain ⟨S,hS⟩ := eventually_atTop.mp (hpos.and (hcost.eventually_lt_const (show 0 < d/2 by positivity)))
      obtain ⟨T,hT,ht⟩ := hs (d/2) (by positivity) (max S B)
      obtain ⟨hp,hc⟩ := hS T ((le_max_left S B).trans hT)
      have hzT : z ∈ cutoff T := by
        obtain ⟨hzeta,hi,hB⟩ := mem_cutoff.mp hz
        exact mem_cutoff.mpr ⟨hzeta,hi,hB.trans ((le_max_right S B).trans hT)⟩
      have h := mark_le_logMoment_add_entropy hp hzT
      change d ≤ _ at h
      linarith
    intro ε hε B
    exact ⟨B,le_rfl,by rw [(horizontalEnergy_eq_zero_iff B).mpr (hline B)]; exact hε⟩
  · intro hRH ε hε B
    refine ⟨B,le_rfl,?_⟩
    have hm : realSum B (fun z => Real.exp (H B * (z.re - 1/2))) = (Ncount 0 B : ℝ) := by
      rw [← realSum_one B]
      apply Finset.sum_congr rfl
      intro z hz
      have hline := Zeta23.RH_implies_on_line hRH (mem_cutoff.mp hz).1
      simp [hline]
    have h : tiltedTotal B (H B) = population B := by unfold tiltedTotal population; rw [hm]
    simpa [logMoment,h,(population_pos B).ne'] using hε

/-- info: 'RiemannResearch.Analysis.ActualMellinPeak.cofinal_logMoment_small_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_logMoment_small_iff_RH

end RiemannResearch.Analysis.ActualMellinPeak
