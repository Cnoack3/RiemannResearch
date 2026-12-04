import RiemannResearch.RH.ParetoCRTGramTransfer
import RiemannResearch.Analysis.FinitePeriodicCancellation
import RiemannResearch.Analysis.ReciprocalEnergyFromPrefix

/-!
# Centered residue-product cancellation

The centered product has exact mean given by the gcd covariance over its lcm
period. Complete periods cancel, so Abel summation gives a two-denominator
bound for the signed Pareto tail. The incomplete-period remainder is retained
explicitly in the prefix theorem.

This is the quadratic tail estimate needed to replace the crude endpoint
envelope in finite reflected-head certificates. It is unconditional and does
not assert the remaining cofinal reflected inequalities.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

private theorem sum_fin_positive_eq_range (Q : ℕ) (f : ℕ → ℝ) :
    (∑ r : Fin Q, f (r.val + 1)) =
      ∑ i ∈ Finset.range Q, f (1 + i) := by
  classical
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_range.mpr r.isLt
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro i hi
    refine ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
  · intro r hr
    simp [Nat.add_comm]

/-- The exact uniform covariance of two centered residue counters. -/
def centeredResidueCovariance (d e : ℕ) : ℝ :=
  ((Nat.gcd d e : ℝ) ^ 2 - 1) / 12

/-- Product of centered residue counters after subtracting its exact period
mean. -/
def centeredResidueProductDefect (d e k : ℕ) : ℝ :=
  centeredResidue d k * centeredResidue e k -
    centeredResidueCovariance d e

theorem centeredResidueProductDefect_period
    (d e k : ℕ) :
    centeredResidueProductDefect d e (k + Nat.lcm d e) =
      centeredResidueProductDefect d e k := by
  unfold centeredResidueProductDefect
  rw [centeredResidue_period_of_dvd (Nat.dvd_lcm_left d e) k,
    centeredResidue_period_of_dvd (Nat.dvd_lcm_right d e) k]

/-- The gcd covariance is the exact mean: the centered product defect has zero
sum on every complete lcm period. -/
theorem centeredResidueProductDefect_period_sum_zero
    (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑ i ∈ Finset.range (Nat.lcm d e),
      centeredResidueProductDefect d e i) = 0 := by
  let Q := Nat.lcm d e
  have hQ : 0 < Q := Nat.lcm_pos hd he
  have hcov := centeredResidue_uniform_covariance_positive
    d e Q hd he hQ (Nat.dvd_lcm_left d e) (Nat.dvd_lcm_right d e)
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  have hprod :
      (∑ r : Fin Q,
        centeredResidue d (r.val + 1) * centeredResidue e (r.val + 1)) =
        (Q : ℝ) * centeredResidueCovariance d e := by
    calc
      _ = (Q : ℝ) *
          ((1 / (Q : ℝ)) *
            (∑ r : Fin Q,
              centeredResidue d (r.val + 1) *
                centeredResidue e (r.val + 1))) := by
          field_simp
      _ = (Q : ℝ) * centeredResidueCovariance d e := by
          rw [hcov]
          rfl
  have hfin :
      (∑ r : Fin Q, centeredResidueProductDefect d e (r.val + 1)) = 0 := by
    simp only [centeredResidueProductDefect, Finset.sum_sub_distrib, hprod,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hshift :=
    RiemannResearch.Analysis.FinitePeriodicCancellation.period_sum_shift
      Q (centeredResidueProductDefect d e)
      (centeredResidueProductDefect_period d e) 1
  have hpos :
      (∑ i ∈ Finset.range Q,
        centeredResidueProductDefect d e (1 + i)) = 0 := by
    rw [← sum_fin_positive_eq_range]
    exact hfin
  rw [← hshift]
  exact hpos

/-- A fully explicit amplitude for the incomplete-period remainder. -/
def centeredResidueProductDefectEnvelope (d e : ℕ) : ℝ :=
  (d : ℝ) * (e : ℝ) + |centeredResidueCovariance d e|

theorem centeredResidueProductDefect_abs_le
    (d e k : ℕ) (hd : 0 < d) (he : 0 < e) :
    |centeredResidueProductDefect d e k| ≤
      centeredResidueProductDefectEnvelope d e := by
  unfold centeredResidueProductDefect centeredResidueProductDefectEnvelope
  calc
    _ ≤ |centeredResidue d k * centeredResidue e k| +
        |centeredResidueCovariance d e| := abs_sub _ _
    _ ≤ (d : ℝ) * (e : ℝ) + |centeredResidueCovariance d e| := by
      gcongr
      rw [abs_mul]
      exact mul_le_mul (centeredResidue_abs_le d k hd)
        (centeredResidue_abs_le e k he) (abs_nonneg _) (by positivity)

/-- Every shifted prefix is only an incomplete-period remainder. -/
theorem centeredResidueProductDefect_prefix_abs_le
    (d e K L : ℕ) (hd : 0 < d) (he : 0 < e) :
    |∑ i ∈ Finset.range L,
      centeredResidueProductDefect d e (K + i)| ≤
      (Nat.lcm d e : ℝ) * centeredResidueProductDefectEnvelope d e := by
  let Q := Nat.lcm d e
  let M := centeredResidueProductDefectEnvelope d e
  have hQ : 0 < Q := Nat.lcm_pos hd he
  have hperiod : ∀ n,
      centeredResidueProductDefect d e (n + Q) =
        centeredResidueProductDefect d e n := by
    intro n
    exact centeredResidueProductDefect_period d e n
  have hzero :
      (∑ i ∈ Finset.range Q, centeredResidueProductDefect d e i) = 0 := by
    exact centeredResidueProductDefect_period_sum_zero d e hd he
  have hM : ∀ n, |centeredResidueProductDefect d e n| ≤ M := by
    intro n
    exact centeredResidueProductDefect_abs_le d e n hd he
  have hdecomp : (L / Q) * Q + L % Q = L := by
    simpa [Nat.mul_comm] using Nat.div_add_mod L Q
  have hbound :=
    RiemannResearch.Analysis.FinitePeriodicCancellation.centered_interval_bound
      Q (centeredResidueProductDefect d e) hperiod hzero M hM
      K (L / Q) (L % Q)
  rw [hdecomp] at hbound
  have hrNat : L % Q ≤ Q := (Nat.mod_lt L hQ).le
  have hr : ((L % Q : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hrNat
  have hM0 : 0 ≤ M := by
    dsimp [M, centeredResidueProductDefectEnvelope]
    positivity
  exact hbound.trans (mul_le_mul_of_nonneg_right hr hM0)

/-- Signed Pareto tail for a centered residue product. The periodic
fluctuation has a two-denominator bound, rather than the one-denominator
absolute-amplitude bound. -/
theorem centeredResidueProductDefect_pareto_tail_abs_le
    (d e H : ℕ) (hd : 0 < d) (he : 0 < e) :
    |∑' i : ℕ, positiveWeight (i + (H + 1)) *
      centeredResidueProductDefect d e (i + (H + 1))| ≤
      ((Nat.lcm d e : ℝ) * centeredResidueProductDefectEnvelope d e) /
        (((H : ℝ) + 1) * ((H : ℝ) + 2)) := by
  let M : ℝ := centeredResidueProductDefectEnvelope d e
  let B : ℝ := (Nat.lcm d e : ℝ) * M
  let a : ℕ → ℝ := fun i =>
    centeredResidueProductDefect d e (i + (H + 1))
  have hp (L : ℕ) : |∑ i ∈ Finset.range L, a i| ≤ B := by
    simpa only [a, B, M, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      centeredResidueProductDefect_prefix_abs_le d e (H + 1) L hd he
  have ha (i : ℕ) : |a i| ≤ M := by
    exact centeredResidueProductDefect_abs_le d e _ hd he
  let f : ℕ → ℝ := fun i =>
    a i / (((H : ℝ) + i + 1) * ((H : ℝ) + i + 2))
  have hid (i : ℕ) : f i = positiveWeight (i + (H + 1)) * a i := by
    dsimp [f, positiveWeight]
    push_cast
    ring
  have hw := (summable_nat_add_iff (H + 1)).mpr positiveWeight_summable
  have hf : Summable f := (hw.mul_right M).of_norm_bounded (fun i => by
    rw [hid, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (positiveWeight_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ha i) (positiveWeight_nonneg _))
  have ht := RiemannResearch.Analysis.reciprocal_tsum_abs_le_of_abs_prefix
    a H B (Nat.cast_nonneg H) hp hf
  change |∑' i : ℕ, f i| ≤ _ at ht
  simp_rw [hid] at ht
  exact ht

end RiemannResearch.RH.Pareto
