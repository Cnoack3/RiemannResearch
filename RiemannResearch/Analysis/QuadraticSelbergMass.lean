/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.QuadraticSelbergHarmonicTail
import RiemannResearch.Analysis.QuadraticSelbergRealPeak
import RiemannResearch.Analysis.QuadraticSelbergReciprocal
import RiemannResearch.Analysis.QuadraticSelbergMultiplicity
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Bounding the full mass of the localized spectrum

Work first on an arbitrary finite set of zeros and an arbitrary finite
prefix of the digamma expansion. This permits reversing the order of
summation without any hypotheses about uniformity in the ordinate.
Exclude the two known simple occurrences at the first absolute height
before charging the other zeros. The first sixteen digamma terms use
the remaining reciprocal budget. The tail keeps the archimedean offset
at even arguments and is summed by a shifted harmonic inequality.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology

private def rwgt (ρ : NontrivialZero) : ℝ :=
  (zeroMult ρ.val : ℝ) / (1/4 + ρ.val.im ^ 2)

private def localCost (ρ : NontrivialZero) (n : ℕ) : ℝ :=
  ρ.val.im ^ 2 / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2 + ρ.val.im ^ 2))

private theorem rwgt_nn (ρ : NontrivialZero) : 0 ≤ rwgt ρ := by
  unfold rwgt
  positivity

private theorem mass_one (ρ : NontrivialZero) :
    charge ρ ≤ 6 * rwgt ρ * ((zeroMult ρ.val : ℝ) - 1) := by
  have hm : (1 : ℝ) ≤ (zeroMult ρ.val : ℝ) := by
    exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : 3 - 2 * Real.sqrt 2 * Real.cos (ρ.val.im * Real.log 2) ≤ 6 := by
    linarith only [hs, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ρ.val.im * Real.log 2))
      (show 0 ≤ 2 * Real.sqrt 2 by positivity)]
  unfold charge multiplier rwgt
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb
    (by positivity : 0 ≤ 1 / 4 + ρ.val.im ^ 2))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm))).trans_eq ?_
  ring

private theorem width_control (rh : RiemannHypothesis)
    (S : Finset NontrivialZero) (n : ℕ) (hn : 16 ≤ n) :
    ∑ ρ ∈ S, rwgt ρ * localCost ρ n ≤
      3 / 11 * (((_root_.harmonic n : ℝ) - 8 / 5) / (((n : ℝ) + 1)^2)) := by
  let b := (n : ℝ) + 1
  let a := 2 * b - 1 / 2
  have hb : 3 ≤ b := by
    unfold b
    linarith [show (16 : ℝ) ≤ n by exact_mod_cast hn]
  have ha : 1 / 2 < a := by unfold a; linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hs := PrimeMultiplicity.prime_sum rh ha 0
  have hsum := hs.summable.sum_le_tsum S (fun ρ _ =>
    mul_nonneg (Nat.cast_nonneg _) (PrimeMultiplicity.kernel_nonneg _ _))
  rw [hs.tsum_eq] at hsum
  have hp' : PrimeMultiplicity.prime a 0 ≤ a * ((_root_.harmonic n : ℝ) - 8 / 5) / 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, b, a] using
      prime_real_shifted (n+1) (by omega)
  have hnn := shifted_harmonic_nonneg n hn
  refine le_trans (b := PrimeMultiplicity.prime a 0 / (a^2 * b)) ?_ ?_
  · refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun ρ _ => ?_).trans hsum
    let t := ρ.val.im
    have hm : rwgt ρ * t^2 ≤ (zeroMult ρ.val : ℝ) := by
      unfold rwgt
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      unfold t
      nlinarith only [Nat.cast_nonneg (α := ℝ) (zeroMult ρ.val)]
    have hden : a^2 + t^2 ≤ 4 * b^2 + t^2 := by
      unfold a
      nlinarith
    rw [PrimeMultiplicity.kernel, zero_sub, neg_sq]
    change rwgt ρ * (t^2 / (b * (4 * b^2 + t^2))) * (a^2 * b) ≤
      (zeroMult ρ.val : ℝ) * (a^2 / (a^2 + t^2))
    calc
      _ = rwgt ρ * t^2 * (a^2 / (4 * b^2 + t^2)) := by field_simp
      _ ≤ _ := mul_le_mul hm
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
        (by positivity) (Nat.cast_nonneg _)
  · refine (div_le_div_of_nonneg_right hp' (by positivity : 0 ≤ a^2 * b)).trans ?_
    change _ ≤ 3 / 11 * (((_root_.harmonic n : ℝ) - 8 / 5) / b^2)
    have hba : 11 * b ≤ 6 * a := by unfold a; linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hba hnn]

private theorem cost_head (S : Finset NontrivialZero) (n : ℕ) :
    ∑ ρ ∈ S, rwgt ρ * localCost ρ n ≤ (∑ ρ ∈ S, rwgt ρ) / ((n : ℝ) + 1) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rw [div_eq_mul_one_div (rwgt ρ)]
  apply mul_le_mul_of_nonneg_left _ (rwgt_nn ρ)
  unfold localCost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2) by positivity]

private theorem prefix_bound (rh : RiemannHypothesis) {K : ℕ} (hK : 16 ≤ K)
    (S : Finset NontrivialZero) (N : ℕ) :
    ∑ ρ ∈ S, rwgt ρ * (∑ n ∈ Finset.range (K + N), localCost ρ n) ≤
      (_root_.harmonic K : ℝ) * (∑ ρ ∈ S, rwgt ρ) +
        3 / 11 * (((_root_.harmonic K : ℝ) - 3 / 5) / K) := by
  let D := ∑ ρ ∈ S, rwgt ρ
  let f (n : ℕ) := ∑ ρ ∈ S, rwgt ρ * localCost ρ n
  have hhead : ∑ n ∈ Finset.range K, f n ≤ (_root_.harmonic K : ℝ) * D := by
    refine (Finset.sum_le_sum (s := Finset.range K) fun n _ => cost_head S n).trans ?_
    change (∑ n ∈ Finset.range K, D / ((n : ℝ) + 1)) ≤ _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum, mul_comm D]
    have he : (∑ n ∈ Finset.range K, ((n : ℝ) + 1)⁻¹) = (_root_.harmonic K : ℝ) := by
      unfold _root_.harmonic
      push_cast
      rfl
    rw [he]
  have htail : ∑ n ∈ Finset.range N, f (K + n) ≤
      3 / 11 * (((_root_.harmonic K : ℝ) - 3 / 5) / K) := by
    refine (Finset.sum_le_sum (s := Finset.range N) fun n _ =>
      width_control rh S (K + n) (by omega)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shifted_tail_from hK N) (by norm_num)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_range_add]
  exact add_le_add (by rw [← Finset.mul_sum]; exact hhead) htail

/-- The reciprocal weight of the chosen finite set is kept explicit.
The splitting index may be chosen in response to its height. -/
theorem finite_charge_bound (rh : RiemannHypothesis) {K : ℕ} (hK : 16 ≤ K)
    (S : Finset NontrivialZero) :
    ∑ ρ ∈ S, charge ρ ≤ 6 * ((3 / 4 * (_root_.harmonic K : ℝ) - 13 / 10) *
      (∑ ρ ∈ S, (zeroMult ρ.val : ℝ) / (1 / 4 + ρ.val.im ^ 2)) +
      9 / 44 * (((_root_.harmonic K : ℝ) - 3 / 5) / K)) := by
  change _ ≤ 6 * ((3 / 4 * (_root_.harmonic K : ℝ) - 13 / 10) *
    (∑ ρ ∈ S, rwgt ρ) + 9 / 44 * (((_root_.harmonic K : ℝ) - 3 / 5) / K))
  have hm : ∀ ρ : NontrivialZero, ∃ s : ℝ, HasSum (localCost ρ) s ∧
      (zeroMult ρ.val : ℝ) - 1 ≤ -(13 / 10) + 3 / 4 * s := multiplicity_sharp rh
  choose s hs hle using hm
  have ht : Tendsto (fun N : ℕ =>
      ∑ ρ ∈ S, rwgt ρ * (∑ n ∈ Finset.range (K + N), localCost ρ n)) atTop
      (𝓝 (∑ ρ ∈ S, rwgt ρ * s ρ)) :=
    tendsto_finsetSum S fun ρ _ => by
      have h := ((hs ρ).tendsto_sum_nat.comp (tendsto_add_atTop_nat K)).const_mul (rwgt ρ)
      simpa only [Function.comp_def, add_comm K] using h
  have hc := le_of_tendsto ht (Eventually.of_forall (prefix_bound rh hK S))
  have hi (ρ : NontrivialZero) : charge ρ ≤ 6 * (-(13 / 10) * rwgt ρ + 3 / 4 * (rwgt ρ * s ρ)) := by
    refine (mass_one ρ).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hle ρ) (rwgt_nn ρ)]
  refine (Finset.sum_le_sum fun ρ _ => hi ρ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [hc]

private theorem finite_sixteen (rh : RiemannHypothesis) (S : Finset NontrivialZero) :
    ∑ ρ ∈ S, charge ρ ≤ 6 * (5 / 4 * (∑ ρ ∈ S, rwgt ρ) + 63 / 1760) := by
  refine (finite_charge_bound rh (K := 16) le_rfl S).trans ?_
  change 6 * ((3 / 4 * (_root_.harmonic 16 : ℝ) - 13 / 10) *
    (∑ ρ ∈ S, rwgt ρ) + 9 / 44 * (((_root_.harmonic 16 : ℝ) - 3 / 5) / ((16 : ℕ) : ℝ))) ≤ _
  rw [Nat.cast_ofNat]
  have hn := Finset.sum_nonneg (s := S) (fun ρ _ => rwgt_nn ρ)
  linarith only [mul_le_mul_of_nonneg_right harmonic_sixteen.2 hn, harmonic_sixteen.2]

private theorem remaining_mass {D : ℝ} (hD : HasSum rwgt D) (S : Finset NontrivialZero)
    (hS : ∀ z ∈ S, zeroMult z.val ≠ 1) :
    (∑ z ∈ S, rwgt z) + 8 / 901 ≤ D := by
  classical
  obtain ⟨r, hr, hpos, hhi, _, hm⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have hz := (ActualZeroOrdinate.mem_cutoff.mp
    (show r ∈ ActualZeroOrdinate.cutoff 15 by simp [hr])).1
  let ρ : NontrivialZero := ⟨r, hz⟩
  let σ := CompanionEndpoint.bar ρ
  have hm' : zeroMult ρ.val = 1 := hm
  have hs : zeroMult σ.val = 1 := (CompanionEndpoint.bar_mult ρ).trans hm'
  have hσ : σ ∉ S := fun h => hS _ h hs
  have hne : ρ ≠ σ := by
    intro he
    have he' : r.im = -r.im := (congrArg (fun z : NontrivialZero => z.val.im) he).trans
      (CompanionEndpoint.bar_im ρ)
    linarith only [he', hpos]
  have hρ : ρ ∉ insert σ S := fun h =>
    hS ρ ((Finset.mem_insert.mp h).resolve_left hne) hm'
  have hb := hD.summable.sum_le_tsum (insert ρ (insert σ S)) (fun z _ => rwgt_nn z)
  rw [hD.tsum_eq, Finset.sum_insert hρ, Finset.sum_insert hσ] at hb
  have heq : rwgt σ = rwgt ρ := by
    unfold rwgt σ
    rw [CompanionEndpoint.bar_im, CompanionEndpoint.bar_mult, neg_sq]
  have hw : 4 / 901 ≤ rwgt ρ := by
    rw [rwgt, hm', Nat.cast_one, le_div_iff₀ (by positivity)]
    change 4 / 901 * (1 / 4 + r.im ^ 2) ≤ 1
    nlinarith only [hhi, hpos]
  linarith only [heq, hw, hb]

/-- The first pair is simple and therefore does not use any of the
quadratic excess budget. This estimate counts all other multiplicities
with both signs and does not depend on a height cutoff. -/
theorem totalCharge_lt_half (rh : RiemannHypothesis) : totalCharge < 1 / 2 := by
  classical
  obtain ⟨D, hd, hD⟩ := reciprocal_bound rh
  refine lt_of_le_of_lt (b := 6 * (5 / 4 * (D - 8 / 901) + 63 / 1760)) ?_
    (by linarith only [hd])
  apply le_of_tendsto summable_charge.hasSum
  filter_upwards [] with S
  let A := S.filter (fun ρ => zeroMult ρ.val ≠ 1)
  have hh : ∑ ρ ∈ A, charge ρ = ∑ ρ ∈ S, charge ρ := by
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hm : zeroMult ρ.val = 1
    · simp [hm, charge]
    · simp [hm]
  have hmass := remaining_mass hD A (fun _ h => (Finset.mem_filter.mp h).2)
  rw [← hh]
  exact (finite_sixteen rh A).trans (by linarith only [hmass])

theorem totalCharge_lt (rh : RiemannHypothesis) : totalCharge < 11 / 5 :=
  (totalCharge_lt_half rh).trans (by norm_num)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.finite_charge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_charge_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.totalCharge_lt_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalCharge_lt_half

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.totalCharge_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalCharge_lt

end RiemannResearch.Analysis.QuadraticSelbergWindow
