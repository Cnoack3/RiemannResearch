/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ShiftedXiKernel
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.RH.WeilSpectralPairing
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree

/-!
# A zero-count budget from two separated real xi readings

The normalized logarithmic derivatives are exact all-sign sums of reflected
kernels. Their difference dominates a positive weight uniformly throughout the
strip. Opposite-sign occurrences each retain the same analytic order.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.RealXiPrimeCountBudget

open ActualZeroOrdinate ActualZeroHorizontalEnergy
open ShiftedXiKernel RiemannResearch.RH.WeilExplicitFormula

/-- The sign-reversing involution, typed on the finite-cutoff actual zero space. -/
def oneSubEquiv : ActualZero ≃ ActualZero := actualZeroOneSub

theorem oneSub_coe (ρ : ActualZero) : ((oneSubEquiv ρ : ActualZero) : ℂ) = 1 - (ρ : ℂ) := rfl

theorem oneSub_mult (ρ : ActualZero) : zeroMult (oneSubEquiv ρ : ℂ) = zeroMult (ρ : ℂ) :=
  zeroMult_actualZeroOneSub ρ

def weightedKernel (q : ℝ) (ρ : ActualZero) : ℝ :=
  (zeroMult (ρ : ℂ) : ℝ) *
    kernel q (((ρ : ℂ).re-1/2)^2) ((ρ : ℂ).im^2)

private theorem re_weight {q : ℝ} (hq : 1/2 ≤ q) (ρ : ActualZero) :
    ((zeroMult (ρ : ℂ) : ℂ) * wt ((q+1/2 : ℝ) : ℂ) (ρ : ℂ)).re =
      2*q*weightedKernel q ρ := by
  let d : ℝ := (ρ : ℂ).re - 1/2
  let g : ℝ := (ρ : ℂ).im
  have hm : 0 < q-d := by dsimp [d]; linarith [ρ.property.2.2]
  have hp : 0 < q+d := by dsimp [d]; linarith [ρ.property.2.1]
  have he : (wt ((q+1/2 : ℝ) : ℂ) (ρ : ℂ)).re =
      (q-d)/((q-d)^2+g^2) + (q+d)/((q+d)^2+g^2) := by
    rw [re_wt, re_one_div, re_one_div]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, reflect_re, Zeta23.reflect_im, zero_sub, neg_mul_neg]
    dsimp [d,g]
    ring
  have hc : (zeroMult (ρ : ℂ) : ℂ) = ((zeroMult (ρ : ℂ) : ℝ) : ℂ) := by norm_cast
  rw [hc, Complex.re_ofReal_mul, he, kernel_pair q d g hm hp, weightedKernel]
  dsimp [d,g]
  ring

theorem weightedKernel_summable {q : ℝ} (hq : 1/2 ≤ q) : Summable (weightedKernel q) := by
  have hq' : q ≠ 0 := by linarith
  have hxi : xi ((q+1/2 : ℝ) : ℂ) ≠ 0 := xi_ne_zero_of_one_le_re (by simpa using show 1 ≤ q+1/2 by linarith)
  let s : ℂ := ((q + 1 / 2 : ℝ) : ℂ)
  have hw : Summable (fun z : ActualZero => (zeroMult (z : ℂ) : ℂ) * wt s (z : ℂ)) :=
    summable_wt hxi
  have hs := (Complex.hasSum_re hw.hasSum).summable.mul_right (1 / (2 * q))
  refine hs.congr fun ρ => ?_
  change ((zeroMult (ρ : ℂ) : ℂ) * wt ((q + 1 / 2 : ℝ) : ℂ) (ρ : ℂ)).re *
    (1 / (2 * q)) = weightedKernel q ρ
  rw [re_weight hq]
  field_simp [hq']
  <;> ring

theorem weightedKernel_tsum {q : ℝ} (hq : 1/2 ≤ q) :
    ∑' ρ : ActualZero, weightedKernel q ρ = (logDeriv xi ((q+1/2 : ℝ) : ℂ)).re/q := by
  have hq' : q ≠ 0 := by linarith
  have hxi : xi ((q+1/2 : ℝ) : ℂ) ≠ 0 := xi_ne_zero_of_one_le_re (by simpa using show 1 ≤ q+1/2 by linarith)
  let s : ℂ := ((q + 1 / 2 : ℝ) : ℂ)
  have hw : Summable (fun z : ActualZero => (zeroMult (z : ℂ) : ℂ) * wt s (z : ℂ)) :=
    summable_wt hxi
  have hid : logDeriv xi s - logDeriv xi (reflect s) =
      ∑' z : ActualZero, (zeroMult (z : ℂ) : ℂ) * wt s (z : ℂ) :=
    logDeriv_xi_sub_reflect hxi
  have hsum := congrArg Complex.re hid
  rw [Complex.re_tsum hw, logDeriv_xi_reflect, Complex.sub_re, Complex.neg_re, Complex.conj_re] at hsum
  dsimp only [s] at hsum
  simp_rw [re_weight hq] at hsum
  rw [tsum_mul_left] at hsum
  apply (eq_div_iff hq').mpr
  linarith only [hsum]

/-- The per-zero difference between the two normalized real lines. -/
def pairCharge (q r : ℝ) (ρ : ActualZero) : ℝ := weightedKernel q ρ - weightedKernel r ρ

theorem pairCharge_eq (q r : ℝ) (ρ : ActualZero) :
    pairCharge q r ρ = (zeroMult (ρ : ℂ) : ℝ) *
      (kernel q (((ρ : ℂ).re-1/2)^2) ((ρ : ℂ).im^2) -
       kernel r (((ρ : ℂ).re-1/2)^2) ((ρ : ℂ).im^2)) := by
  unfold pairCharge weightedKernel
  ring

theorem pairCharge_summable {q r : ℝ} (hq : 1/2 ≤ q) (hr : 1/2 ≤ r) :
    Summable (pairCharge q r) := (weightedKernel_summable hq).sub (weightedKernel_summable hr)

def xiReading (q : ℝ) : ℝ := (logDeriv xi ((q+1/2 : ℝ) : ℂ)).re/q

theorem pairCharge_tsum {q r : ℝ} (hq : 1/2 ≤ q) (hr : 1/2 ≤ r) :
    (∑' ρ : ActualZero, pairCharge q r ρ) = xiReading q - xiReading r := by
  unfold pairCharge xiReading
  rw [(weightedKernel_summable hq).tsum_sub (weightedKernel_summable hr),
    weightedKernel_tsum hq, weightedKernel_tsum hr]

theorem pairCharge_lower {q r : ℝ} (hq : 1/2 ≤ q) (hgap : 1 ≤ r-q) (ρ : ActualZero) :
    (zeroMult (ρ : ℂ) : ℝ) * ((r^2-q^2) /
      (((ρ : ℂ).im^2+(q+1/2)^2)*((ρ : ℂ).im^2+(r+1/2)^2))) ≤ pairCharge q r ρ := by
  rw [pairCharge_eq]
  have hd : |(ρ : ℂ).re-1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩
  exact mul_le_mul_of_nonneg_left (pair_strip_lower hq hgap hd (sq_nonneg _)) (Nat.cast_nonneg _)

theorem pairCharge_nonneg {q r : ℝ} (hq : 1/2 ≤ q) (hgap : 1 ≤ r-q) (ρ : ActualZero) :
    0 ≤ pairCharge q r ρ := by
  have hq' : 0 ≤ q := by linarith
  have hqr : q ≤ r := by linarith
  have hp := sub_nonneg.mpr (pow_le_pow_left₀ hq' hqr 2)
  exact le_trans (by positivity) (pairCharge_lower hq hgap ρ)

theorem charge_oneSub (q r : ℝ) (ρ : ActualZero) : pairCharge q r (oneSubEquiv ρ) = pairCharge q r ρ := by
  rw [pairCharge_eq, pairCharge_eq, oneSub_mult, oneSub_coe]
  simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_sq, Complex.sub_re, Complex.one_re]
  rw [show (1 - (ρ : ℂ).re - 1/2)^2 = ((ρ : ℂ).re-1/2)^2 by ring]

private def cutoffEmbedding (T : ℝ) : ↥(cutoff T) ↪ ActualZero where
  toFun ρ := ⟨ρ.1, (mem_cutoff.mp ρ.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)

/-- The finite positive divisor sum equals the count with analytic orders, cast to the reals. -/
theorem cutoff_multiplicity_sum_real (T : ℝ) :
    (∑ i : ↥(cutoff T), (zeroMult i.1 : ℝ)) = (Zeta23.Ncount 0 T : ℝ) := by
  calc
    _ = ∑ z ∈ cutoff T, (zeroMult z : ℝ) :=
      Finset.sum_coe_sort (cutoff T) (fun z : ℂ => (zeroMult z : ℝ))
    _ = (Zeta23.Ncount 0 T : ℝ) := by rw [← Nat.cast_sum, ← count_eq_sum]

/-- Every positive occurrence and its opposite-sign partner pay the lower weight. -/
theorem positive_count_budget {q r T H : ℝ} (hq : 1/2 ≤ q) (hgap : 1 ≤ r-q)
    (hT : T ≤ H) (hH : 0 ≤ H) :
    2 * (Zeta23.Ncount 0 T : ℝ) * ((r^2-q^2) / ((H^2+(q+1/2)^2)*(H^2+(r+1/2)^2))) ≤
      xiReading q - xiReading r := by
  classical
  have hr : 1/2 ≤ r := by linarith
  have hq' : 0 < q := by linarith
  have hr' : 0 < r := by linarith
  have hqr : q ≤ r := by linarith
  have hp := sub_nonneg.mpr (pow_le_pow_left₀ hq'.le hqr 2)
  let e := cutoffEmbedding T
  let P := (Finset.univ : Finset ↥(cutoff T)).map e
  let Q : Finset ActualZero := P.map oneSubEquiv.toEmbedding
  have hpos (z : ActualZero) (hz : z ∈ P) : 0 < (z : ℂ).im := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_cutoff.mp i.2).2.1
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun z hp hq => by
    obtain ⟨w,hw,e'⟩ := Finset.mem_map.mp hq
    have hw' := hpos w hw
    have hz' := hpos z hp
    have him := congrArg (fun v : ActualZero => (v : ℂ).im) e'
    change (1 - (w : ℂ)).im = (z : ℂ).im at him
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at him
    linarith
  have hs := (pairCharge_summable hq hr).sum_le_tsum (P ∪ Q) (fun z _ => pairCharge_nonneg hq hgap z)
  rw [Finset.sum_union hdis, pairCharge_tsum hq hr] at hs
  have heq : (∑ z ∈ Q, pairCharge q r z) = ∑ z ∈ P, pairCharge q r z := by
    calc
      (∑ z ∈ Q, pairCharge q r z) = ∑ z ∈ P, pairCharge q r (oneSubEquiv z) :=
        Finset.sum_map P oneSubEquiv.toEmbedding (pairCharge q r)
      _ = _ := Finset.sum_congr rfl (fun z _ => charge_oneSub q r z)
  have hmap : (∑ z ∈ P, pairCharge q r z) = ∑ i : ↥(cutoff T), pairCharge q r (e i) :=
    Finset.sum_map Finset.univ e (pairCharge q r)
  rw [heq, hmap] at hs
  let l : ℝ := (r^2-q^2) / ((H^2+(q+1/2)^2)*(H^2+(r+1/2)^2))
  have lower (i : ↥(cutoff T)) : (zeroMult i.1 : ℝ) * l ≤ pairCharge q r (e i) := by
    obtain ⟨_,hi,ht⟩ := mem_cutoff.mp i.2
    have hi2 := pow_le_pow_left₀ hi.le (ht.trans hT) 2
    have hrad : l ≤ (r^2-q^2) / ((i.1.im^2+(q+1/2)^2)*(i.1.im^2+(r+1/2)^2)) := by
      apply div_le_div_of_nonneg_left hp (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg _)).trans (pairCharge_lower hq hgap (e i))
  have hls := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  rw [← Finset.sum_mul, cutoff_multiplicity_sum_real T] at hls
  change 2*(Zeta23.Ncount 0 T : ℝ)*l ≤ xiReading q - xiReading r
  linarith only [hs,hls]

/-- The raw cutoff is empty whenever its positive analytic count is zero. -/
theorem cutoff_empty_of_count_zero {T : ℝ} (h : Zeta23.Ncount 0 T = 0) : cutoff T = ∅ := by
  classical
  rw [count_eq_sum] at h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ρ hρ
  have hm := Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hρ
  have hp := multiplicity_pos hρ
  omega

/-- With at most one occurrence, reflection pins its real part and its order is one. -/
theorem simple_on_line_of_count_le_one {T : ℝ} (hcount : Zeta23.Ncount 0 T ≤ 1)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) : zeroMult ρ = 1 ∧ ρ.re = 1/2 := by
  classical
  have hc := hcount
  rw [count_eq_sum] at hc
  have hm := Finset.single_le_sum (f:=zeroMult) (fun _ _ => Nat.zero_le _) hρ
  have hp := multiplicity_pos hρ
  constructor
  · omega
  · by_contra hn
    have hne : reflect ρ ≠ ρ := fun h => hn (by
      have hh := congrArg Complex.re h
      rw [reflect_re] at hh
      linarith)
    have hsub : ({reflect ρ,ρ} : Finset ℂ) ⊆ cutoff T := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact reflect_mem hρ
      · exact hρ
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=zeroMult) hsub (fun _ _ _ => Nat.zero_le _)
    simp [hne] at hs
    have hr := multiplicity_pos (reflect_mem hρ)
    omega

/--
info: 'RiemannResearch.Analysis.RealXiPrimeCountBudget.positive_count_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positive_count_budget

end RiemannResearch.Analysis.RealXiPrimeCountBudget
