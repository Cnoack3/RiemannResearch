/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Data.Fintype.BigOperators
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite stride detection for the prime Airy signal

Source: The Critical Line, prime moment run criterion. Apply the project's
DiskPowerDetection.one_sided_peak to powers of the normalized pole ratios,
with each zero repeated by analytic order. The stride is arbitrary and the
number of readings is independent of the stride. The signed error stays in
the identity. No estimate uniform in the center is assumed in the witness.
-/

noncomputable section
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.DiskPowerDetection
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- Occurrences of poles in the closed test disk, including multiplicity. -/
abbrev DiskIndex (s : ℕ) :=
  Σ z : ↥(poles s (testRadius s)), Fin (order z.val)

def horizon (s : ℕ) := 8 * Fintype.card (DiskIndex s)

private theorem norm_wave_eq {s : ℕ} (z : ℂ) :
    ‖wave s (testRadius s) z‖ = testRadius s / dist z (s : ℂ) := by
  have hr : 0 ≤ testRadius s := Real.sqrt_nonneg _
  rw [wave, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    ← dist_eq_norm, dist_comm]

private theorem disk_sum (s j : ℕ) :
    (∑ i : DiskIndex s, (wave s (testRadius s) i.1.val ^ j).re) =
      ∑ z ∈ poles s (testRadius s), (order z : ℝ) * (wave s (testRadius s) z ^ j).re := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_attach (poles s (testRadius s))
    (fun z => (order z : ℝ) * (wave s (testRadius s) z ^ j).re)

/-- The exact signed pole contribution must exceed one quarter of the
maximal geometric growth at one of the first eight times the pole count
many multiples of every positive stride. -/
theorem stride_witness {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) (hg : 1 < growth s) :
    ∃ m : ℕ, 0 < m ∧ m ≤ horizon s ∧
      growth s ^ (d*m) / 4 < deficit s (testRadius s) (d*m-1) -
        error s (testRadius s) (d*m-1) := by
  let R := testRadius s
  let g := growth s
  have hp : 0 < g := zero_lt_one.trans hg
  let v (i : DiskIndex s) := wave s R i.1.val
  let w (i : DiskIndex s) := (v i / (g : ℂ)) ^ d
  have hn (i : DiskIndex s) : ‖w i‖ = (‖v i‖ / g)^d := by
    rw [show w i = (v i / (g : ℂ)) ^ d from rfl, norm_pow, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hw (i : DiskIndex s) : ‖w i‖ ≤ 1 := by
    rw [hn]
    apply pow_le_one₀ (by positivity)
    apply (div_le_one hp).mpr
    unfold v R
    rw [norm_wave_eq]
    exact Finset.le_max' (ratios s) _ (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image_of_mem (fun z => testRadius s / dist z (s : ℂ)) i.1.property)))
  have hx : growth s ∈ ratios s := Finset.max'_mem _ _
  unfold ratios at hx
  rcases Finset.mem_insert.mp hx with he | hx
  · exact False.elim (hg.ne he.symm)
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
  let i : DiskIndex s := ⟨⟨z,hz⟩,⟨0,order_pos ((mem_poles _ _ _).mp hz).1⟩⟩
  have hi : ‖w i‖ = 1 := by
    rw [hn, show ‖v i‖ = g from (norm_wave_eq z).trans he, div_self hp.ne', one_pow]
  obtain ⟨m,hm,hM,ht⟩ := one_sided_peak w hw i hi
  refine ⟨m,hm,hM,?_⟩
  rw [deficit_identity hs, add_sub_cancel_left, Nat.sub_add_cancel (Nat.mul_pos hd hm),
    ← disk_sum]
  have heq (k : DiskIndex s) : (w k ^ m).re = (v k ^ (d*m)).re / g^(d*m) := by
    unfold w
    rw [← pow_mul, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  simp only [heq, ← Finset.sum_div] at ht
  have h := (lt_div_iff₀ (pow_pos hp (d*m))).mp ht
  change g^(d*m) / 4 < ∑ k : DiskIndex s, (v k ^ (d*m)).re
  linarith only [h]

/-- A finite list of upper readings bounds the rate, with an explicit loss
depending only on the negative part of the remainder on that same list. -/
theorem growth_le_of_stride {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (herr : ∀ m : ℕ, 0 < m → m ≤ horizon s →
      -B ≤ error s (testRadius s) (d*m-1))
    (htest : ∀ m : ℕ, 0 < m → m ≤ horizon s →
      signal s (d*m) ≤ ((d*m : ℕ) : ℝ) * c) :
    Real.log (growth s) ≤ c + Real.log (4 * (1+B)) / d := by
  have hlog : 0 ≤ Real.log (4 * (1+B)) := Real.log_nonneg (by linarith)
  rcases (growth_ge_one s).eq_or_lt with hg|hg
  · rw [← hg,Real.log_one]
    positivity
  obtain ⟨m,hm,hM,hw⟩ := stride_witness hs hd hg
  have ht := htest m hm hM
  rw [signal,if_neg (Nat.mul_pos hd hm).ne'] at ht
  let y := max (deficit s (testRadius s) (d*m-1)) 0
  have hy : 0 ≤ y := le_max_right _ _
  have hp : 0 < growth s := zero_lt_one.trans hg
  have hu : growth s ^ (d*m) ≤ 4 * (1+B) * (1+y) := by
    have he := herr m hm hM
    have hl : deficit s (testRadius s) (d*m-1) ≤ y := le_max_left _ _
    nlinarith only [hw,he,hl,mul_nonneg hB hy]
  have hh := Real.log_le_log (pow_pos hp _) hu
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hh
  change Real.log (1+y) ≤ ((d*m : ℕ) : ℝ) * c at ht
  have hdm : (d : ℝ) ≤ ((d*m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right d hm)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← sub_le_iff_le_add', le_div_iff₀ hd']
  by_cases h : Real.log (growth s) ≤ c
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd'.le).trans hlog
  · linarith only [ht,hh,mul_le_mul_of_nonneg_right hdm (sub_nonneg.mpr (lt_of_not_ge h |>.le))]

#print axioms stride_witness
#print axioms growth_le_of_stride

open Filter
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff

/-- The Critical Line, "A prime lower bound at shorter orders": normalized
finite prime sum at order j ≥ 1, with exactly the repository cutoff. -/
def strideMass (s j : ℕ) : ℝ :=
  ((s : ℝ)-1)^j * ∑ p ∈ (Finset.range (ratioCutoff s (j-1)+1)).filter Nat.Prime,
    (Real.log (p:ℝ)^j / ((j-1).factorial:ℝ))/(p:ℝ)^s

/-- Exact signed normalization before taking any estimate. -/
theorem strideMass_identity {s : ℕ} (hs : 3 ≤ s) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    1 - strideMass s (k+1) =
      deficit s R k * (((s : ℝ)-1)/R)^(k+1) := by
  have hs' : (0:ℝ) < (s : ℝ)-1 := by
    have : (3:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  rw [strideMass, Nat.add_sub_cancel, deficit, pureCoefficient_eq_prime_logs, mul_assoc,
    ← mul_pow, show R * (((s:ℝ)-1)/R) = (s:ℝ)-1 by field_simp, sub_mul, one_div, inv_mul_cancel₀ (by positivity)]
  rw [mul_comm]

private theorem empty_radius (s : ℕ) :
    ∃ R : ℝ, (s:ℝ)-1 < R ∧ R < (s:ℝ)-1/2 ∧ poles s R = ∅ := by
  classical
  let t := (s:ℝ)-1/2
  let S := insert t ((poles s t).image (fun z => dist z (s:ℂ)))
  have ht : t ∈ S := Finset.mem_insert_self _ _
  have hS : S.Nonempty := ⟨t, ht⟩
  have hl : (s:ℝ)-1 < S.min' hS := by
    rcases Finset.mem_insert.mp (S.min'_mem hS) with he | he
    · rw [he]
      unfold t
      linarith
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp he
    rw [← he, dist_comm, dist_eq_norm]
    have h := (le_abs_self ((s:ℂ)-z).re).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.natCast_re] at h
    linarith [((mem_poles _ _ _).mp hz).1.2.2]
  obtain ⟨R,hR,hu⟩ := exists_between hl
  have hr := hu.trans_le (Finset.min'_le S t ht)
  refine ⟨R,hR,hr,Finset.eq_empty_of_forall_notMem ?_⟩
  intro z hz
  obtain ⟨hz,hd⟩ := (mem_poles _ _ _).mp hz
  have hm := (mem_poles s t z).mpr ⟨hz,hd.trans hr.le⟩
  have hin : dist z (s:ℂ) ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun w => dist w (s:ℂ)) hm)
  exact (not_lt_of_ge (Finset.min'_le S _ hin)) (hd.trans_lt hu)

/-- Two-sided geometric error at each fixed center, without any strip hypothesis. -/
theorem strideMass_geometric {s : ℕ} (hs : 3 ≤ s) :
    ∃ D q : ℝ, 1 ≤ D ∧ 0 < q ∧ q < 1 ∧ ∀ j : ℕ, 0 < j →
      |1 - strideMass s j| ≤ D * q^j := by
  obtain ⟨R,hl,hu,he⟩ := empty_radius s
  have hs' : (0:ℝ) < (s:ℝ)-1 := by
    have : (3:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hR := hs'.trans hl
  obtain ⟨C,hC⟩ := error_bound hs hR hu
  have hq := div_pos hs' hR
  refine ⟨max 1 C, _, le_max_left _ _, hq, (div_lt_one hR).mpr hl, ?_⟩
  rintro (_|k) hj
  · omega
  rw [strideMass_identity hs hR, deficit_identity hs, he, Finset.sum_empty, add_zero,
    abs_mul, abs_of_pos (pow_pos hq _)]
  exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_right _ _)) (by positivity)

/-- Once the stride is large enough for this center and tolerance, all
positive multiples work simultaneously. No uniform stride bound is claimed. -/
theorem eventually_strideMass {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ r : ℕ, 0 < r → |1 - strideMass s (h*r)| ≤ ε^r := by
  obtain ⟨D,q,hD,hq,hq',ha⟩ := strideMass_geometric hs
  have hd : 0 < D := zero_lt_one.trans_le hD
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  filter_upwards [eventually_gt_atTop 0, hlim.eventually
    (gt_mem_nhds (div_pos hε hd))] with h hh hsmall
  intro r hr
  have hb : D * q^h ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hd).mp hsmall).le
  refine (ha _ (Nat.mul_pos hh hr)).trans ?_
  rw [pow_mul]
  calc
    _ ≤ D^r * (q^h)^r := mul_le_mul_of_nonneg_right
      (le_self_pow₀ hD hr.ne') (by positivity)
    _ = (D * q^h)^r := (mul_pow _ _ _).symm
    _ ≤ ε^r := pow_le_pow_left₀ (by positivity) hb _

#print axioms strideMass_identity
#print axioms strideMass_geometric
#print axioms eventually_strideMass

/-- A one-sided bound at all sufficiently late multiples cannot hide
a pole in the open test disk. The upper tolerance must dominate the
largest normalized pole modulus to the power of the stride. -/
theorem strideMass_obstruction {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h)
    (hg : 1 < growth s) {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ᶠ r : ℕ in atTop, 1 - strideMass s (h*r) ≤ ε^r) :
    (growth s * (((s:ℝ)-1)/testRadius s))^h ≤ ε := by
  have hs' : 3 ≤ (s:ℝ) := by exact_mod_cast hs
  have hx : 0 < (s:ℝ)^2 - s := by nlinarith
  have hR : 0 < testRadius s := Real.sqrt_pos.mpr hx
  have hlt : testRadius s < (s:ℝ)-1/2 :=
    (Real.sqrt_lt hx.le (by linarith)).mpr (by nlinarith)
  obtain ⟨B,hB⟩ := error_bound hs hR hlt
  let q := ((s:ℝ)-1)/testRadius s
  have hq : 0 < q := div_pos (by linarith) hR
  have hp : 0 < growth s := zero_lt_one.trans hg
  by_contra! hn
  have hv : 0 < (growth s * q)^h := pow_pos (mul_pos hp hq) _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he hv.le)
    ((div_lt_one hv).mpr hn)
  have hsmall : ∀ᶠ r : ℕ in atTop, ε^r < (growth s * q)^(h*r)/8 := by
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with r hr
    change (ε / (growth s * q)^h)^r < 1/8 at hr
    rw [div_pow] at hr
    rw [pow_mul]
    have ha := (div_lt_iff₀ (pow_pos hv r)).mp hr
    linarith only [ha]
  have hbig : ∀ᶠ r : ℕ in atTop, 8*B < growth s ^ (h*r) := by
    have hz := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hg hh.ne')
    simpa only [pow_mul] using hz.eventually (eventually_gt_atTop (8*B))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (((hu.and hsmall).and hbig).and
    (eventually_gt_atTop 0))
  obtain ⟨m,hm,_,hw⟩ := stride_witness hs (Nat.mul_pos hh (hn n le_rfl).2) hg
  rw [Nat.mul_assoc] at hw
  obtain ⟨⟨⟨hu',hsml⟩,hbg⟩,hr⟩ := hn (n*m) (Nat.le_mul_of_pos_right n hm)
  have hl := (abs_le.mp (hB (h*(n*m)-1))).1
  have hpeak : growth s ^ (h*(n*m)) / 8 < deficit s (testRadius s) (h*(n*m)-1) := by
    linarith only [hw,hl,hbg]
  have hi := strideMass_identity hs hR (h*(n*m)-1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hh hr)] at hi
  rw [hi] at hu'
  rw [mul_pow] at hsml
  have hfinal := mul_lt_mul_of_pos_right hpeak (pow_pos hq (h*(n*m)))
  change deficit s (testRadius s) (h*(n*m)-1) * q^(h*(n*m)) ≤ _ at hu'
  linarith only [hfinal,hu',hsml]

#print axioms strideMass_obstruction

end RiemannResearch.RH.Burnol.PrimeAiryGrid
