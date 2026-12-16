/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Data.Fintype.BigOperators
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

end RiemannResearch.RH.Burnol.PrimeAiryGrid
