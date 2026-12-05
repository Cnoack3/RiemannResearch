/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedGapPolynomial
import RiemannResearch.Analysis.SixLineGapPrimeBound
import RiemannResearch.Analysis.SixLineGapArchimedean
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam

/-! # Every open eight-unit window with midpoint at least eighteen contains a zeta zero

The real parts of the completed logarithmic derivative on the lines with real
parts 3, 5, 7, 9, 11 and 13 give one signed detector. Away from the window each
reflected pair of zeros contributes a nonpositive value. The archimedean and
Euler estimates make the total strictly positive. The zero identity used here
is `Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum`. All reflected zeros carry
their actual analytic multiplicity. The first-ordinate bracket
then supplies the lower endpoint needed for every actual consecutive gap. -/

noncomputable section
open Zeta23 Zeta23.XiPrime
namespace RiemannResearch.Analysis.SixLineGap

def kernel (s : ℕ) (b y : ℝ) := ((s:ℝ)-b) / (((s:ℝ)-b)^2 + y^2)

private def mass (s : ℕ) (t : ℝ) (ρ : zetaZeroConfig.carrier) :=
  (zeroMult (ρ:ℂ) : ℝ) * kernel s (ρ:ℂ).re (t-(ρ:ℂ).im)

private theorem mass_hasSum (t : ℝ) {s : ℕ} (hs : 3 ≤ s) :
    HasSum (mass s t) (logDeriv xi (line s t)).re := by
  have hre : 1 ≤ (line s t).re := by rw [line_re]; exact_mod_cast (by omega : 1 ≤ s)
  have hx := ZeroFree.xi_ne_zero_of_one_le_re hre
  rw [ZeroFree.re_logDeriv_xi_eq_tsum hx]
  convert (ZeroFree.summable_re_one_div hx).hasSum using 1
  funext ρ
  simp [mass,kernel,Complex.normSq_apply, sq]

private theorem pair_hasSum (t : ℝ) {s : ℕ} (hs : 3 ≤ s) :
    HasSum (fun ρ : zetaZeroConfig.carrier =>
      (zeroMult (ρ:ℂ) : ℝ) *
      (kernel s (ρ:ℂ).re (t-(ρ:ℂ).im) + kernel s (1-(ρ:ℂ).re) (t-(ρ:ℂ).im)))
      (2*(logDeriv xi (line s t)).re) := by
  have h := mass_hasSum t hs
  have h' : HasSum (mass s t ∘ ZeroFree.reflectEquiv) (logDeriv xi (line s t)).re :=
    ZeroFree.reflectEquiv.hasSum_iff.mpr h
  convert h.add h' using 1
  · funext ρ
    have hm : zeroMult (reflect (ρ:ℂ)) = zeroMult (ρ:ℂ) := zetaZeroConfig.mult_reflect ρ ρ.2
    simp only [Function.comp_apply, ZeroFree.reflectEquiv, Equiv.coe_fn_mk, mass,
      Zeta23.reflect_im, Zeta23.reflect_re, hm, mul_add]
  · ring

/-- The detector is the signed sum over the genuine zeta zeros with analytic multiplicity. -/
theorem reading_hasSum (t : ℝ) :
    HasSum (fun ρ : zetaZeroConfig.carrier => (zeroMult (ρ:ℂ):ℝ) *
      six (fun s => kernel s (ρ:ℂ).re (t-(ρ:ℂ).im) +
        kernel s (1-(ρ:ℂ).re) (t-(ρ:ℂ).im)))
    (2*six (fun s => (logDeriv xi (line s t)).re)) := by
  have H := six_hasSum (fun s hs => pair_hasSum t hs)
  convert H using 1
  · funext ρ; dsimp [six]; ring
  · dsimp [six]; ring

theorem reading_eq_parts (t : ℝ) : six (fun s => (logDeriv xi (line s t)).re) =
    six (fun s => (Lfn (line s t)).re) + six (fun s => (logDeriv riemannZeta (line s t)).re) := by
  have he (s : ℕ) (hs : 3 ≤ s) : (logDeriv xi (line s t)).re =
      (Lfn (line s t)).re + (logDeriv riemannZeta (line s t)).re := by
    have hr : 1 < (line s t).re := by rw [line_re]; exact_mod_cast (by omega : 1 < s)
    have hne : line s t ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
    rw [logDeriv_xi_eq (by linarith) hne (riemannZeta_ne_zero_of_one_le_re hr.le),Complex.add_re]
  dsimp only [six]
  rw [he 3 (by decide),he 5 (by decide),he 7 (by decide),he 9 (by decide),
    he 11 (by decide),he 13 (by decide)]
  ring

private theorem reading_pos (t : ℝ) (ht : 18 ≤ t) :
    0 < six (fun s => (logDeriv xi (line s t)).re) := by
  rw [reading_eq_parts]
  linarith only [signed_arch_gt t ht, signed_euler_bound t]

/-- Unconditional presence of an actual nontrivial zero within four units of every t ≥ 18. -/
theorem exists_zero_within_four (t : ℝ) (ht : 18 ≤ t) :
    ∃ ρ : ℂ, IsNontrivialZero ρ ∧ |t-ρ.im| < 4 := by
  by_contra! h
  have hp : 0 < 2*six (fun s => (logDeriv xi (line s t)).re) := mul_pos (by norm_num) (reading_pos t ht)
  rw [←(reading_hasSum t).tsum_eq] at hp
  apply (not_le_of_gt hp)
  apply tsum_nonpos
  intro ρ
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hd := h (ρ:ℂ) ρ.2
  have hz : 16 ≤ (t-(ρ:ℂ).im)^2 := by
    have hh := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 4) hd
    nlinarith only [hh,sq_abs (t-(ρ:ℂ).im)]
  exact ReflectedGapPolynomial.six_reflected_nonpos ρ.2.2.1.le ρ.2.2.2.le hz

open ActualZeroOrdinate

/-- Every interior consecutive gap, with every analytic copy retained, is strictly below eight. -/
theorem cutoffGap_lt_eight (T : ℝ) {j : ℕ} (hj : j+1 < Zeta23.Ncount 0 T) : cutoffGap T j < 8 := by
  let a := cutoffOrdinate T j
  have hj0 : j < Zeta23.Ncount 0 T := by omega
  have ha0 : 14 < a := by
    obtain ⟨c,hc⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem hj0)
    have hm := (mem_cutoff.mp c.1.property)
    change c.1.1.im = a at hc
    by_contra! ha
    have hh : c.1.1 ∈ cutoff 15 := mem_cutoff.mpr ⟨hm.1,hm.2.1,by linarith⟩
    have hfirst := (XiEvenGridZeroWindow.first_ordinate_bracket hh).1
    linarith
  by_contra! hgap
  change 8 ≤ cutoffOrdinate T (j+1) - a at hgap
  obtain ⟨ρ,hρ,hr⟩ := exists_zero_within_four (a+4) (by linarith)
  obtain ⟨hl,hu⟩ := abs_lt.mp hr
  have hm : ρ ∈ cutoff T := mem_cutoff.mpr ⟨hρ,by linarith,by linarith [cutoffOrdinate_le T (j+1)]⟩
  let c : Copies T := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  have hm' : ρ.im ∈ chronologicalList T := mem_chronologicalList.mpr ⟨c,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm'
  have he : cutoffOrdinate T i.val = ρ.im := (cutoffOrdinate_eq_get i.isLt).trans hi
  by_cases hle : i.val ≤ j
  · have h := cutoffOrdinate_monotone T hle
    change cutoffOrdinate T i.val ≤ a at h
    linarith
  · have h := cutoffOrdinate_monotone T (show j+1 ≤ i.val by omega)
    linarith

/--
info: 'RiemannResearch.Analysis.SixLineGap.exists_zero_within_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_zero_within_four

end RiemannResearch.Analysis.SixLineGap
