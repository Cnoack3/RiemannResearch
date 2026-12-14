/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.KloostermanIntervalBound
import RiemannResearch.Analysis.ConreyBaluyotReducedProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average rectangular discrepancy of reduced congruences

Complete the interval of shifts before summing the divisor multiples.
Both interval transforms are bounded by reciprocal distances. A fiber
count for multiplication on the residue ring works for composite moduli
and nonprimitive frequencies.

Source: the moving detector problem and the finite identities in the imported modules.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open Kloosterman RiemannResearch.NumberTheory.DivisorIncidence

variable {E : ℕ} [NeZero E]

def chordMass (b : ZMod E) : ℝ :=
  (E : ℝ) / 2 * ((b.val : ℝ)⁻¹ + ((-b).val : ℝ)⁻¹)

omit [NeZero E] in
theorem chordMass_nonneg (b : ZMod E) : 0 ≤ chordMass b := by
  unfold chordMass
  positivity

omit [NeZero E] in
private theorem cast_mod_product (a d : ℕ) :
    ((a : ZMod E) * (d : ZMod E)).val = (a * d) % E := by
  rw [← Nat.cast_mul, ZMod.val_natCast]

private theorem dilate_inv {N : ℕ} (he : E ≤ N) (b : ZMod E) :
    (∑ d ∈ Finset.Icc 1 N, (((b * (d : ZMod E)).val : ℝ)⁻¹)) ≤
      2 * N / (E : ℝ) * reciprocalMass N := by
  have hE := Nat.pos_of_ne_zero (NeZero.ne E)
  let g := Nat.gcd b.val E
  let q := E / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right b.val hE
  have hge : g ∣ E := Nat.gcd_dvd_right _ _
  have hqg : q * g = E := Nat.div_mul_cancel hge
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hE hge) hg
  have hqN : q ≤ N := (Nat.div_le_self _ _).trans he
  let r (d : ℕ) := (b * (d : ZMod E)).val / g
  have hv (d : ℕ) : r d * g = (b * (d : ZMod E)).val := by
    apply Nat.div_mul_cancel
    rw [ZMod.val_mul]
    exact (Nat.dvd_mod_iff hge).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b.val E) _)
  have hi (d : ℕ) : r d ≤ N := (Nat.div_le_self _ _).trans ((ZMod.val_lt _).le.trans he)
  have hinj : Set.InjOn (fun d : ℕ => (r d, d / q)) (Finset.Icc 1 N : Finset ℕ) := by
    intro d _ f _ h
    have hr : r d = r f := congrArg Prod.fst h
    have hq' : d / q = f / q := congrArg Prod.snd h
    have hval : (b * (d : ZMod E)).val = (b * (f : ZMod E)).val := by rw [← hv, ← hv, hr]
    have hmod : b.val * d ≡ b.val * f [MOD E] := by
      change _ % E = _ % E
      rw [← cast_mod_product, ← cast_mod_product, ZMod.natCast_zmod_val]
      exact hval
    have hmod' : d % q = f % q := by
      unfold q g
      rw [Nat.gcd_comm]
      exact Nat.ModEq.cancel_left_div_gcd hE hmod
    calc
      d = d % q + q * (d / q) := (Nat.mod_add_div _ _).symm
      _ = f := by rw [hmod', hq', Nat.mod_add_div]
  let P := Finset.range (N+1) ×ˢ Finset.range (N/q+1)
  have hsub : (Finset.Icc 1 N).image (fun d => (r d, d / q)) ⊆ P := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi _)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hd).2))⟩
  have hs : (∑ i ∈ Finset.range (N+1), (i : ℝ)⁻¹) = reciprocalMass N := by
    rw [Finset.sum_range_succ', reciprocalMass, sum_Icc_one]
    simp [one_div]
  let F := fun z : ℕ × ℕ => (z.1 : ℝ)⁻¹ * (g : ℝ)⁻¹
  calc
    _ = ∑ z ∈ (Finset.Icc 1 N).image (fun d => (r d, d / q)), F z := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F]
      rw [← hv d, Nat.cast_mul, mul_inv]
    _ ≤ ∑ z ∈ P, F z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold F; positivity)
    _ = (((N/q : ℕ) : ℝ) + 1) / (g : ℝ) * reciprocalMass N := by
      unfold P F
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← Finset.sum_mul, hs]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (reciprocalMass_nonneg N)
      have hmul : ((N/q : ℕ) + 1) * E ≤ 2 * N * g := by
        rw [← hqg, ← mul_assoc, Nat.add_mul, one_mul]
        exact Nat.mul_le_mul_right g (by have := Nat.div_mul_le_self N q; omega)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact_mod_cast hmul

private theorem chord_dilates {N : ℕ} (he : E ≤ N) (b : ZMod E) :
    (∑ d ∈ Finset.Icc 1 N, chordMass (-(b * (d : ZMod E)))) ≤
      2 * N * reciprocalMass N := by
  have hE := Nat.pos_of_ne_zero (NeZero.ne E)
  simp only [chordMass, neg_neg, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hh := dilate_inv he (-b)
  simp only [neg_mul] at hh
  apply (mul_le_mul_of_nonneg_left (add_le_add hh (dilate_inv he b))
    (by positivity : 0 ≤ (E : ℝ) / 2)).trans_eq
  field_simp
  ring

private theorem chord_total {N : ℕ} (he : E ≤ N) :
    (∑ b : ZMod E, chordMass b) ≤ (E : ℝ) * reciprocalMass N := by
  have hh : (harmonic (E - 1) : ℝ) ≤ reciprocalMass N := by
    rw [harmonic_cast_range, reciprocalMass, sum_Icc_one]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show E-1 ≤ N by omega)) (by intros; positivity))
    exact le_of_eq (by simp [one_div])
  simp only [chordMass, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_residue_reciprocal, sum_residue_neg_reciprocal]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) E)]

def boxMass (D E : ℕ) : ℝ :=
  if h : E = 0 then 0 else
    letI : NeZero E := ⟨h⟩
    (E : ℝ)⁻¹ * ∑ b : ZMod E, chordMass b * chordMass (-(b * (D : ZMod E)))

theorem boxMass_eq (D : ℕ) :
    boxMass D E = (E : ℝ)⁻¹ * ∑ b : ZMod E, chordMass b * chordMass (-(b * (D : ZMod E))) := by
  simp [boxMass, NeZero.ne E]

theorem boxMass_nonneg (D E : ℕ) : 0 ≤ boxMass D E := by
  unfold boxMass
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (chordMass_nonneg _) (chordMass_nonneg _))

theorem boxMass_sum {N E : ℕ} (he : E ≤ N) (hE : 0 < E) :
    (∑ d ∈ Finset.Icc 1 N, boxMass d E) ≤ 2 * N * reciprocalMass N ^ 2 := by
  let _ : NeZero E := ⟨hE.ne'⟩
  simp_rw [boxMass_eq]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hR := reciprocalMass_nonneg N
  calc
    _ ≤ (E : ℝ)⁻¹ * ∑ b : ZMod E, chordMass b * (2 * N * reciprocalMass N) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (chord_dilates he b) (chordMass_nonneg _)) (by positivity)
    _ ≤ (E : ℝ)⁻¹ * ((E * reciprocalMass N) * (2 * N * reciprocalMass N)) := by
      rw [← Finset.sum_mul]
      gcongr
      exact chord_total he
    _ = _ := by
      field_simp

def boxDeviation (D E M Q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 Q,
    (classMark D E j r - 1 / ((D * E : ℕ) : ℝ))

private theorem interval_at_multiples (D M Q : ℕ) :
    (∑ i ∈ Finset.range M, intervalWeight (1 : ZMod E) Q (((i : ZMod E) + 1) * D)) =
      (E : ℂ)⁻¹ * ∑ b : ZMod E,
        ZMod.dft (intervalWeight 1 Q) b * ZMod.dft (intervalWeight 1 M) (-(b * (D : ZMod E))) := by
  have hw (x : ZMod E) :
      intervalWeight 1 Q x = (E : ℂ)⁻¹ * ∑ b : ZMod E,
        ZMod.stdAddChar (b * x) * ZMod.dft (intervalWeight 1 Q) b := by
    simpa only [LinearEquiv.symm_apply_apply, smul_eq_mul] using
      (ZMod.invDFT_apply (ZMod.dft (intervalWeight 1 Q)) x)
  simp_rw [hw, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  have hp (i : ℕ) :
      ZMod.stdAddChar ((i : ZMod E) * (b * (D : ZMod E))) =
        ZMod.stdAddChar (b * (D : ZMod E)) ^ i := by
    induction i with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul, ih, pow_succ]
  rw [dft_intervalWeight 1 (-(b * (D : ZMod E))) M, one_mul, neg_neg,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b * (((i : ZMod E) + 1) * D) =
    b * (D : ZMod E) + (i : ZMod E) * (b * (D : ZMod E)) by ring,
    AddChar.map_add_eq_mul, hp]
  ring

theorem boxDeviation_fourier {D : ℕ} (hD : 0 < D) (M Q : ℕ) :
    (boxDeviation D E M Q : ℂ) =
      (E : ℂ)⁻¹ * (∑ b ∈ (Finset.univ : Finset (ZMod E)).erase 0,
        ZMod.dft (intervalWeight 1 Q) b * ZMod.dft (intervalWeight 1 (M/D)) (-(b * (D : ZMod E)))) -
      ((M % D : ℕ) : ℂ) * Q / ((D : ℂ) * E) := by
  have hE := Nat.pos_of_ne_zero (NeZero.ne E)
  let F (m : ℕ) := ∑ j ∈ Finset.Icc 1 Q, if m ≡ j [MOD E] then (1 : ℝ) else 0
  have hm (m : ℕ) :
      (∑ j ∈ Finset.Icc 1 Q, classMark D E j m) = if D ∣ m then F m else 0 := by
    by_cases hd : D ∣ m <;> simp [classMark, hd, F]
  have hi (i : ℕ) : (F ((i+1)*D) : ℂ) =
      intervalWeight (1 : ZMod E) Q (((i : ZMod E) + 1) * D) := by
    unfold F intervalWeight
    rw [sum_Icc_one, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      add_comm (j : ZMod E) 1, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hsum : boxDeviation D E M Q =
      (∑ i ∈ Finset.range (M/D), F ((i+1)*D)) - M * (Q * (1 / ((D * E : ℕ) : ℝ))) := by
    unfold boxDeviation
    simp only [Finset.sum_sub_distrib, hm, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [sum_on_multiples hD F, sum_Icc_one]
  rw [hsum, Complex.ofReal_sub, Complex.ofReal_sum]
  simp_rw [hi]
  rw [interval_at_multiples, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod E)),
    zero_mul, neg_zero, dft_intervalWeight_zero, dft_intervalWeight_zero]
  push_cast
  have hx : ((M % D : ℕ) : ℂ) + (D : ℂ) * ↑(M/D : ℕ) = (M : ℂ) := by
    exact_mod_cast Nat.mod_add_div M D
  have hd' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have he' : (E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  rw [← hx]
  field_simp [hd', he'] <;> ring

theorem boxDeviation_le {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (hc : D.Coprime E)
    (M Q : ℕ) :
    |boxDeviation D E M Q| ≤ boxMass D E + (Q : ℝ) / E := by
  let _ : NeZero E := ⟨hE.ne'⟩
  have hunit : IsUnit (D : ZMod E) := (ZMod.isUnit_iff_coprime D E).mpr hc
  rw [← Real.norm_eq_abs, ← Complex.norm_real, boxDeviation_fourier hD, boxMass_eq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
      (fun b _ _ => mul_nonneg (chordMass_nonneg b) (chordMass_nonneg _)))
    apply Finset.sum_le_sum
    intro b hb
    have hb0 := (Finset.mem_erase.mp hb).1
    have hb1 : -(b * (D : ZMod E)) ≠ (0 : ZMod E) := by
      rw [neg_ne_zero]
      exact fun h => hb0 (hunit.mul_right_cancel (h.trans (zero_mul _).symm))
    rw [norm_mul]
    exact mul_le_mul (frequency_weight_reciprocal_bound _ _ _ hb0)
      (frequency_weight_reciprocal_bound _ _ _ hb1) (norm_nonneg _) (chordMass_nonneg _)
  · have h : ((M % D : ℕ) : ℝ) ≤ D := Nat.cast_le.mpr (Nat.mod_lt M hD).le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Q : ℝ) * E)]

def gridMass (D E J : ℕ) : ℝ := boxMass D E + 2 * (J : ℝ) / E

theorem gridMass_nonneg (D E J : ℕ) : 0 ≤ gridMass D E J :=
  add_nonneg (boxMass_nonneg _ _) (by positivity)

private theorem gridMass_square (M J : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M, gridMass d e J) ≤
      2 * (M : ℝ) ^ 2 * reciprocalMass M ^ 2 + M * (2 * (J : ℝ)) * reciprocalMass M := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e ∈ Finset.Icc 1 M,
        (2 * (M : ℝ) * reciprocalMass M ^ 2 + M * (2 * (J : ℝ) / e)) := by
      apply Finset.sum_le_sum
      intro e he
      unfold gridMass
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      exact add_le_add (boxMass_sum (Finset.mem_Icc.mp he).2 (Finset.mem_Icc.mp he).1) le_rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, reciprocalMass, one_div]
      ring

theorem gridMass_total (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      gridMass (d / Nat.gcd d e) (e / Nat.gcd d e) (9 * N)) ≤
    20 * (N : ℝ) ^ 2 * (1 + reciprocalMass N) ^ 3 := by
  let R := 1 + reciprocalMass N
  have hR : 1 ≤ R := le_add_of_nonneg_right (reciprocalMass_nonneg N)
  have hr : 0 ≤ R := zero_le_one.trans hR
  rw [sum_gcd_classes N (fun g d e => gridMass (d / g) (e / g) (9 * N))]
  calc
    _ ≤ ∑ g ∈ Finset.Icc 1 N, 20 * (N : ℝ) ^ 2 * R ^ 2 * (1 / (g : ℝ)) := by
      apply Finset.sum_le_sum
      intro g hg
      have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
      let M := N / g
      have hm : M ≤ N := Nat.div_le_self _ _
      have hmg : (M : ℝ) * g ≤ N := by exact_mod_cast Nat.div_mul_le_self N g
      have hmr : reciprocalMass M ≤ R := by
        apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hm)
          (by intros; positivity)
      have hm0 := reciprocalMass_nonneg M
      apply le_trans _ ((gridMass_square M (9 * N)).trans ?_)
      · apply Finset.sum_le_sum
        intro D _
        apply Finset.sum_le_sum
        intro E _
        simp only [Nat.mul_div_cancel _ hg0]
        split
        · exact le_rfl
        · exact gridMass_nonneg _ _ _
      push_cast
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      have hm' : (M : ℝ) ≤ N := Nat.cast_le.mpr hm
      have h1 : (M : ℝ) ^ 2 * reciprocalMass M ^ 2 * g ≤ (N : ℝ) ^ 2 * R ^ 2 := by
        calc
          _ = M * ((M : ℝ) * g) * reciprocalMass M ^ 2 := by ring
          _ ≤ N * (N : ℝ) * R ^ 2 := by gcongr
          _ = _ := by ring
      have h2 : (M : ℝ) * N * reciprocalMass M * g ≤ (N : ℝ) ^ 2 * R ^ 2 := by
        have hh : reciprocalMass M ≤ R ^ 2 := hmr.trans (le_self_pow₀ hR (by norm_num))
        calc
          _ = ((M : ℝ) * g) * N * reciprocalMass M := by ring
          _ ≤ (N : ℝ) * N * R ^ 2 := by gcongr
          _ = _ := by ring
      linarith only [h1, h2]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      change 20 * (N : ℝ) ^ 2 * R ^ 2 * reciprocalMass N ≤ 20 * (N : ℝ) ^ 2 * R ^ 3
      rw [pow_succ R 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)


#print axioms boxDeviation_le
#print axioms gridMass_total

end RiemannResearch.Analysis.ConreyBaluyot
