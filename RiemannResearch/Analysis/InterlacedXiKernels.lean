/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InterlacedRealPoles
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of xi resolvents on separated positive real lines

For a strip zero with displacement d and ordinate γ, the poles of the
normalized real xi reading are represented by (d+iγ)². A finite separated
collection of positive real lines gives a product in a definite half-plane.
The real lower bound and the imaginary sign hold at every ordinate. The
upper ratio for one additional line follows from the same sign information.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.InterlacedXiKernels

open InterlacedRealPoles

/-- The chosen real coordinates are at least 1/2 and have distances at least one. -/
def Separated (q : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i < n, 1/2 ≤ q i) ∧ ∀ i j, i < j → j < n → 1 ≤ q j-q i

theorem Separated.of_le {q : ℕ → ℝ} {m n : ℕ} (h : Separated q n) (hm : m ≤ n) :
    Separated q m :=
  ⟨fun i hi => h.1 i (hi.trans_le hm), fun i j hij hj => h.2 i j hij (hj.trans_le hm)⟩

/-- Squared complex location of a zero relative to the center of the strip. -/
def spectralPoint (d γ : ℝ) : ℂ := ((d : ℂ)+(γ : ℂ)*Complex.I)^2

/-- Complex product before taking real or imaginary parts. -/
def resolventProduct (q : ℕ → ℝ) (n : ℕ) (d γ : ℝ) : ℂ :=
  ∏ i ∈ Finset.range n, ((q i : ℂ)^2-spectralPoint d γ)⁻¹

/-- Real positive normalizing product from the upper endpoints of the interlaced intervals. -/
def denominatorProduct (q : ℕ → ℝ) (n : ℕ) (d γ : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, ((q i+d)^2+γ^2)

private theorem sub_I_mul_ne_zero {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    (r : ℂ)-(γ : ℂ)*Complex.I ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  exact hr.ne' (by simpa [Complex.mul_re] using he)

private theorem add_I_mul_ne_zero {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    (r : ℂ)+(γ : ℂ)*Complex.I ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  exact hr.ne' (by simpa [Complex.mul_re] using he)

private theorem factor {q d : ℝ} (hminus : 0 < q - d) (hplus : 0 < q + d) (γ : ℝ) :
    ((q : ℂ)^2-spectralPoint d γ)⁻¹ =
      ((-((γ : ℂ)*Complex.I)+((q+d : ℝ) : ℂ)) /
      (-((γ : ℂ)*Complex.I)+((q-d : ℝ) : ℂ))) / ((((q+d)^2+γ^2) : ℝ) : ℂ) := by
  let A : ℂ := ((q-d : ℝ) : ℂ)-(γ : ℂ)*Complex.I
  let B : ℂ := ((q+d : ℝ) : ℂ)+(γ : ℂ)*Complex.I
  let C : ℂ := ((q+d : ℝ) : ℂ)-(γ : ℂ)*Complex.I
  have ha : A ≠ 0 := sub_I_mul_ne_zero hminus γ
  have hb : B ≠ 0 := add_I_mul_ne_zero hplus γ
  have hc : C ≠ 0 := sub_I_mul_ne_zero hplus γ
  have first : (q : ℂ)^2-spectralPoint d γ = A*B := by
    dsimp [spectralPoint,A,B]
    push_cast
    ring
  have second : ((((q+d)^2+γ^2) : ℝ) : ℂ) = B*C := by
    dsimp [B,C]
    push_cast
    rw [show ((q:ℂ)+(d:ℂ)+(γ:ℂ)*Complex.I)*((q:ℂ)+(d:ℂ)-(γ:ℂ)*Complex.I) =
      ((q:ℂ)+(d:ℂ))^2-(γ:ℂ)^2*Complex.I^2 by ring, Complex.I_sq]
    ring
  rw [first,second,show -((γ : ℂ)*Complex.I)+((q+d : ℝ) : ℂ) = C by dsimp [C]; ring,
    show -((γ : ℂ)*Complex.I)+((q-d : ℝ) : ℂ) = A by dsimp [A]; ring]
  field_simp [ha,hb,hc]

/-- Exact factorization into a real denominator and the interlaced pole ratio. -/
theorem product_eq_ratio {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n) {d : ℝ}
    (hd : |d| < 1 / 2) (γ : ℝ) :
    resolventProduct q n d γ =
      ratioProduct (fun i => q i-d) (fun i => q i+d) n (-((γ : ℂ)*Complex.I)) /
        (denominatorProduct q n d γ : ℂ) := by
  have hdb := abs_lt.mp hd
  unfold resolventProduct ratioProduct denominatorProduct
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hp := hq.1 i (Finset.mem_range.mp hi)
  convert factor (q:=q i) (d:=d) (by linarith) (by linarith) γ using 1 <;> push_cast <;> ring

theorem denominator_pos {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n) {d : ℝ}
    (hd : |d| < 1 / 2) (γ : ℝ) : 0 < denominatorProduct q n d γ := by
  apply Finset.prod_pos
  intro i hi
  have ha := hq.1 i (Finset.mem_range.mp hi)
  have hb := (abs_lt.mp hd).1
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)

theorem spectralPoint_neg_displacement (d γ : ℝ) :
    spectralPoint (-d) γ = conj (spectralPoint d γ) := by
  unfold spectralPoint
  simp only [Complex.ofReal_neg, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem product_neg_displacement (q : ℕ → ℝ) (n : ℕ) (d γ : ℝ) :
    resolventProduct q n (-d) γ = conj (resolventProduct q n d γ) := by
  simp [resolventProduct,spectralPoint_neg_displacement, map_prod]

private theorem product_sector_nonnegative_displacement {q : ℕ → ℝ} {n : ℕ}
    (hq : Separated q n) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (γ : ℝ) :
    1 / denominatorProduct q n d γ ≤ (resolventProduct q n d γ).re ∧
      0 ≤ γ*(resolventProduct q n d γ).im := by
  let a := fun i : ℕ => q i-d
  let b := fun i : ℕ => q i+d
  let z : ℂ := -((γ : ℂ)*Complex.I)
  let R := ratioProduct a b n z
  let D := denominatorProduct q n d γ
  have ha (i : ℕ) (hi : i < n) : 0 < a i := by dsimp [a]; linarith [hq.1 i hi]
  have hab : Interlaces a b n := by
    constructor
    · intro i _
      dsimp [a,b]
      linarith
    · intro i j hij hj
      have hsep := hq.2 i j hij hj
      dsimp [a,b]
      constructor <;> linarith
  have hre : z.re = 0 := by simp [z,Complex.mul_re]
  have him : z.im = -γ := by simp [z,Complex.mul_im]
  obtain ⟨hR,hI⟩ := ratioProduct_half_plane hab ha (show 0 ≤ z.re by rw [hre])
  change 1 ≤ R.re at hR
  change z.im * R.im ≤ 0 at hI
  rw [him] at hI
  have hD : 0 < D := denominator_pos hq (by rwa [abs_of_nonneg hd]) γ
  have hfac : resolventProduct q n d γ = R * ((D⁻¹ : ℝ) : ℂ) := by
    rw [product_eq_ratio hq (by rwa [abs_of_nonneg hd]) γ]
    simp [R,D,a,b,z,div_eq_mul_inv]
  rw [hfac, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  constructor
  · simpa only [D,div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_right hR (inv_nonneg.mpr hD.le)
  · rw [← mul_assoc]
    exact mul_nonneg (by linarith only [hI]) (inv_nonneg.mpr hD.le)

/-- The product's real part is bounded below without any loss in the number
of lines. Its imaginary part has the same sign as dγ. -/
theorem product_sector {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n) {d : ℝ}
    (hd : |d| < 1 / 2) (γ : ℝ) :
    1 / denominatorProduct q n |d| γ ≤ (resolventProduct q n d γ).re ∧
      0 ≤ (d*γ)*(resolventProduct q n d γ).im := by
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h] at hd ⊢
    have hp := product_sector_nonnegative_displacement hq h hd γ
    exact ⟨hp.1, by simpa only [mul_assoc] using mul_nonneg h hp.2⟩
  · have hn : d < 0 := lt_of_not_ge h
    rw [abs_of_neg hn] at hd ⊢
    have hp := product_sector_nonnegative_displacement hq (neg_nonneg.mpr hn.le) hd γ
    rw [product_neg_displacement, Complex.conj_re, Complex.conj_im] at hp
    refine ⟨hp.1, ?_⟩
    have hmul := mul_nonneg (neg_nonneg.mpr hn.le) hp.2
    nlinarith only [hmul]

theorem spectralPoint_re (d γ : ℝ) : (spectralPoint d γ).re = d^2-γ^2 := by
  simp [spectralPoint, pow_two, Complex.mul_re, Complex.mul_im]

theorem spectralPoint_im (d γ : ℝ) : (spectralPoint d γ).im = 2*d*γ := by
  simp [spectralPoint, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem product_im_eq_zero_of_axis (q : ℕ → ℝ) (n : ℕ) {d γ : ℝ}
    (h : d * γ = 0) : (resolventProduct q n d γ).im = 0 := by
  have hpoint : conj (spectralPoint d γ) = spectralPoint d γ := by
    apply Complex.ext
    · simp only [Complex.conj_re]
    · rw [Complex.conj_im, spectralPoint_im]
      nlinarith only [h]
  have hprod : conj (resolventProduct q n d γ) = resolventProduct q n d γ := by
    simp only [resolventProduct, map_prod, map_inv₀, map_sub, map_pow, Complex.conj_ofReal, hpoint]
  have he := congrArg Complex.im hprod
  rw [Complex.conj_im] at he
  linarith only [he]

/-- For nonnegative dγ the product lies in the closed upper half-plane.
When dγ is zero the product is real. -/
theorem product_im_nonneg {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {d γ : ℝ} (hd : |d| < 1 / 2) (hs : 0 ≤ d * γ) :
    0 ≤ (resolventProduct q n d γ).im := by
  by_cases he : d * γ = 0
  · rw [product_im_eq_zero_of_axis q n he]
  · have hp := (product_sector hq hd γ).2
    by_contra! hi
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm he)) hi)

/-- Appending one separated line contracts the real part by the reciprocal
of qₙ²+γ²−d². This is an upper estimate on the actual complex product. -/
theorem product_re_upper_step {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n+1))
    {d : ℝ} (hd : |d| < 1 / 2) (γ : ℝ) :
    (resolventProduct q (n+1) d γ).re ≤
      (resolventProduct q n d γ).re / ((q n)^2+γ^2-d^2) := by
  let P := resolventProduct q n d γ
  let w : ℂ := (q n : ℂ)^2-spectralPoint d γ
  let A : ℝ := (q n)^2+γ^2-d^2
  have hq' := hq.of_le (Nat.le_succ n)
  have hh := hq.1 n (Nat.lt_succ_self _)
  have hdb := abs_lt.mp hd
  have hA : 0 < A := by
    dsimp [A]
    have h₁ : 0 < q n-d := by linarith
    have h₂ : 0 < q n+d := by linarith
    nlinarith only [mul_pos h₁ h₂,sq_nonneg γ]
  have hp := product_sector hq' hd γ
  have hD := denominator_pos hq' (d := |d|) (by simpa only [abs_abs] using hd) γ
  have hP : 0 ≤ P.re := (div_nonneg zero_le_one hD.le).trans hp.1
  have hI : 0 ≤ (d*γ)*P.im := hp.2
  have hwr : w.re = A := by
    dsimp [w,A]
    rw [spectralPoint_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have hwi : w.im = -(2*d*γ) := by
    dsimp [w]
    rw [spectralPoint_im, ← Complex.ofReal_pow, Complex.ofReal_im, zero_sub]
  have he : resolventProduct q (n+1) d γ = P/w := by
    simp only [P, w, resolventProduct, Finset.prod_range_succ, div_eq_mul_inv]
  rw [he, Complex.div_re, ← add_div, Complex.normSq_apply, hwr, hwi]
  change (P.re*A+P.im* -(2*d*γ))/(A*A+(-(2*d*γ))*(-(2*d*γ))) ≤ P.re/A
  apply (div_le_div_iff₀ (by nlinarith only [mul_pos hA hA,sq_nonneg (2*d*γ)]) hA).2
  nlinarith only [mul_nonneg hA.le hI,mul_nonneg hP (sq_nonneg (2*d*γ))]

/-- A lower bound C for the extra real denominator gives a pointwise nonnegative difference. -/
theorem product_mass_residual_nonneg {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n+1))
    {d : ℝ} (hd : |d| < 1 / 2) (γ : ℝ) {C : ℝ} (hc : 0 < C)
    (hc' : C ≤ (q n)^2+γ^2-d^2) :
    0 ≤ (resolventProduct q n d γ).re - C*(resolventProduct q (n+1) d γ).re := by
  have hs := (le_div_iff₀ (hc.trans_le hc')).1 (product_re_upper_step hq hd γ)
  have hD := denominator_pos hq (d := |d|) (by simpa only [abs_abs] using hd) γ
  have hp := (div_nonneg zero_le_one hD.le).trans (product_sector hq hd γ).1
  have h := mul_le_mul_of_nonneg_left hc' hp
  linarith

/--
info: 'RiemannResearch.Analysis.InterlacedXiKernels.product_sector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_sector

/--
info: 'RiemannResearch.Analysis.InterlacedXiKernels.product_mass_residual_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_mass_residual_nonneg

end RiemannResearch.Analysis.InterlacedXiKernels
