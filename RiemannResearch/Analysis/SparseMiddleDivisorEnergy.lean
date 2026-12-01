/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparseMiddleMixedMoment
import RiemannResearch.Analysis.DyadicInverseConvolution
import RiemannResearch.Analysis.IntervalL2Triangle
import Mathlib.Data.Nat.ModEq

/-!
# The fourth moment of an arbitrary sparse middle Dirichlet polynomial

The frequency after squaring is the integer product of two selected indices.
The local-spacing Montgomery–Vaughan estimate cancels its critical-line weight.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

private def phaseWeight (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-((1 / 2 : ℂ) + Complex.I * t) * (Real.log n : ℂ))

private theorem tailTerm_eq_weight (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    tailTerm a (1 / 2) n t = a n * phaseWeight n t := by
  unfold tailTerm tailCoefficient ZeroOrdinate.phase phaseWeight
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem phaseWeight_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    phaseWeight (m * n) t = phaseWeight m t * phaseWeight n t := by
  unfold phaseWeight
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn),
    Complex.ofReal_add, mul_add, Complex.exp_add]

private def productSupport (P : Finset ℕ) :=
  (P ×ˢ P).image (fun pair => pair.1 * pair.2)

private def squareCoeff (P : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ pair ∈ (P ×ˢ P).filter (fun pair => pair.1 * pair.2 = k), a pair.1 * a pair.2

private theorem selected_square (P : Finset ℕ) (a : ℕ → ℂ)
    (hp : ∀ n ∈ P, n ≠ 0) (t : ℝ) :
    selectedCriticalPolynomial P a t ^ 2 =
      selectedCriticalPolynomial (productSupport P) (squareCoeff P a) t := by
  classical
  let ps := P ×ˢ P
  let f : ℕ × ℕ → ℕ := fun pair => pair.1 * pair.2
  let v (pair : ℕ × ℕ) := a pair.1 * a pair.2 * phaseWeight (f pair) t
  calc
    _ = ∑ pair ∈ ps, tailTerm a (1 / 2) pair.1 t * tailTerm a (1 / 2) pair.2 t := by
      simp [ps, selectedCriticalPolynomial, pow_two, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = ∑ pair ∈ ps, v pair := by
      apply Finset.sum_congr rfl
      intro pair hpair
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpair
      dsimp [v, f]
      rw [tailTerm_eq_weight, tailTerm_eq_weight, phaseWeight_mul (hp _ hm) (hp _ hn)]
      ring
    _ = ∑ k ∈ ps.image f, ∑ pair ∈ ps.filter (fun pair => f pair = k), v pair :=
      (Finset.sum_fiberwise_of_maps_to (fun pair hm => Finset.mem_image_of_mem f hm) v).symm
    _ = _ := by
      unfold selectedCriticalPolynomial
      apply Finset.sum_congr rfl
      intro k _
      rw [tailTerm_eq_weight, squareCoeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro pair hpair
      dsimp only [v]
      rw [(Finset.mem_filter.mp hpair).2]

private theorem log_gap_of_spacing {x y g : ℝ} (hg : 0 < g) (hx : g ≤ x) (hy : 0 < y)
    (hgap : x + g ≤ y ∨ y + g ≤ x) : g / (2 * x) ≤ |Real.log x - Real.log y| := by
  have hx' := hg.trans_le hx
  have hstep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (b-a)/b ≤ Real.log b - Real.log a := by
    have H := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at H
    rw [sub_div, div_self hb.ne']
    linarith
  rcases hgap with h | h
  · have hpos : 0 < x+g := by linarith
    have A := hstep hx' hpos
    rw [add_sub_cancel_left] at A
    have B : g/(2*x) ≤ g/(x+g) :=
      div_le_div_of_nonneg_left hg.le hpos (by linarith)
    rw [abs_sub_comm]
    have bound : g/(x+g) ≤ Real.log y - Real.log x := by
      linarith only [A, Real.log_le_log hpos h]
    exact B.trans (bound.trans (le_abs_self _))
  · have B : g/(2*x) ≤ g/x := div_le_div_of_nonneg_left hg.le hx' (by linarith)
    exact B.trans (((div_le_div_iff_of_pos_right hx').mpr (show g ≤ x-y by linarith)).trans
      ((hstep hy hx').trans (le_abs_self _)))

private theorem modEq_gap {x y h : ℕ} (hxy : x ≡ y [MOD h]) (hne : x ≠ y) :
    x + h ≤ y ∨ y + h ≤ x := by
  have step {a b : ℕ} (hlt : a < b) (he : a ≡ b [MOD h]) : a + h ≤ b := by
    have hdvd : h ∣ b - a := (Nat.modEq_iff_dvd' hlt.le).mp he
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  rcases lt_or_gt_of_ne hne with H | H
  · exact Or.inl (step H hxy)
  · exact Or.inr (step H hxy.symm)

/-- On a single residue class, Montgomery–Vaughan gains the effective gap `g`.
The lower bound `S*g` on the indices gives the same saving in the diagonal. -/
private theorem selected_second_of_congruence (F : Finset ℕ) (a : ℕ → ℂ)
    {S g : ℝ} (hS : 0 < S) (hg : 0 < g) {h r : ℕ} (hgh : g ≤ h)
    (hmin : ∀ n ∈ F, g ≤ (n : ℝ)) (hF : ∀ n ∈ F, S * g ≤ (n : ℝ)) (hres : ∀ n ∈ F, n ≡ r [MOD h]) :
    (∫ t in 2*S/3..3*S, ‖selectedCriticalPolynomial F a t‖ ^ 2) ≤
      (55 / g) * ∑ k ∈ F, ‖a k‖ ^ 2 := by
  classical
  let n : F → ℕ := fun i => i.val
  let c (i : F) := tailCoefficient a (1 / 2) (n i)
  let ω (i : F) := -Real.log (n i)
  have hgn (i : F) : g ≤ (n i : ℝ) := hmin _ i.property
  have hp (i : F) := hg.trans_le (hgn i)
  have hn (i : F) : 1 ≤ n i := by exact_mod_cast hp i
  have hinj : Function.Injective n := Subtype.val_injective
  have hω : Function.Injective ω := by
    intro i j he
    apply hinj
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (hp i)) (Set.mem_Ioi.mpr (hp j))
      (neg_injective he)
  have hsep (i j : F) (hne : i ≠ j) : g / (2 * (n i : ℝ)) ≤ |ω i - ω j| := by
    have H := modEq_gap ((hres _ i.property).trans (hres _ j.property).symm)
      (fun he => hne (hinj he))
    have gap : (n i : ℝ) + g ≤ n j ∨ (n j : ℝ) + g ≤ n i := by
      rcases H with H | H
      · have H' : (n i : ℝ) + (h : ℝ) ≤ (n j : ℝ) := by exact_mod_cast H
        exact Or.inl (by linarith only [H', hgh])
      · have H' : (n j : ℝ) + (h : ℝ) ≤ (n i : ℝ) := by exact_mod_cast H
        exact Or.inr (by linarith only [H', hgh])
    simpa only [ω, neg_sub_neg, abs_sub_comm] using log_gap_of_spacing hg (hgn i) (hp j) gap
  have upper := (abs_le.mp (abs_integral_norm_sq_sub_le c ω (fun i => g / (2 * (n i : ℝ)))
    hω (fun i => by have := hp i; positivity) hsep (2*S/3) (3*S))).2
  have heq (t : ℝ) : polynomial c ω t = selectedCriticalPolynomial F a t := by
    simpa only [polynomial, selectedCriticalPolynomial, tailTerm, c, ω, n,
      Finset.attach_eq_univ] using
      (Finset.sum_attach F (fun k => tailTerm a (1 / 2) k t))
  simp_rw [heq] at upper
  have hsq (i : F) : ‖c i‖ ^ 2 = ‖a (n i)‖ ^ 2 / (n i : ℝ) := by
    dsimp only [c]
    rw [tailCoefficient_norm a _ (hn i), mul_pow,
      ← Real.rpow_natCast ((n i : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (hp i).le]
    norm_num [div_eq_mul_inv, Real.rpow_neg (hp i).le]
  have hw (i : F) : ‖c i‖ ^ 2 / (g / (2 * (n i : ℝ))) = (2/g) * ‖a (n i)‖ ^ 2 := by
    rw [hsq]
    field_simp [(hp i).ne', hg.ne'] <;> ring
  have hd : (3*S-2*S/3) * ∑ i, ‖c i‖ ^ 2 ≤ (3/g) * ∑ i, ‖a (n i)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hsq]
    calc
      _ = ((3*S-2*S/3)/(n i : ℝ)) * ‖a (n i)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (hp i) hg).mpr
        (by nlinarith only [hF _ i.property, mul_nonneg hS.le hg.le])) (sq_nonneg _)
  simp_rw [hw] at upper
  rw [← Finset.mul_sum] at upper
  rw [← Finset.sum_attach F (fun k => ‖a k‖ ^ 2)]
  change _ ≤ (55/g) * ∑ i : F, ‖a (n i)‖ ^ 2
  calc
    _ ≤ 26 * ((2/g) * ∑ i : F, ‖a (n i)‖ ^ 2) + (3*S-2*S/3) * ∑ i, ‖c i‖ ^ 2 :=
      sub_le_iff_le_add.mp upper
    _ ≤ 26 * ((2/g) * ∑ i : F, ‖a (n i)‖ ^ 2) + (3/g) * ∑ i, ‖a (n i)‖ ^ 2 :=
      add_le_add le_rfl hd
    _ = _ := by ring

/-- Coefficients with indices at least S have a critical-line second moment bounded by
55 times their unweighted square energy on the actual detector interval. -/
theorem selected_second_above_height (F : Finset ℕ) (a : ℕ → ℂ) {S : ℝ}
    (hS : 0 < S) (hF : ∀ n ∈ F, S ≤ (n : ℝ)) :
    (∫ t in 2 * S / 3..3 * S, ‖selectedCriticalPolynomial F a t‖ ^ 2) ≤
      55 * ∑ k ∈ F, ‖a k‖ ^ 2 := by
  have hn (n : ℕ) (hnF : n ∈ F) : (1 : ℝ) ≤ n := by
    have H : 0 < n := by exact_mod_cast hS.trans_le (hF n hnF)
    exact_mod_cast H
  simpa using selected_second_of_congruence F a hS (g := 1) (by norm_num) (h := 1)
    (r := 0) (by norm_num) hn (by simpa using hF) (by intro n _; change n % 1 = 0 % 1; omega)

/-- Any middle block whose products exceed the height has fourth moment controlled by its
divisor-weighted coefficient energy, regardless of the distribution of its indices. -/
theorem selected_fourth_of_divisor_energy (P : Finset ℕ) (a : ℕ → ℂ) {S : ℝ}
    (hS : 0 < S) (hp : ∀ n ∈ P, n ≠ 0)
    (hprod : ∀ m ∈ P, ∀ n ∈ P, S ≤ (m : ℝ) * (n : ℝ)) :
    (∫ t in 2 * S / 3..3 * S, ‖selectedCriticalPolynomial P a t‖ ^ 4) ≤
      55 * (∑ n ∈ P, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) ^ 2 := by
  have hF (k : ℕ) (hk : k ∈ productSupport P) : S ≤ (k : ℝ) := by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp'
    simpa only [Nat.cast_mul] using hprod _ hm _ hn
  have heq (t : ℝ) : ‖selectedCriticalPolynomial P a t‖ ^ 4 =
      ‖selectedCriticalPolynomial (productSupport P) (squareCoeff P a) t‖ ^ 2 := by
    rw [← selected_square P a hp t, norm_pow]; ring
  simp_rw [heq]
  exact (selected_second_above_height _ _ hS hF).trans
    (mul_le_mul_of_nonneg_left (inverse_convolution_energy P hp a) (by norm_num))

/-- Squaring the polynomial places every occupied product in the class `r*r`.
Here `g` may be any positive real at most the modulus for which all products
are at least `S*g`. Source: the residue-class argument in RH/MiddleSparseOrderTwo.md. -/
theorem selected_fourth_of_residue_class (P : Finset ℕ) (a : ℕ → ℂ)
    {S g : ℝ} (hS : 1 ≤ S) (hg : 0 < g) {h r : ℕ} (hgh : g ≤ h)
    (hres : ∀ n ∈ P, n ≡ r [MOD h])
    (hprod : ∀ m ∈ P, ∀ n ∈ P, S * g ≤ (m : ℝ) * (n : ℝ)) :
    (∫ t in 2*S/3..3*S, ‖selectedCriticalPolynomial P a t‖ ^ 4) ≤
      (55 / g) * (∑ n ∈ P, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) ^ 2 := by
  have hp (n : ℕ) (hn : n ∈ P) : n ≠ 0 := by
    intro he
    have H := hprod n hn n hn
    rw [he, Nat.cast_zero, zero_mul] at H
    exact (mul_pos (by linarith : 0 < S) hg).not_ge H
  have hF (k : ℕ) (hk : k ∈ productSupport P) : S*g ≤ (k : ℝ) := by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp'
    simpa only [Nat.cast_mul] using hprod _ hm _ hn
  have hclass (k : ℕ) (hk : k ∈ productSupport P) : k ≡ r*r [MOD h] := by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp'
    exact (hres _ hm).mul (hres _ hn)
  have heq (t : ℝ) : ‖selectedCriticalPolynomial P a t‖ ^ 4 =
      ‖selectedCriticalPolynomial (productSupport P) (squareCoeff P a) t‖ ^ 2 := by
    rw [← selected_square P a hp t, norm_pow]; ring
  simp_rw [heq]
  exact (selected_second_of_congruence _ _ (by linarith) hg hgh
    (fun k hk => (le_mul_of_one_le_left hg.le hS).trans (hF k hk)) hF hclass).trans
    (mul_le_mul_of_nonneg_left (inverse_convolution_energy P hp a) (by positivity))

/-- A common divisor of the original indices factors out as its full critical-line
Dirichlet monomial. The coefficients are still evaluated at the original indices. -/
theorem selectedCriticalPolynomial_dilate (P : Finset ℕ) (a : ℕ → ℂ) {d : ℕ}
    (hd : 0 < d) (hp : ∀ k ∈ P, k ≠ 0) (t : ℝ) :
    selectedCriticalPolynomial (P.image (d * ·)) a t =
      tailTerm (fun _ => 1) (1 / 2) d t *
        selectedCriticalPolynomial P (fun k => a (d * k)) t := by
  classical
  unfold selectedCriticalPolynomial
  rw [Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hd h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [tailTerm, tailCoefficient, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)
      (by exact_mod_cast hp k hk : (k : ℝ) ≠ 0),
    Complex.ofReal_add, mul_add, Complex.exp_add, neg_add, ZeroOrdinate.phase_add, one_mul]
  ring

/-- Cauchy–Schwarz and the Montgomery–Vaughan fourth moment on the divided indices.
The factor `1/d` holds for the mixed moment itself, including all signed pairs. -/
theorem dilated_middle_second_of_fourth (W : ℝ → ℂ) (hW : Continuous W)
    (P : Finset ℕ) (a : ℕ → ℂ) {S : ℝ} (hS : 0 < S) {d : ℕ} (hd : 0 < d)
    (hp : ∀ k ∈ P, k ≠ 0) (hprod : ∀ i ∈ P, ∀ j ∈ P, S ≤ (i : ℝ) * (j : ℝ)) :
    (∫ t in 2 * S / 3..3 * S, ‖W t * selectedCriticalPolynomial (P.image (d * ·)) a t‖ ^ 2) ≤
      (d : ℝ)⁻¹ * (Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖W t‖ ^ 4) *
        (Real.sqrt 55 * ∑ k ∈ P, (k.divisors.card : ℝ) * ‖a (d * k)‖ ^ 2)) := by
  let Q := selectedCriticalPolynomial P (fun k => a (d * k))
  let E := ∑ k ∈ P, (k.divisors.card : ℝ) * ‖a (d * k)‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => by positivity)
  have hQ : Continuous Q := selectedCriticalPolynomial_continuous _ _
  have hphase (t : ℝ) : ‖tailTerm (fun _ => 1) (1 / 2) d t‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [tailTerm_norm _ _ hd, norm_one, one_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num [Real.rpow_neg (Nat.cast_nonneg d)]
  have he (t : ℝ) : ‖W t * selectedCriticalPolynomial (P.image (d * ·)) a t‖ ^ 2 =
      (d : ℝ)⁻¹ * (‖W t‖ ^ 2 * ‖Q t‖ ^ 2) := by
    rw [selectedCriticalPolynomial_dilate P a hd hp, norm_mul, norm_mul, mul_pow, mul_pow, hphase]
    dsimp [Q]
    ring
  have four (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have hcs := intervalIntegral.integral_norm_mul_le_sqrt (hW.pow 2) (hQ.pow 2)
    (show 2 * S / 3 ≤ 3 * S by linarith)
  change (∫ t in 2 * S / 3..3 * S, ‖W t ^ 2‖ * ‖Q t ^ 2‖) ≤
    Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖W t ^ 2‖ ^ 2) *
    Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖Q t ^ 2‖ ^ 2) at hcs
  simp only [norm_pow, four] at hcs
  have h4 : (∫ t in 2 * S / 3..3 * S, ‖Q t‖ ^ 4) ≤ 55 * E ^ 2 :=
    selected_fourth_of_divisor_energy _ _ hS hp hprod
  have hroot := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 55), Real.sqrt_sq hE] at hroot
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))) (by positivity)

/-- Ingham's bare fourth moment and the pointwise bound for a short mollifier,
with its length and the logarithm visible separately. -/
theorem short_mollifier_fourth_sqrt_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : ℝ) (D : ℕ) (m : ℕ → ℂ),
      1 ≤ S → (∀ n, 0 < n → n ≤ D → ‖m n‖ ≤ 1) →
      Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t‖ ^ 4) ≤
      K * D * Real.sqrt S * Real.log (3 * S) ^ 2 := by
  obtain ⟨C, hC, hz⟩ := exists_actual_zeta_fourth_moment_bound
  refine ⟨4 * Real.sqrt (3 * C), by positivity, ?_⟩
  intro S D m hS hm
  let z (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  let M := tailPartial m (1 / 2) 0 D
  have hZ : Continuous z := InghamMollifier.continuous_critical_zeta
  have hM : Continuous M := continuous_tailPartial _ _ _ _
  have hHT : 2 * S / 3 ≤ 3 * S := by linarith
  have hbare : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4) ≤
      C * (3 * S) * Real.log (3 * S) ^ 4 :=
    (intervalIntegral.integral_mono_interval (by linarith : (0 : ℝ) ≤ 2 * S / 3) hHT le_rfl
      (Filter.Eventually.of_forall (fun t => show 0 ≤ ‖z t‖ ^ 4 by positivity))
      (hZ.norm.pow 4).continuousOn.intervalIntegrable).trans (hz (3 * S) (by linarith))
  have hM4 (t : ℝ) : ‖M t‖ ^ 4 ≤ (4 * (D : ℝ)) ^ 2 := by
    have h := short_mollifier_sqrt_norm_le m D (by norm_num : (0 : ℝ) ≤ 1) hm t
    calc
      _ ≤ (2 * 1 * Real.sqrt D) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
      _ = (4 * (Real.sqrt D) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg D)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    (∫ t in 2 * S / 3..3 * S, ‖z t * M t‖ ^ 4) ≤
        ∫ t in 2 * S / 3..3 * S, (4 * (D : ℝ)) ^ 2 * ‖z t‖ ^ 4 := by
      apply intervalIntegral.integral_mono_on hHT ((hZ.mul hM).norm.pow 4).continuousOn.intervalIntegrable
        (continuous_const.mul (hZ.norm.pow 4)).continuousOn.intervalIntegrable
      intro t _
      change ‖z t * M t‖ ^ 4 ≤ (4 * (D : ℝ)) ^ 2 * ‖z t‖ ^ 4
      rw [norm_mul, mul_pow, mul_comm (‖z t‖ ^ 4)]
      exact mul_le_mul_of_nonneg_right (hM4 t) (by positivity)
    _ = (4 * (D : ℝ)) ^ 2 * (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * (D : ℝ)) ^ 2 * (C * (3 * S) * Real.log (3 * S) ^ 4) :=
      mul_le_mul_of_nonneg_left hbare (sq_nonneg _)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 3 * C by positivity),
        Real.sq_sqrt (show 0 ≤ S by linarith)]
      ring

/-- Bare-zeta fourth moment on the detector interval with an explicit small power
absorbing the logarithm, uniformly in the height. -/
theorem critical_zeta_fourth_dyadic_small_power :
    ∃ K : ℝ, 0 < K ∧ ∀ S : ℝ, 1 ≤ S → (∫ t in 2 * S / 3..3 * S,
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t)‖ ^ 4) ≤ K * S ^ (10004 / 10000 : ℝ) := by
  obtain ⟨C, hC, hz⟩ := exists_actual_zeta_fourth_moment_bound
  let k : ℝ := 10000 ^ 4 * (3 : ℝ) ^ (4 / 10000 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨3 * C * k, by positivity, ?_⟩
  intro S hS
  have hs : 0 < S := by linarith
  let z (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  have hc : Continuous z := InghamMollifier.continuous_critical_zeta
  have hcomp : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4) ≤ ∫ t in (0 : ℝ)..3 * S, ‖z t‖ ^ 4 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall (fun t => by change 0 ≤ ‖z t‖ ^ 4; positivity))
      (hc.norm.pow 4).continuousOn.intervalIntegrable
  have hlog : Real.log (3 * S) ≤ 10000 * (3 * S) ^ (1 / 10000 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 3 * S)]
    linarith only [Real.add_one_le_exp (Real.log (3 * S) * (1 / 10000 : ℝ))]
  have hpow (x : ℝ) (hx : 0 < x) : (x ^ (1 / 10000 : ℝ)) ^ 4 = x ^ (4 / 10000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hlog4 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 3 * S)) hlog 4
  rw [mul_pow, hpow _ (by positivity), Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hs.le] at hlog4
  have hlog4' : Real.log (3 * S) ^ 4 ≤ k * S ^ (4 / 10000 : ℝ) := by
    simpa [k, mul_assoc] using hlog4
  have he : S * S ^ (4 / 10000 : ℝ) = S ^ (10004 / 10000 : ℝ) := by
    calc
      _ = S ^ (1 : ℝ) * S ^ (4 / 10000 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; norm_num
  calc
    _ ≤ _ := hcomp
    _ ≤ _ := hz (3 * S) (by linarith)
    _ ≤ C * (3 * S) * (k * S ^ (4 / 10000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog4' (by positivity)
    _ = _ := by rw [← he]; ring

/-- With divisor-weighted square energy at most A·S^0.4982 and product indices at
least S, the actual middle-polynomial detector moment saves a power uniformly. -/
theorem sparse_middle_second_of_divisor_energy (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ℝ), 1 ≤ S → ∀ (D : ℕ), (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) →
      ∀ (m a : ℕ → ℂ) (P : Finset ℕ),
      (∀ n, 0 < n → n ≤ D → ‖m n‖ ≤ B) →
      (∀ n ∈ P, n ≠ 0) → (∀ i ∈ P, ∀ j ∈ P, S ≤ (i : ℝ) * (j : ℝ)) →
      (∑ n ∈ P, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) ≤ A * S ^ (4982 / 10000 : ℝ) →
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P a t‖ ^ 2) ≤
        C * S ^ (9994 / 10000 : ℝ) := by
  obtain ⟨K, hK, hz⟩ := critical_zeta_fourth_dyadic_small_power
  refine ⟨(4 * B ^ 2) * (K + 55 * A ^ 2), by positivity, ?_⟩
  intro S hS D hD m a P hm hp hprod hE
  have hs : 0 < S := by linarith
  have hHT : 2 * S / 3 ≤ 3 * S := by linarith
  let z (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  let M := tailPartial m (1 / 2) 0 D
  let Q := selectedCriticalPolynomial P a
  have hc : Continuous z := InghamMollifier.continuous_critical_zeta
  have hM : Continuous M := continuous_tailPartial _ _ _ _
  have hQ : Continuous Q := selectedCriticalPolynomial_continuous _ _
  let L := S ^ (2 / 1000 : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hAY (u v : ℝ) : u ^ 2 * v ^ 2 ≤ L⁻¹ * u ^ 4 + L * v ^ 4 := by
    have he := sq_nonneg (u ^ 2 - L * v ^ 2)
    have hv := mul_nonneg hL.le (mul_nonneg (sq_nonneg u) (sq_nonneg v))
    apply (mul_le_mul_iff_right₀ hL).mp
    field_simp [hL.ne']
    nlinarith only [he, hv]
  have hZQ : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2 * ‖Q t‖ ^ 2) ≤
      L⁻¹ * (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4) + L * (∫ t in 2 * S / 3..3 * S, ‖Q t‖ ^ 4) := by
    calc
      _ ≤ ∫ t in 2 * S / 3..3 * S, L⁻¹ * ‖z t‖ ^ 4 + L * ‖Q t‖ ^ 4 := by
        apply intervalIntegral.integral_mono_on hHT
          ((hc.norm.pow 2).mul (hQ.norm.pow 2)).continuousOn.intervalIntegrable
          ((continuous_const.mul (hc.norm.pow 4)).add (continuous_const.mul (hQ.norm.pow 4))).continuousOn.intervalIntegrable
        intro t _
        exact hAY _ _
      _ = _ := by
        have hi : IntervalIntegrable (fun t => L⁻¹ * ‖z t‖ ^ 4) volume (2 * S / 3) (3 * S) :=
          (continuous_const.mul (hc.norm.pow 4)).continuousOn.intervalIntegrable
        have hj : IntervalIntegrable (fun t => L * ‖Q t‖ ^ 4) volume (2 * S / 3) (3 * S) :=
          (continuous_const.mul (hQ.norm.pow 4)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have energy_nonneg : 0 ≤ ∑ n ∈ P, (n.divisors.card : ℝ) * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hQ4 : (∫ t in 2 * S / 3..3 * S, ‖Q t‖ ^ 4) ≤ 55 * A ^ 2 * S ^ (9964 / 10000 : ℝ) := by
    calc
      _ ≤ _ := selected_fourth_of_divisor_energy P a hs hp hprod
      _ ≤ 55 * (A * S ^ (4982 / 10000 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ energy_nonneg hE 2) (by norm_num)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (S ^ (4982 / 10000 : ℝ)) 2, ← Real.rpow_mul hs.le]
        norm_num <;> ring
  have hleft : L⁻¹ * (K * S ^ (10004 / 10000 : ℝ)) = K * S ^ (9984 / 10000 : ℝ) := by
    dsimp [L]
    rw [← Real.rpow_neg hs.le, mul_left_comm, ← Real.rpow_add hs]; norm_num
  have hright : L * (55 * A ^ 2 * S ^ (9964 / 10000 : ℝ)) ≤ (55 * A ^ 2) * S ^ (9984 / 10000 : ℝ) := by
    have he : L * S ^ (9964 / 10000 : ℝ) = S ^ (9984 / 10000 : ℝ) := by
      dsimp [L]; rw [← Real.rpow_add hs]; norm_num
    rw [mul_left_comm, he]
  have hBnd : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2 * ‖Q t‖ ^ 2) ≤
      (K + 55 * A ^ 2) * S ^ (9984 / 10000 : ℝ) := by
    apply hZQ.trans
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hz S hS) (inv_nonneg.mpr hL.le)).trans hleft.le)
      ((mul_le_mul_of_nonneg_left hQ4 hL.le).trans hright)
  let V := (4 * B ^ 2) * S ^ (1 / 1000 : ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hmsq (t : ℝ) : ‖M t‖ ^ 2 ≤ V := by
    have hmt := short_mollifier_sqrt_norm_le m D hB hm t
    calc
      _ ≤ (2 * B * Real.sqrt D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmt 2
      _ = (4 * B ^ 2) * D := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  calc
    _ ≤ ∫ t in 2 * S / 3..3 * S, V * (‖z t‖ ^ 2 * ‖Q t‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hHT
        (((hc.mul hM).mul hQ).norm.pow 2).continuousOn.intervalIntegrable
        (continuous_const.mul ((hc.norm.pow 2).mul (hQ.norm.pow 2))).continuousOn.intervalIntegrable
      intro t _
      change ‖z t * M t * Q t‖ ^ 2 ≤ V * (‖z t‖ ^ 2 * ‖Q t‖ ^ 2)
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      calc
        _ = ‖M t‖ ^ 2 * (‖z t‖ ^ 2 * ‖Q t‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmsq _) (by positivity)
    _ = V * (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2 * ‖Q t‖ ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ V * ((K + 55 * A ^ 2) * S ^ (9984 / 10000 : ℝ)) := mul_le_mul_of_nonneg_left hBnd hV
    _ = _ := by dsimp [V]; rw [mul_mul_mul_comm, ← Real.rpow_add hs]; norm_num

/-- For prime indices the divisor weight equals two, so the energy condition is a
cardinality condition on arbitrary selected prime coefficients of norm at most one. -/
theorem sparse_prime_middle_mixed_second (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ℝ), 1 ≤ S → ∀ (D : ℕ), (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) →
      ∀ (m a : ℕ → ℂ) (P : Finset ℕ),
      (∀ n, 0 < n → n ≤ D → ‖m n‖ ≤ B) →
      (∀ n ∈ P, n.Prime) → (∀ n ∈ P, ⌊S ^ (53 / 100 : ℝ)⌋₊ < n) →
      (∀ n ∈ P, ‖a n‖ ≤ 1) → (P.card : ℝ) ≤ S ^ (4982 / 10000 : ℝ) →
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P a t‖ ^ 2) ≤
        C * S ^ (9994 / 10000 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := sparse_middle_second_of_divisor_energy 2 B (by norm_num) hB
  refine ⟨C, hC, ?_⟩
  intro S hS D hD m a P hm hP hlo ha hcard
  have hs : 0 < S := by linarith
  have hcut : 0 < S ^ (53 / 100 : ℝ) := by positivity
  apply hb S hS D hD m a P hm (fun i hi => (hP i hi).ne_zero)
  · intro i hi j hj
    have hI := (Nat.floor_lt hcut.le).mp (hlo i hi)
    have hJ := (Nat.floor_lt hcut.le).mp (hlo j hj)
    have hpower : S ≤ S ^ (53 / 100 : ℝ) * S ^ (53 / 100 : ℝ) := by
      rw [← Real.rpow_add hs]
      simpa using Real.rpow_le_rpow_of_exponent_le hS (show (1 : ℝ) ≤ 53 / 100 + 53 / 100 by norm_num)
    exact hpower.trans (mul_le_mul hI.le hJ.le hcut.le (Nat.cast_nonneg i))
  · calc
      _ ≤ ∑ n ∈ P, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hc : i.divisors.card = 2 := by simp [(hP i hi).divisors, (hP i hi).ne_one.symm]
        rw [hc]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2
        norm_num at h1 ⊢
        linarith
      _ = 2 * (P.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by norm_num)

end RiemannResearch.Analysis.InghamInverse
