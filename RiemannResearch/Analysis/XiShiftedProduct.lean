import RiemannResearch.Analysis.InterlacedRealPoles
import RiemannResearch.Analysis.InterlacedXiKernels
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing interlacing products at an imaginary and a real argument

At each pole a, the real part of 1 / (a - iγ) dominates 1 / (a + x) if γ² ≤ ax.
Use the positive partial fractions before estimating the normalizing product.
-/
noncomputable section
namespace RiemannResearch.Analysis.InterlacedXiKernels
open InterlacedRealPoles

theorem ratio_real_shift {a b : ℕ → ℝ} {n : ℕ} (hab : Interlaces a b n)
    (ha : ∀ i < n, 0 < a i) {x γ : ℝ} (hx : 0 < x)
    (hs : ∀ i < n, γ ^ 2 ≤ x * a i) :
    (∏ i ∈ Finset.range n, (x + b i) / (x + a i)) ≤
      (ratioProduct a b n (-((γ : ℂ) * Complex.I))).re := by
  obtain ⟨w,hw,he⟩ := exists_nonnegative_residues a b n hab
  let z : ℂ := -((γ : ℂ) * Complex.I)
  have hr : z.re = 0 := by simp [z, Complex.mul_re]
  have hi : z.im = -γ := by simp [z, Complex.mul_im]
  have hn (v : ℂ) (hv : 0 ≤ v.re) (i : ℕ) (h : i < n) : v + (a i : ℂ) ≠ 0 := by
    intro hzero
    have ht := congrArg Complex.re hzero
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at ht
    linarith only [ht, hv, ha i h]
  have hx' : 0 ≤ (x : ℂ).re := hx.le
  have heq : ratioProduct a b n (x : ℂ) =
      ((∏ i ∈ Finset.range n, (x + b i) / (x + a i) : ℝ) : ℂ) := by
    simp [ratioProduct]
  have hreal := congrArg Complex.re heq
  rw [Complex.ofReal_re] at hreal
  change _ ≤ (ratioProduct a b n z).re
  rw [← hreal, he _ (hn _ hx'), he _ (hn z hr.ge), Complex.add_re,
    Complex.add_re, Complex.re_sum, Complex.re_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i h
  have hpos := ha i (Finset.mem_range.mp h)
  have hp := hw i (Finset.mem_range.mp h)
  have hsq := hs i (Finset.mem_range.mp h)
  rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re, Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, hr, hi, zero_add, zero_mul, zero_div, add_zero, neg_mul_neg]
  have hden : 0 < a i * a i + γ * γ :=
    add_pos_of_pos_of_nonneg (mul_pos hpos hpos) (mul_self_nonneg _)
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hp]

def shiftedFloor (q : ℕ → ℝ) (n : ℕ) (x T : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, ((x + q i + 1 / 2) / (x + q i - 1 / 2)) /
    ((q i + 1 / 2) ^ 2 + T ^ 2)

private theorem factor_floor {x u d γ T : ℝ} (hu : 1 / 2 ≤ u) (hx : 0 < x)
    (hd : 0 ≤ d) (hd' : d < 1 / 2) (ht : γ ^ 2 ≤ T ^ 2)
    (h : T ^ 2 + 1 / 4 ≤ (x - 3 / 2) * u) :
    ((x + u + 1 / 2) / (x + u - 1 / 2)) / ((u + 1 / 2) ^ 2 + T ^ 2) * ((u + d) ^ 2 + γ ^ 2)
      ≤ (x + (u + d)) / (x + (u - d)) := by
  let A := x + u
  have hA : 0 < A := by unfold A; linarith
  have hA' : 0 < A - 1 / 2 := by unfold A; linarith
  have hu' : 0 < u := by linarith
  have h₁ : (u + d) ^ 2 + γ ^ 2 ≤ (u + 1 / 2) ^ 2 + T ^ 2 :=
    add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) 2) ht
  have h₂ : (u + 1 / 2) ^ 2 + T ^ 2 ≤ (A - 1 / 2) * u := by
    unfold A
    linarith only [h]
  have h₃ : 2 * A * ((u + d) ^ 2 + γ ^ 2) ≤ (A + d) * (A - 1 / 2) * (2 * u + 1 / 2 + d) := by
    have he : (u + d) ^ 2 + γ ^ 2 ≤ (A - 1 / 2) * u := by linarith only [h₁,h₂]
    calc
      _ ≤ 2 * A * ((A - 1 / 2) * u) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = A * (A - 1 / 2) * (2 * u) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hd]) hA'.le)
        (by linarith only [hd]) (by positivity) (by positivity)
  rw [← add_assoc x u d, ← add_sub_assoc x u d]
  change ((A + 1 / 2) / (A - 1 / 2)) / ((u + 1 / 2) ^ 2 + T ^ 2)*_ ≤ (A + d) / (A - d)
  have hAd : 0 < A - d := by linarith
  have ht' : 0 < (u + 1 / 2) ^ 2 + T ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ ht' hAd,
    div_mul_eq_mul_div, div_le_iff₀ hA']
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hd'.le)
  have h₅ := mul_le_mul_of_nonneg_left ht (show 0 ≤ (A + d) * (A - 1 / 2) by positivity)
  linarith only [h₄,h₅]

/-- A uniform lower bound retaining the interlacing ratio at a real shift. -/
theorem shiftedFloor_le {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {d γ x T : ℝ} (hd : |d| < 1 / 2) (hx : 0 < x) (ht : γ ^ 2 ≤ T ^ 2)
    (hs : ∀ i < n, T ^ 2 ≤ x * (q i - 1 / 2))
    (hf : ∀ i < n, T ^ 2 + 1 / 4 ≤ (x - 3 / 2) * q i) :
    shiftedFloor q n x T ≤ (resolventProduct q n d γ).re := by
  have he : (resolventProduct q n d γ).re = (resolventProduct q n |d| γ).re := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, product_neg_displacement, Complex.conj_re]
  let a := fun i => q i - |d|
  let b := fun i => q i + |d|
  have ha (i : ℕ) (hi : i < n) : 0 < a i := by
    unfold a
    linarith only [hq.1 i hi,hd]
  have hab : Interlaces a b n := by
    constructor
    · intro i _
      dsimp [a,b]
      linarith only [abs_nonneg d]
    · intro i j hij hj
      dsimp [a,b]
      constructor <;> linarith only [hq.2 i j hij hj, hd]
  have hr := ratio_real_shift hab ha hx (γ := γ) (fun i hi =>
    (ht.trans (hs i hi)).trans (mul_le_mul_of_nonneg_left (by unfold a; linarith) hx.le))
  have hd' : |(|d|)| < 1 / 2 := by rwa [abs_abs]
  have hp := denominator_pos hq hd' γ
  rw [he, product_eq_ratio hq hd' γ, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← div_eq_mul_inv, le_div_iff₀ hp]
  apply le_trans _ hr
  unfold shiftedFloor denominatorProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    have hu := hq.1 i (Finset.mem_range.mp hi)
    have hpos : 0 < q i := by linarith
    have hm : 0 < x + q i - 1 / 2 := by linarith
    positivity
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact factor_floor (hq.1 i h) hx (abs_nonneg _) hd ht (hf i h)


/-- Loss from the diagonal squares and all unordered cross terms. -/
def phaseLoss (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((∑ i ∈ Finset.range n, b i)^2 + ∑ i ∈ Finset.range n, (b i)^2) / 2

private theorem phase_aux (t b : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, |t i| ≤ b i) :
    let P := ∏ i ∈ Finset.range n, (1 - (t i : ℂ) * Complex.I)⁻¹
    ‖P‖ ≤ 1 ∧ |P.im| ≤ ∑ i ∈ Finset.range n, b i ∧ 1 - phaseLoss b n ≤ P.re := by
  induction n with
  | zero => simp [phaseLoss]
  | succ n ih =>
    obtain ⟨hn, hi, hr⟩ := ih (fun i hi => h i (by omega))
    let P := ∏ i ∈ Finset.range n, (1 - (t i : ℂ) * Complex.I)⁻¹
    let z := 1 - (t n : ℂ) * Complex.I
    let W := P * z⁻¹
    let S := ∑ i ∈ Finset.range n, b i
    have hz : z.re = 1 := by simp [z]
    have hj : z.im = -t n := by simp [z]
    have hzn : 1 ≤ ‖z‖ := by simpa only [hz] using Complex.re_le_norm z
    have hne : z ≠ 0 := fun he => by simp [he] at hz
    have he : W * z = P := by simp [W, hne]
    have hw : ‖W‖ ≤ 1 := by
      change ‖P‖ ≤ 1 at hn
      rw [← he, norm_mul] at hn
      exact (le_mul_of_one_le_right (norm_nonneg W) hzn).trans hn
    have hI := congrArg Complex.im he
    have hR := congrArg Complex.re he
    simp only [Complex.mul_im, hj, hz, mul_one] at hI
    simp only [Complex.mul_re, hj, hz, mul_one] at hR
    have hb := h n (Nat.lt_succ_self n)
    have hwI : |W.im| ≤ S + b n := by
      calc
        _ = |P.im + W.re * t n| := by congr 1; linarith only [hI]
        _ ≤ |P.im| + |W.re * t n| := abs_add_le _ _
        _ ≤ S + b n := by
          rw [abs_mul]
          exact add_le_add hi ((mul_le_of_le_one_left (abs_nonneg _)
            ((Complex.abs_re_le_norm W).trans hw)).trans hb)
    dsimp only
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨hw, hwI, ?_⟩
    change 1 - phaseLoss b (n+1) ≤ W.re
    have hcross : W.im * t n ≤ (S + b n) * b n := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hwI hb (abs_nonneg _) ((abs_nonneg _).trans hwI)
    have hl : phaseLoss b (n+1) = phaseLoss b n + (S + b n) * b n := by
      unfold phaseLoss S
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    change 1 - phaseLoss b n ≤ P.re at hr
    linarith only [hl,hr,hcross,hR]

/-- Real floor for a product with separately bounded imaginary-to-real
ratios. No pole spacing or common shift is needed. -/
theorem phase_floor {q b : ℕ → ℝ} {n : ℕ} {d γ T K : ℝ}
    (ht : γ^2 ≤ T^2) (hk : 0 ≤ K) (hl : K ≤ 1 - phaseLoss b n)
    (ha : ∀ i < n, 0 < q i ^ 2 + γ^2 - d^2)
    (hb : ∀ i < n, |2*d*γ| ≤ b i * (q i ^ 2 + γ^2 - d^2)) :
    K / denominatorProduct q n 0 T ≤ (resolventProduct q n d γ).re := by
  let A := fun i => q i ^ 2 + γ^2 - d^2
  let t := fun i => 2*d*γ / A i
  have h : ∀ i < n, |t i| ≤ b i := by
    intro i hi
    unfold t
    rw [abs_div, abs_of_pos (show 0 < A i from ha i hi)]
    exact (div_le_iff₀ (ha i hi)).mpr (hb i hi)
  have e : (∏ i ∈ Finset.range n, (1 - (t i : ℂ) * Complex.I)⁻¹) =
      resolventProduct q n d γ * (↑(∏ i ∈ Finset.range n, A i) : ℂ) := by
    unfold resolventProduct
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hn : (A i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i (Finset.mem_range.mp hi)).ne'
    have hp : 1 - (t i : ℂ) * Complex.I =
        ((q i : ℂ)^2 - spectralPoint d γ) / (A i : ℂ) := by
      apply (eq_div_iff hn).mpr
      unfold t spectralPoint
      push_cast
      rw [sub_mul, one_mul, mul_right_comm (_ / _ : ℂ) Complex.I, div_mul_cancel₀ _ hn]
      unfold A
      push_cast
      rw [add_sq (d : ℂ) _, mul_pow (γ : ℂ) Complex.I, Complex.I_sq]
      ring
    rw [hp, inv_div, div_eq_mul_inv, mul_comm]
  have hK := hl.trans (phase_aux t b n h).2.2
  rw [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hK
  have hpos : 0 < ∏ i ∈ Finset.range n, A i :=
    Finset.prod_pos fun i hi => ha i (Finset.mem_range.mp hi)
  have hle : (∏ i ∈ Finset.range n, A i) ≤ denominatorProduct q n 0 T := by
    apply Finset.prod_le_prod (fun i hi => (ha i (Finset.mem_range.mp hi)).le)
    intro i _
    simp only [add_zero]
    linarith only [ht, sq_nonneg d]
  exact (div_le_div_of_nonneg_left hk hpos hle).trans ((div_le_iff₀ hpos).mpr hK)

#print axioms phase_floor
#print axioms shiftedFloor_le
end RiemannResearch.Analysis.InterlacedXiKernels
