import RiemannResearch.Analysis.InterlacedRealPoles
import RiemannResearch.Analysis.InterlacedXiKernels
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

/-- The imaginary part contributes an exact remainder at each step. -/
theorem product_step_identities {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n+1))
    {d : ℝ} (hd : |d| < 1/2) (γ : ℝ) :
    (resolventProduct q n d γ).re =
      ((q n)^2 + γ^2 - d^2) * (resolventProduct q (n+1) d γ).re +
        2*d*γ * (resolventProduct q (n+1) d γ).im ∧
    ((q n)^2 + γ^2 - d^2) * (resolventProduct q (n+1) d γ).im =
      (resolventProduct q n d γ).im + 2*d*γ * (resolventProduct q (n+1) d γ).re := by
  let w : ℂ := (q n : ℂ)^2 - spectralPoint d γ
  have hr : w.re = (q n)^2 + γ^2 - d^2 := by
    dsimp [w]
    rw [spectralPoint_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have hi : w.im = -(2*d*γ) := by
    dsimp [w]
    rw [spectralPoint_im, ← Complex.ofReal_pow, Complex.ofReal_im, zero_sub]
  have hw : w ≠ 0 := by
    have h := hq.1 n (Nat.lt_succ_self _)
    have h₁ := abs_lt.mp hd
    have hp : 0 < w.re := by
      rw [hr]
      nlinarith only [mul_pos (show 0 < q n - d by linarith)
        (show 0 < q n + d by linarith), sq_nonneg γ]
    intro e
    rw [e, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have he : resolventProduct q n d γ = resolventProduct q (n+1) d γ * w := by
    simp only [resolventProduct, Finset.prod_range_succ]
    change resolventProduct q n d γ = (resolventProduct q n d γ * w⁻¹) * w
    rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
  rw [he, Complex.mul_re, Complex.mul_im, hr, hi]
  constructor <;> ring

/-- A quantitative sector estimate. Each earlier pole contributes even after
the next resolvent is inserted. -/
theorem product_im_gain {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {d γ T : ℝ} (hd : |d| < 1/2) (ht : γ^2 ≤ T^2) :
    (2*d*γ)^2 * (∑ i ∈ Finset.range n, 1 / ((q i)^2 + T^2)) *
      (resolventProduct q n d γ).re ≤ 2*d*γ * (resolventProduct q n d γ).im := by
  induction n with
  | zero => simp [resolventProduct]
  | succ n ih =>
    let A := (q n)^2 + γ^2 - d^2
    let x := 2*d*γ
    let P := resolventProduct q n d γ
    let Q := resolventProduct q (n+1) d γ
    let S := ∑ i ∈ Finset.range n, 1 / ((q i)^2 + T^2)
    have h := hq.1 n (Nat.lt_succ_self _)
    have h₁ := abs_lt.mp hd
    have ha : 0 < A := by
      unfold A
      nlinarith only [mul_pos (show 0 < q n - d by linarith)
        (show 0 < q n + d by linarith), sq_nonneg γ]
    have hb : A ≤ (q n)^2 + T^2 := by unfold A; linarith [sq_nonneg d]
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    have hq₀ : 0 ≤ Q.re :=
      (div_nonneg zero_le_one (denominator_pos hq (d := |d|)
        (by simpa only [abs_abs] using hd) γ).le).trans (product_sector hq hd γ).1
    have hp : Q.re * A ≤ P.re := (le_div_iff₀ ha).mp (product_re_upper_step hq hd γ)
    have hprev : x^2 * S * (Q.re * A) ≤ x * P.im :=
      (mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg x) hs)).trans
        (ih (hq.of_le (Nat.le_succ n)))
    have hu : 1 / ((q n)^2 + T^2) * A ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_one (ha.trans_le hb)).mpr hb
    have hlast := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg x) hq₀)
    have hi : A * Q.im = P.im + x * Q.re := (product_step_identities hq hd γ).2
    rw [Finset.sum_range_succ]
    change x^2 * (S + 1 / ((q n)^2 + T^2)) * Q.re ≤ x * Q.im
    apply le_of_mul_le_mul_left _ ha
    rw [mul_left_comm A x, hi]
    linarith only [hprev, hlast]

/-- The phase loss is quadratic in the displacement. -/
theorem phaseLoss_scale (b : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    phaseLoss (fun i => z * b i) n = z^2 * phaseLoss b n := by
  unfold phaseLoss
  simp only [mul_pow, ← Finset.mul_sum]
  ring

private theorem gain_chord {R M y K B : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hm : 0 ≤ M) (hk : K ≤ 1) (hb : B ≤ R) (hb' : B ≤ (R+M)*K) :
    B ≤ (R+y*M)*(1-y*(1-K)) := by
  have h := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy'))
    (mul_nonneg hm (sub_nonneg.mpr hk))
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hy'),
    mul_le_mul_of_nonneg_left hb' hy, h]

/-- Lower bound for the signed residual throughout a shell, keeping the
imaginary gain and the phase loss at the same displacement. -/
theorem phase_residual_gain {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n+1))
    {d γ L T G S K B : ℝ} (hd : |d| < 1/2) (hl : L^2 ≤ γ^2) (ht : γ^2 ≤ T^2)
    (hT : 0 ≤ T) (hL : 1/4 < L^2) (hg : G^2 ≤ L^2)
    (hs : 0 ≤ S) (hs' : S ≤ ∑ i ∈ Finset.range (n+1), 1 / ((q i)^2 + T^2))
    (hm : 1/4 ≤ L^2*S) (hk : 0 ≤ K) (hk' : K ≤ 1)
    (hphase : K ≤ 1 - phaseLoss (fun i => T / ((q i)^2 + L^2 - 1/4)) (n+1))
    (hb : B ≤ L^2-G^2) (hb' : B ≤ (L^2-G^2+(L^2*S-1/4))*K) :
    B / denominatorProduct q (n+1) 0 T ≤
      (resolventProduct q n d γ).re -
        ((q n)^2+G^2)*(resolventProduct q (n+1) d γ).re := by
  let y := 4*d^2
  let R := L^2-G^2
  let M := L^2*S-1/4
  let b := fun i => T / ((q i)^2 + L^2 - 1/4)
  let Q := resolventProduct q (n+1) d γ
  have hd₂ : d^2 ≤ 1/4 := by
    have h := abs_lt.mp hd
    nlinarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := by unfold y; linarith
  have hM : 0 ≤ M := sub_nonneg.mpr hm
  have hp : 0 ≤ 1-y*(1-K) := by
    nlinarith only [hy', mul_nonneg hy hk]
  have hden := denominator_pos hq (d := 0) (by norm_num) T
  have hfloor : (1-y*(1-K)) / denominatorProduct q (n+1) 0 T ≤ Q.re := by
    apply phase_floor (b := fun i => (2*|d|)*b i) ht hp
    · rw [phaseLoss_scale, mul_pow, sq_abs]
      change K ≤ 1 - phaseLoss b (n+1) at hphase
      unfold y
      linarith only [mul_le_mul_of_nonneg_left hphase (sq_nonneg d)]
    · intro i _
      linarith only [hl, hd₂, hL, sq_nonneg (q i)]
    · intro i _
      have hγ : |γ| ≤ T := le_of_sq_le_sq (by rw [sq_abs]; exact ht) hT
      have hpos : 0 < (q i)^2 + L^2 - 1/4 := by linarith [sq_nonneg (q i)]
      have hmul : b i * ((q i)^2 + L^2 - 1/4) = T := div_mul_cancel₀ _ hpos.ne'
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc (2*|d|)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hγ.trans hmul.ge).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hl,hd₂]) (div_nonneg hT hpos.le))
  have hq₀ : 0 ≤ Q.re := (div_nonneg hp hden.le).trans hfloor
  have hgain : y*L^2*S*Q.re ≤ 2*d*γ*Q.im := by
    apply le_trans _ (product_im_gain hq hd ht)
    apply mul_le_mul_of_nonneg_right _ hq₀
    have hsq : y*L^2 ≤ (2*d*γ)^2 := by
      unfold y
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg d)]
    exact mul_le_mul hsq hs' hs (sq_nonneg _)
  have he : (resolventProduct q n d γ).re =
      ((q n)^2+γ^2-d^2)*Q.re + 2*d*γ*Q.im := (product_step_identities hq hd γ).1
  calc
    _ ≤ (R+y*M)*(1-y*(1-K)) / denominatorProduct q (n+1) 0 T :=
      div_le_div_of_nonneg_right (gain_chord hy hy' hM hk' hb hb') hden.le
    _ ≤ (R+y*M)*Q.re := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfloor (add_nonneg (sub_nonneg.mpr hg) (mul_nonneg hy hM))
    _ ≤ _ := by
      change (R+y*M)*Q.re ≤ (resolventProduct q n d γ).re - ((q n)^2+G^2)*Q.re
      unfold R M y
      unfold y at hgain
      linarith only [he, hgain, mul_le_mul_of_nonneg_right hl hq₀]

/-- First-order denominator gain from lowering the ordinate. -/
theorem denominator_gain {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    {γ T : ℝ} (ht : γ^2 ≤ T^2) :
    (1 + (T^2-γ^2)*(∑ i ∈ Finset.range n, 1 / ((q i)^2+T^2))) *
        denominatorProduct q n 0 γ ≤ denominatorProduct q n 0 T := by
  induction n with
  | zero => simp [denominatorProduct]
  | succ n ih =>
    let Δ := T^2-γ^2
    let S := ∑ i ∈ Finset.range n, 1 / ((q i)^2+T^2)
    let A := (q n)^2+γ^2
    let U := (q n)^2+T^2
    have h₀ := hq.of_le (Nat.le_succ n)
    have hp := denominator_pos h₀ (d := 0) (by norm_num) γ
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht
    have hS : 0 ≤ S := by
      unfold S
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hq' : 0 < q n := lt_of_lt_of_le (by norm_num) (hq.1 n (Nat.lt_succ_self n))
    have hu : 0 < U := add_pos_of_pos_of_nonneg (sq_pos_of_pos hq') (sq_nonneg _)
    have he : U = A + Δ := by unfold U A Δ; ring
    have hr : 1 / U * A ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_one hu).mpr (by linarith only [he,hΔ])
    have step : (1+Δ*(S+1/U))*A ≤ (1+Δ*S)*U := by
      rw [he] at hr ⊢
      linarith only [mul_le_mul_of_nonneg_left hr hΔ, mul_nonneg (sq_nonneg Δ) hS]
    have recD (t : ℝ) : denominatorProduct q (n+1) 0 t =
        denominatorProduct q n 0 t * ((q n)^2+t^2) := by
      simp only [denominatorProduct, Finset.prod_range_succ, add_zero]
    rw [Finset.sum_range_succ, recD γ, recD T]
    change (1+Δ*(S+1/U))*(denominatorProduct q n 0 γ * A) ≤ denominatorProduct q n 0 T * U
    rw [mul_left_comm _ (denominatorProduct q n 0 γ) A]
    change denominatorProduct q n 0 γ * ((1+Δ*(S+1/U))*A) ≤ denominatorProduct q n 0 T * U
    refine (mul_le_mul_of_nonneg_left step hp.le).trans ?_
    rw [← mul_assoc, mul_comm (denominatorProduct q n 0 γ)]
    exact mul_le_mul_of_nonneg_right (ih h₀) hu.le

theorem phase_residual_endpoint {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n+1))
    {d γ L T G S K B : ℝ} (hd : |d| < 1/2) (hl : L^2 ≤ γ^2) (ht : γ^2 ≤ T^2)
    (hT : 0 ≤ T) (hL : 1/4 < L^2) (hg : G^2 ≤ L^2)
    (hs : 0 ≤ S) (hs' : S ≤ ∑ i ∈ Finset.range (n+1), 1 / ((q i)^2 + T^2))
    (hm : 1/4 ≤ L^2*S) (hk : 0 ≤ K) (hk' : K ≤ 1)
    (hphase : K ≤ 1 - phaseLoss (fun i => T / ((q i)^2 + L^2 - 1/4)) (n+1))
    (hb : B ≤ T^2-G^2) (hb' : B ≤ (T^2-G^2+(L^2*S-1/4))*K)
    (hpos : T^2-L^2 ≤ B) (hc : 1 ≤ (B-(T^2-L^2))*S) :
    B / denominatorProduct q (n+1) 0 T ≤
      (resolventProduct q n d γ).re -
        ((q n)^2+G^2)*(resolventProduct q (n+1) d γ).re := by
  let Δ := T^2-γ^2
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht
  have hx : B-(T^2-L^2) ≤ B-Δ := by unfold Δ; linarith
  have hB := (sub_nonneg.mpr hpos).trans hx
  have hdγ := denominator_pos hq (d := 0) (by norm_num) γ
  have hdT := denominator_pos hq (d := 0) (by norm_num) T
  have gain : (1+Δ*S) * denominatorProduct q (n+1) 0 γ ≤ denominatorProduct q (n+1) 0 T :=
    (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left hs' hΔ)) hdγ.le).trans
      (denominator_gain hq ht)
  have hcoef : B ≤ (B-Δ)*(1+Δ*S) := by
    linarith only [mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_right hx hs)) hΔ]
  have hdiv : B / denominatorProduct q (n+1) 0 T ≤
      (B-Δ) / denominatorProduct q (n+1) 0 γ := by
    apply (div_le_div_iff₀ hdT hdγ).mpr
    refine (mul_le_mul_of_nonneg_right hcoef hdγ.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left gain hB
  have hγ : |γ| ≤ T := le_of_sq_le_sq (by rw [sq_abs]; exact ht) hT
  have hsγ : S ≤ ∑ i ∈ Finset.range (n+1), 1 / ((q i)^2 + |γ|^2) := by
    simp only [sq_abs]
    refine hs'.trans (Finset.sum_le_sum fun i _ => ?_)
    exact one_div_le_one_div_of_le (by linarith [sq_nonneg (q i)]) (by linarith)
  let a := fun i => |γ| / ((q i)^2 + γ^2 - 1/4)
  let b := fun i => T / ((q i)^2 + L^2 - 1/4)
  have ha (i : ℕ) : 0 ≤ a i := div_nonneg (abs_nonneg _) (by linarith [sq_nonneg (q i)])
  have hab (i : ℕ) : a i ≤ b i := by
    unfold a b
    exact (div_le_div_of_nonneg_right hγ (by linarith [sq_nonneg (q i)])).trans
      (div_le_div_of_nonneg_left hT (by linarith [sq_nonneg (q i)]) (by linarith))
  have hph : phaseLoss a (n+1) ≤ phaseLoss b (n+1) := by
    unfold phaseLoss
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i)
      (Finset.sum_le_sum fun i _ => hab i) 2)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (hab i) 2)
  have hres := phase_residual_gain hq hd (L := γ) (T := |γ|) (G := G)
    (B := B-Δ) le_rfl (sq_abs γ).ge (abs_nonneg _) (hL.trans_le hl)
    (hg.trans hl) hs hsγ (hm.trans (mul_le_mul_of_nonneg_right hl hs)) hk hk'
    (hphase.trans (sub_le_sub_left hph 1)) (by unfold Δ; linarith)
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hs) hk
      have h2 := mul_le_mul_of_nonneg_left hk' hΔ
      unfold Δ at h2 ⊢
      linarith only [hb',h1,h2])
  have de : denominatorProduct q (n+1) 0 |γ| = denominatorProduct q (n+1) 0 γ := by
    simp only [denominatorProduct, sq_abs]
  rw [de] at hres
  exact hdiv.trans hres

theorem phase_floor_all_heights {q : ℕ → ℝ} {n : ℕ} {d γ T K : ℝ}
    (hq : ∀ i < n, 1/2 < q i) (hd : |d| < 1/2) (ht : γ^2 ≤ T^2)
    (hk : 0 ≤ K) (hl : K ≤ 1 - phaseLoss (fun i => 1 / (2*q i-1)) n) :
    K / denominatorProduct q n 0 T ≤ (resolventProduct q n d γ).re := by
  have h₂ : d^2 ≤ 1/4 := by
    have h := abs_lt.mp hd
    nlinarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  apply phase_floor ht hk hl
  · intro i hi
    nlinarith only [hq i hi, h₂, sq_nonneg γ]
  intro i hi
  have hp : 0 < 2*q i-1 := by linarith [hq i hi]
  have he : |2*d*γ| ≤ |γ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hd])
  refine he.trans ?_
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
  nlinarith only [sq_nonneg (q i-1/2-|γ|), hq i hi, sq_abs γ, h₂]

#print axioms denominator_gain
#print axioms phase_residual_endpoint
#print axioms phase_floor_all_heights

#print axioms product_im_gain
#print axioms phase_residual_gain

#print axioms phase_floor
#print axioms shiftedFloor_le
end RiemannResearch.Analysis.InterlacedXiKernels
