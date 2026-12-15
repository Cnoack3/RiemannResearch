import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunProgressions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Separation of two distinct sampling strides

Clear both denominators before taking the quadratic norm. The lower
bound is uniform over integer coefficients at fixed valuations.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimeRuns

private theorem norm_floor (A B : ℤ) (h : (A : ℝ) + B * Real.sqrt 2 ≠ 0) :
    1 ≤ |(A : ℝ) + B * Real.sqrt 2| * |(A : ℝ) - B * Real.sqrt 2| := by
  have hn : (A : ℝ) - B * Real.sqrt 2 ≠ 0 := by
    intro he
    by_cases hb : B = 0
    · simp [hb] at he h
      exact h he
    apply irrational_sqrt_two
    refine ⟨(A : ℚ) / B, ?_⟩
    push_cast
    apply (div_eq_iff (show (B : ℝ) ≠ 0 by exact_mod_cast hb)).mpr
    linarith
  have hid : ((A : ℝ) + B * Real.sqrt 2) * (A - B * Real.sqrt 2) =
      ((A^2 - 2*B^2 : ℤ) : ℝ) := by
    push_cast
    rw [← sq_sub_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hz := mul_ne_zero h hn
  rw [hid] at hz
  have hi : A^2 - 2*B^2 ≠ (0 : ℤ) := by exact_mod_cast hz
  rw [← abs_mul, hid]
  have hp := abs_pos.mpr hi
  exact_mod_cast (show (1 : ℤ) ≤ |A^2 - 2*B^2| by omega)

/-- A quadratic irrational ratio separates the strides at reciprocal
coefficient scale. -/
theorem stride_separation {v w : ℕ} (hne : v ≠ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℤ, a ≠ 0 →
      1 ≤ |(a : ℝ) * stride v - b * stride w| * ((|(a : ℝ)| + |(b : ℝ)|) * C) := by
  let V : ℤ := v + 2
  let W : ℤ := w + 2
  let D : ℝ := (V : ℝ) * W
  let P (i : ℕ) : ℤ := 2 ^ (i+1)
  let X := (P v : ℝ) * W * ((V : ℝ) - Real.sqrt 2)
  let Y := (P w : ℝ) * V * ((W : ℝ) - Real.sqrt 2)
  have hd : 0 < D := by unfold D V W; positivity
  let C := |X| + |Y| + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨D*C, mul_pos hd hc, ?_⟩
  intro a b ha
  let A : ℤ := (a * P v - b * P w) * V * W
  let B : ℤ := a * P v * W - b * P w * V
  have he : (A : ℝ) + B * Real.sqrt 2 =
      ((a : ℝ) * stride v - b * stride w) * D := by
    unfold A B D V W P stride
    push_cast
    field_simp
    <;> ring
  have he' : (A : ℝ) - B * Real.sqrt 2 = (a : ℝ) * X - b * Y := by
    unfold A B X Y
    push_cast
    ring
  have hn : (A : ℝ) + B * Real.sqrt 2 ≠ 0 := by
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h => hne (stride_int_unique ha h))) hd.ne'
  have h := norm_floor A B hn
  rw [he,he',abs_mul,abs_of_pos hd] at h
  have hb : |(a : ℝ) * X - b * Y| ≤ (|(a : ℝ)| + |(b : ℝ)|) * C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (a : ℝ) X, abs_mul (b : ℝ) Y, add_mul]
    have hx : |X| ≤ C := by unfold C; linarith only [abs_nonneg Y]
    have hy : |Y| ≤ C := by unfold C; linarith only [abs_nonneg X]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  exact h.trans ((mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) hd.le)).trans_eq
    (by ring))

private theorem coeff_bound {q m x E : ℝ} (hE : 1 ≤ E) (hq : |q| ≤ E)
    (hx : |x| + 1 ≤ E) (hm : |q * x - m| * E ^ 7 < 1 / 4) : |m| ≤ E^2 := by
  have h := le_mul_of_one_le_right (abs_nonneg (q*x-m)) (one_le_pow₀ hE (n := 7))
  have h' := abs_sub (q*x) (q*x-m)
  rw [sub_sub_cancel,abs_mul] at h'
  linarith only [hE,h,hm,h',mul_le_mul_of_nonneg_right hq (abs_nonneg x),
    mul_le_mul_of_nonneg_left hx (zero_le_one.trans hE)]

/-- No simultaneous approximants at two distinct strides within
a common denominator box, with a fixed power saving. -/
theorem no_joint_approx {v w : ℕ} (hne : v ≠ w) (x : ℝ) :
    ∃ K : ℝ, ∀ E : ℝ, K ≤ E → ∀ q p m n : ℤ,
      q ≠ 0 → n ≠ 0 → |(q : ℝ)| ≤ E → |(p : ℝ)| ≤ E →
      |q * (stride v * x) - (m : ℝ)| * E^7 < 1 / 4 →
      |p * (stride w * x) - (n : ℝ)| * E^7 < 1 / 4 → False := by
  obtain ⟨C,hC,hsep⟩ := stride_separation hne
  refine ⟨max (max 2 C) (max (max |stride v| |stride w|)
    (max (|stride v*x|+1) (|stride w*x|+1))), ?_⟩
  intro E hE q p m n hq hn hq' hp' hm' hn'
  simp only [max_le_iff] at hE
  obtain ⟨⟨he,hc⟩,⟨hv,hw⟩,hx,hy⟩ := hE
  have he' : 1 ≤ E := by linarith
  have hp := hC.trans_le hc
  have hm := coeff_bound he' hq' hx hm'
  have hn'' := coeff_bound he' hp' hy hn'
  have h := hsep (q*n) (p*m) (mul_ne_zero hq hn)
  push_cast at h
  let t := (q : ℝ)*n*stride v - (p : ℝ)*m*stride w
  have hb : 1 ≤ |t| * E^5 := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (add_le_add (mul_le_mul hq' hn'' (abs_nonneg _) hp.le)
      (mul_le_mul hp' hm (abs_nonneg _) hp.le)) hc hC.le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ E^4 by positivity)]
  have ht : |t| * E^7 ≤ E^2 * (1 / 4) + E^2 * (1 / 4) := by
    have aux (a b : ℝ) (ha : |a| ≤ E) (hb : |b| ≤ E)
        (e : ℝ) (he : |e| * E^7 < 1 / 4) : |a*b*e| * E^7 ≤ E^2 * (1 / 4) := by
      rw [abs_mul, abs_mul, mul_assoc (|a| * |b|), sq]
      exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hp.le) he.le
        (by positivity) (by positivity)
    unfold t
    rw [show (q : ℝ)*n*stride v - (p : ℝ)*m*stride w =
      (p : ℝ)*stride w*(q*(stride v*x)-m) - (q : ℝ)*stride v*(p*(stride w*x)-n) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ E^7)).trans ?_
    rw [add_mul]
    exact add_le_add (aux _ _ hp' hw _ hm') (aux _ _ hq' hv _ hn')
  linarith only [ht, mul_le_mul_of_nonneg_right hb (sq_nonneg E), sq_pos_of_pos hp]

#print axioms stride_separation
#print axioms no_joint_approx
end RiemannResearch.Analysis.PrimeRuns
