import RiemannResearch.Analysis.OrdinateJacobi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Perturbing finite Jacobi continued fractions

Source: user's question on tridiagonal Guinand stability, 28 December 2026.
At z = x - iη the continued fraction uses the squared edges themselves.
The estimate is independent of depth and remains valid at a zero edge.
Index j + 1 labels the edge between rows j and j + 1.
-/
noncomputable section
namespace RiemannResearch.Analysis.OrdinateJacobi

def pole (x η : ℝ) : ℂ := ⟨x, - η⟩

def denom (x η a b : ℝ) (u : ℂ) : ℂ := pole x η - a - b * u

def cf (D : Data) (x η : ℝ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | k+1, j => (denom x η (D.a j) (D.b (j + 1)) (cf D x η k (j + 1)))⁻¹

def Edges (D : Data) := ∀ j, 0 ≤ D.b (j + 1)

structure CloseRows (J K : Data) (a b : ℝ) : Prop where
  left : Edges J
  right : Edges K
  diag : ∀ j, |J.a j - K.a j| ≤ a
  edge : ∀ j, |J.b (j + 1) - K.b (j + 1)| ≤ b

variable {x η a b s : ℝ} {J K : Data}

theorem denom_im (x η a b : ℝ) (u : ℂ) :
    (denom x η a b u).im = -(η + b * u.im) := by
  simp [denom,pole]
  ring

theorem denom_lower (x a : ℝ) (hη : 0 < η) (hb : 0 ≤ b) {u : ℂ} (hu : 0 ≤ u.im) :
    η ≤ ‖denom x η a b u‖ := by
  have h := Complex.abs_im_le_norm (denom x η a b u)
  rw [denom_im, abs_neg, abs_of_nonneg (by positivity)] at h
  exact (le_add_of_nonneg_right (mul_nonneg hb hu)).trans h

theorem inv_im_eq (x η a b : ℝ) (u : ℂ) :
    ((denom x η a b u)⁻¹).im = ‖(denom x η a b u)⁻¹‖ ^ 2 * (η + b * u.im) := by
  rw [Complex.inv_im, denom_im, neg_neg, norm_inv, inv_pow, Complex.sq_norm]
  ring

theorem cf_bounds (hJ : Edges J) (x : ℝ) (hη : 0 < η) (k j : ℕ) :
    0 ≤ (cf J x η k j).im ∧ ‖cf J x η k j‖ ≤ η⁻¹ := by
  induction k generalizing j with
  | zero => simp [cf,hη.le]
  | succ k ih =>
    have hu := (ih (j + 1)).1
    rw [cf]
    constructor
    · rw [inv_im_eq]
      exact mul_nonneg (sq_nonneg _) (add_nonneg hη.le (mul_nonneg (hJ j) hu))
    · rw [norm_inv]
      exact inv_anti₀ hη (denom_lower _ _ hη (hJ j) hu)

private theorem edge_change {c d : ℝ} {u v : ℂ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : |c - d| ≤ b) (hu : ‖u‖ ≤ η⁻¹) (hv : ‖v‖ ≤ η⁻¹) :
    ‖(c : ℂ) * u - d * v‖ ≤ b * η⁻¹ + min c d * ‖u - v‖ := by
  rcases le_total c d with h|h
  · rw [min_eq_left h, show (c : ℂ) * u - d * v =
        ((c : ℂ) - d) * v + c * (u - v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc]
    exact add_le_add (mul_le_mul he hv (norm_nonneg _) ((abs_nonneg _).trans he)) le_rfl
  · rw [min_eq_right h, show (c : ℂ) * u - d * v =
        ((c : ℂ) - d) * u + d * (u - v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd]
    exact add_le_add (mul_le_mul he hu (norm_nonneg _) ((abs_nonneg _).trans he)) le_rfl

private theorem denom_change (h : CloseRows J K a b) (hη : 0 < η)
    (hcost : a + b * η⁻¹ ≤ s * η) (x : ℝ) (k j : ℕ) :
    let u := cf J x η k (j + 1)
    let v := cf K x η k (j + 1)
    ‖denom x η (J.a j) (J.b (j + 1)) u - denom x η (K.a j) (K.b (j + 1)) v‖ ≤
      s * η + min (J.b (j + 1)) (K.b (j + 1)) * ‖u - v‖ := by
  intro u v
  unfold denom
  rw [show pole x η - (J.a j : ℂ) - (J.b (j + 1) : ℂ) * u -
      (pole x η - K.a j - (K.b (j + 1) : ℂ) * v) =
      -(((J.a j - K.a j : ℝ) : ℂ) + ((J.b (j + 1) : ℂ) * u - K.b (j + 1) * v)) by
        push_cast; ring, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  have he := edge_change (h.left j) (h.right j) (h.edge j)
    (cf_bounds h.left x hη k (j + 1)).2 (cf_bounds h.right x hη k (j + 1)).2
  exact (add_le_add (h.diag j) he).trans (by rw [← add_assoc]; exact add_le_add hcost le_rfl)

private theorem weighted_step {c d p q U V E : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hu : 0 ≤ U) (hv : 0 ≤ V) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ih : 2 * p * q * E ≤ s * (p ^ 2 * U + q ^ 2 * V)) :
    2 * p * q * (s * η + min c d * E) ≤
      s * (p ^ 2 * (η + c * U) + q ^ 2 * (η + d * V)) := by
  have hi := mul_le_mul_of_nonneg_left ih (le_min hc hd)
  have h1 := mul_nonneg (sub_nonneg.mpr (min_le_left c d))
    (mul_nonneg hs (mul_nonneg (sq_nonneg p) hu))
  have h2 := mul_nonneg (sub_nonneg.mpr (min_le_right c d))
    (mul_nonneg hs (mul_nonneg (sq_nonneg q) hv))
  linarith only [hi,h1,h2,mul_nonneg (mul_nonneg hs hη.le) (sq_nonneg (p - q))]

theorem cf_weighted (h : CloseRows J K a b) (hη : 0 < η) (hs : 0 ≤ s)
    (hcost : a + b * η⁻¹ ≤ s * η) (x : ℝ) (k j : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * p * q * ‖cf J x η k j - cf K x η k j‖ ≤
      s * (p ^ 2 * (cf J x η k j).im + q ^ 2 * (cf K x η k j).im) := by
  induction k generalizing j p q with
  | zero => simp [cf]
  | succ k ih =>
    let u := cf J x η k (j + 1)
    let v := cf K x η k (j + 1)
    let A := denom x η (J.a j) (J.b (j + 1)) u
    let B := denom x η (K.a j) (K.b (j + 1)) v
    have hu : 0 ≤ u.im := (cf_bounds h.left x hη k _).1
    have hv : 0 ≤ v.im := (cf_bounds h.right x hη k _).1
    have ha : A ≠ 0 := norm_pos_iff.mp (hη.trans_le (denom_lower _ _ hη (h.left j) hu))
    have hb : B ≠ 0 := norm_pos_iff.mp (hη.trans_le (denom_lower _ _ hη (h.right j) hv))
    have he : A⁻¹ - B⁻¹ = A⁻¹ * B⁻¹ * (B - A) := by field_simp
    rw [cf,cf,inv_im_eq,inv_im_eq,he,norm_mul,norm_mul,norm_sub_rev B A]
    let P := p * ‖A⁻¹‖
    let Q := q * ‖B⁻¹‖
    have hP : 0 ≤ P := mul_nonneg hp (norm_nonneg _)
    have hQ : 0 ≤ Q := mul_nonneg hq (norm_nonneg _)
    have hs' := weighted_step hs hη hu hv (h.left j) (h.right j)
      (ih (j + 1) P Q hP hQ)
    have hc := mul_le_mul_of_nonneg_left (denom_change h hη hcost x k j)
      (by positivity : 0 ≤ 2 * P * Q)
    have hfinal := hc.trans hs'
    dsimp [P,Q,A,B,u,v] at hfinal ⊢
    linarith only [hfinal]

theorem cf_relative (h : CloseRows J K a b) (hη : 0 < η) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hcost : a + b * η⁻¹ ≤ s * η) (x : ℝ) (k j : ℕ) :
    |(cf J x η k j).im - (cf K x η k j).im| ≤ 2 * s * (cf K x η k j).im := by
  have hh := cf_weighted h hη hs hcost x k j 1 1 zero_le_one zero_le_one
  simp only [mul_one,one_pow,one_mul] at hh
  have h1 := Complex.abs_im_le_norm (cf J x η k j - cf K x η k j)
  rw [Complex.sub_im] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self
    ((cf J x η k j).im - (cf K x η k j).im)) hs
  have h3 := mul_le_mul_of_nonneg_right hs1
    (abs_nonneg ((cf J x η k j).im - (cf K x η k j).im))
  linarith only [h1,hh,h2,h3]

run_cmd do
  for decl in [``cf_weighted,
      ``cf_relative] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end
