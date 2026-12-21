import RiemannResearch.Analysis.OrdinateDeterminant
import RiemannResearch.Analysis.GramDeletion
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Local FMZ projection on a moving dyadic block

Source: C. Noack's moving-height FMZ review, 12 November 2026, §4.
On a short window, multiplication by a phase converts the symmetric
dictionary to consecutive powers. The law is auxiliary. Its rank and
signed transfer bounds below require no spacing lower bound.
See FMZ_DYADIC_EXTERIOR.md for the averaging argument and open estimates.
-/
noncomputable section

open Finset Matrix
namespace RiemannResearch.Analysis.FMZDyadicExterior
open OrdinateDeterminant VandermondeParity

variable {n r d : ℕ}

/-- Local offsets are measured from the left endpoint of the window. -/
def phase (x : ℝ) : ℂ := Complex.exp (((Real.log 2 * x : ℝ) : ℂ) * Complex.I)

theorem phase_inj (x : Fin n → ℝ) (hs : Function.Injective x)
    (hx : ∀ j, 0 < x j ∧ x j ≤ 2 * Real.pi / Real.log 2) :
    Function.Injective (phase ∘ x) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < 2 * Real.pi / Real.log 2 := by positivity
  have e (y : ℝ) : node (2 * Real.pi / Real.log 2) y = phase y := by
    have eq : 2 * Real.pi * y / (2 * Real.pi / Real.log 2) = Real.log 2 * y := by
      field_simp
    rw [node, eq, phase]
  intro i j h
  apply hs
  apply node_inj ht (hx i).1 (hx i).2 (hx j).1 (hx j).2
  simpa only [e] using (show phase (x i) = phase (x j) from h)

def rows (z : Fin n → ℂ) (R : ℕ) (i : Fin R) (j : Fin n) := z j ^ i.val

theorem eval_det (z : Fin n → ℂ) (s : Fin r → Fin n) :
    (evaluation (rows z r) s).det =
      ∏ i, ∏ j > i, (z (s j) - z (s i)) := by
  have he : evaluation (rows z r) s = (Matrix.vandermonde (z ∘ s))ᵀ := by
    ext i j
    simp [evaluation, rows, Matrix.vandermonde_apply]
  rw [he, Matrix.det_transpose, Matrix.det_vandermonde]
  rfl

theorem local_rank (z : Fin n → ℂ) (hz : Function.Injective z) (R : ℕ) :
    (Matrix.of (rows z R)).rank = min n R := by
  let A := Matrix.of (rows z R)
  let s := Fin.castLE (min_le_left n R)
  let t := Fin.castLE (min_le_right n R)
  let V := Matrix.vandermonde (z ∘ s)
  have hv : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    (hz.comp (fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)))
  have hsub : V = (A.submatrix t s)ᵀ := by
    ext i j
    simp [V, A, Matrix.vandermonde_apply, rows, t]
  apply le_antisymm
  · apply le_min
    · simpa using Matrix.rank_le_card_width A
    · simpa using Matrix.rank_le_card_height A
  · have h := Matrix.rank_mul_le_left V V⁻¹
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv), Matrix.rank_one,
      Fintype.card_fin, hsub, Matrix.rank_transpose] at h
    exact h.trans (Matrix.rank_submatrix_le A t s)

theorem mass_pos (z : Fin n → ℂ) (hz : Function.Injective z) (hr : r ≤ n) :
    0 < totalMass (rows z r) := by
  let s := Fin.castLE hr
  have hs : Function.Injective s := fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp hs)
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  refine ⟨s, mem_univ _, ?_⟩
  have hne : (evaluation (rows z r) s).det ≠ 0 := by
    rw [eval_det]
    rw [Matrix.det_vandermonde] at hdet
    exact hdet
  exact pow_pos (norm_pos_iff.mpr hne) 2

def prob (z : Fin n → ℂ) (s : Fin r → Fin n) :=
  minorMass (rows z r) s / totalMass (rows z r)

theorem prob_sum (z : Fin n → ℂ) (hz : Function.Injective z) (hr : r ≤ n) :
    ∑ s : Fin r → Fin n, prob z s = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (mass_pos z hz hr).ne'

/-- Observables vanish on repeated labels when used for factorial sums. -/
def cube (S : Finset (Fin n)) (d : ℕ) :=
  Fintype.piFinset (fun _ : Fin d => S)

def scan (S : Finset (Fin n)) (f : (Fin d → Fin n) → ℝ) :=
  ∑ x ∈ cube S d, f x

def aux (z : Fin n → ℂ) (r : ℕ) (f : (Fin d → Fin n) → ℝ) :=
  ∑ s : Fin r → Fin n, prob z s * scan (univ.image s) f

theorem cube_subset (S : Finset (Fin n)) (d : ℕ) : cube S d ⊆ cube univ d := by
  intro x _
  simp [cube]

theorem scan_sub (S : Finset (Fin n)) (f : (Fin d → Fin n) → ℝ) :
    scan univ f - scan S f = ∑ x ∈ cube univ d \ cube S d, f x := by
  exact (sum_sdiff_eq_sub (cube_subset S d)).symm

theorem signed_loss (z : Fin n → ℂ) (hz : Function.Injective z) (hr : r ≤ n)
    (f : (Fin d → Fin n) → ℝ) :
    scan univ f - aux z r f =
      ∑ s : Fin r → Fin n, prob z s *
        ∑ x ∈ cube univ d \ cube (univ.image s) d, f x := by
  simp_rw [← scan_sub, mul_sub]
  rw [sum_sub_distrib, ← sum_mul, prob_sum z hz hr, one_mul]
  rfl

theorem loss_bound (z : Fin n → ℂ) (hz : Function.Injective z) (hr : r ≤ n)
    {f : (Fin d → Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |scan univ f - aux z r f| ≤ (n : ℝ)^d - (r : ℝ)^d := by
  rw [signed_loss z hz hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s : Fin r → Fin n, prob z s * ((n : ℝ)^d - (r : ℝ)^d) := by
      apply sum_le_sum
      intro s _
      by_cases hs : prob z s = 0
      · simp [hs]
      have hp : 0 ≤ prob z s := div_nonneg (sq_nonneg _) (mass_pos z hz hr).le
      rw [abs_mul, abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_left _ hp
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hf x)).trans ?_)
      have hc : (univ.image s).card = r := by
        rw [card_image_of_injective _ (minor_injective _ _ hs), card_univ, Fintype.card_fin]
      have ht := cube_subset (univ.image s) d
      rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset ht,
        Nat.cast_sub (card_le_card ht)]
      simp [cube, Fintype.card_piFinset, hc]
    _ = _ := by rw [← sum_mul, prob_sum z hz hr, one_mul]

/-- When rank covers the labels the signed statistic is unchanged. -/
theorem identity_scan (z : Fin n → ℂ) (hz : Function.Injective z)
    (f : (Fin d → Fin n) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    aux z n f = scan univ f := by
  have h := loss_bound z hz (le_refl n) hf
  rw [sub_self, abs_nonpos_iff, sub_eq_zero] at h
  exact h.symm

/-- All fixed orders, with an arbitrary integer moment surplus. -/
theorem moment_transfer (z : Fin n → ℂ) (hz : Function.Injective z)
    (R p : ℕ) {f : (Fin d → Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (R : ℝ)^p * |scan univ f - aux z (min n R) f| ≤ (n : ℝ)^(p+d) := by
  rcases le_total n R with hn | hn
  · rw [min_eq_left hn, identity_scan z hz f hf, sub_self, abs_zero, mul_zero]
    positivity
  rw [min_eq_right hn, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) p)
    ((loss_bound z hz hn hf).trans (sub_le_self _ (by positivity)))
    (abs_nonneg _) (by positivity)

/-- Better constants than counting the affected positions separately. -/
theorem pair_transfer (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : ℕ) {f : (Fin 2 → Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    3 * Real.sqrt 3 * R * |scan univ f - aux z (min n R) f| ≤ 2 * (n : ℝ)^3 := by
  rcases le_total n R with hn | hn
  · rw [min_eq_left hn, identity_scan z hz f hf, sub_self, abs_zero, mul_zero]
    positivity
  rw [min_eq_right hn]
  refine (mul_le_mul_of_nonneg_left (loss_bound z hz hn hf)
    (by positivity : 0 ≤ 3 * Real.sqrt 3 * (R : ℝ))).trans ?_
  have h : 0 ≤ (n - Real.sqrt 3 * (R : ℝ))^2 * (2 * n + Real.sqrt 3 * R) :=
    by positivity
  have he : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  linarith only [h, congrArg (fun t : ℝ => t * (R : ℝ)^3) he]

theorem triple_transfer (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : ℕ) {f : (Fin 3 → Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hc3 : c^3 = 4) :
    4 * c * R * |scan univ f - aux z (min n R) f| ≤ 3 * (n : ℝ)^4 := by
  rcases le_total n R with hn | hn
  · rw [min_eq_left hn, identity_scan z hz f hf, sub_self, abs_zero, mul_zero]
    positivity
  rw [min_eq_right hn]
  refine (mul_le_mul_of_nonneg_left (loss_bound z hz hn hf)
    (by positivity : 0 ≤ 4 * c * (R : ℝ))).trans ?_
  have h : 0 ≤ (n - c * (R : ℝ))^2 * (3 * (n : ℝ)^2 + 2 * n * (c * R) + (c * R)^2) :=
    by positivity
  have he : c^4 = 4*c := by rw [pow_succ, hc3]
  linarith only [h, congrArg (fun t : ℝ => t * (R : ℝ)^4) he]

/-- A signed mode includes its original phase. The loss from total mass
is always a nonnegative quantity on a positive window. -/
def cost (t : ℝ) := 1 - Real.cos t

theorem cost_nonneg (t : ℝ) : 0 ≤ cost t := sub_nonneg.mpr (Real.cos_le_one t)

theorem cost_le_two (t : ℝ) : cost t ≤ 2 := by
  unfold cost
  linarith [Real.neg_one_le_cos t]

theorem cost_sub (t s : ℝ) : cost (t - s) ≤ 2 * (cost t + cost s) := by
  unfold cost
  rw [Real.cos_sub]
  nlinarith only [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq s,
    sq_nonneg (Real.sin t + Real.sin s), sq_nonneg (Real.cos t + Real.cos s - 2)]

theorem cost_mask (x : ℝ) : cost x = x^2 / 2 * Real.sinc (x / 2)^2 := by
  by_cases hx : x = 0
  · simp [hx, cost]
  have h := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [cost, h, Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num : (2:ℝ) ≠ 0))]
  field_simp
  ring

/-- The two phases share a helper. This comparison avoids dividing by a
sinc mask at an alias. -/
theorem common_label (x y t s : ℝ) :
    cost (t - s) * cost x * cost y ≤ 4 * (cost t * cost x + cost s * cost y) := by
  have ht := mul_le_mul_of_nonneg_left (cost_le_two y)
    (mul_nonneg (cost_nonneg t) (cost_nonneg x))
  have hs := mul_le_mul_of_nonneg_left (cost_le_two x)
    (mul_nonneg (cost_nonneg s) (cost_nonneg y))
  have h := mul_le_mul_of_nonneg_right (cost_sub t s)
    (mul_nonneg (cost_nonneg x) (cost_nonneg y))
  linarith

/-- Compare two triples with the same third label. The second frequency
cancels exactly, without taking absolute values inside the mode. -/
theorem triple_common (u v x y z : ℝ) :
    cost (u * (x - y)) * cost x * cost y ≤
      4 * (cost (u*x + v*z) * cost x + cost (u*y + v*z) * cost y) := by
  rw [show u * (x - y) = u*x + v*z - (u*y + v*z) by ring]
  exact common_label _ _ _ _

/-- The first two labels are the same for both triples. -/
theorem triple_last (u v x y z : ℝ) :
    cost (v * (y - z)) * cost x ≤
      2 * (cost (u*x + v*y) * cost x + cost (u*x + v*z) * cost x) := by
  rw [show v * (y - z) = u*x + v*y - (u*x + v*z) by ring]
  linarith only [mul_le_mul_of_nonneg_right
    (cost_sub (u*x + v*y) (u*x + v*z)) (cost_nonneg x)]

/-- The subunit probes give a quantitative lower bound for phase loss. -/
theorem split_probe (s t : ℝ) :
    (Real.cos s - Real.cos t)^2 ≤ 2 * cost (s + t) := by
  unfold cost
  rw [Real.cos_add]
  nlinarith only [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t,
    sq_nonneg (Real.sin s + Real.sin t)]

end RiemannResearch.Analysis.FMZDyadicExterior
