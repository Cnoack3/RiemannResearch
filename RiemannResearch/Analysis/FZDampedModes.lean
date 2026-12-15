import RiemannResearch.Analysis.FZKernelSum
import RiemannResearch.Analysis.FZCircleWindows
import RiemannResearch.Analysis.FZKernelLocalization
import RiemannResearch.Analysis.FZExteriorMass
import Mathlib.Tactic

/-!
# One-sided damped modes in the centered Landau band

The finite geometric sum approximates the disk resolvent in the inner
strip. Only one-sided frequencies are needed and no positivity is assumed
outside that strip.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn
open scoped ComplexConjugate

/-- A one-sided finite Poisson sum. -/
def damped (q : ℂ) (n : ℕ) := ∑ k ∈ Finset.range n, q ^ k

theorem damped_identity (q : ℂ) (n : ℕ) (hq : q ≠ 1) :
    damped q n + q^n / (1 - q) = (1 - q)⁻¹ := by
  have hn := sub_ne_zero.mpr (Ne.symm hq)
  rw [← one_div, ← eq_sub_iff_add_eq, ← sub_div, eq_div_iff hn, damped]
  rw [← neg_sub q 1, mul_neg, geom_sum_mul, neg_sub]

theorem damped_lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {q : ℂ} {n : ℕ} (hq : ‖q‖ ≤ Real.exp (-a)) (hn : ‖q‖ ^ n ≤ a / 2) :
    0 ≤ (damped q n).re + 1 ∧
    (‖1 - q‖ ≤ 8 * a → 1 ≤ 128 * a * ((damped q n).re + 1)) := by
  have hle : ‖q‖ ≤ 1 - a / 2 := by
    refine hq.trans ?_
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos a)]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a)
      (by linarith : 0 ≤ 1 - a / 2)
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
  have hne : q ≠ 1 := by intro he; rw [he, norm_one] at hle;linarith
  have hreal : a / 2 ≤ (1 - q).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm q]
  have hr := hreal.trans (Complex.re_le_norm (1 - q))
  have hr' : 0 < ‖1 - q‖ := by linarith
  have hu : (q^n / (1 - q)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_pow, div_le_iff₀ hr', one_mul]
    exact hn.trans hr
  have hv : a / 2 ≤ ((damped q n).re + 1) * ‖1 - q‖^2 := by
    have he := congrArg Complex.re (damped_identity q n hne)
    rw [Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq] at he
    have hh := (div_le_iff₀ (pow_pos hr' 2)).mp
      (show (1 - q).re / ‖1 - q‖^2 ≤ (damped q n).re + 1 by linarith)
    exact hreal.trans hh
  have hp : 0 ≤ (damped q n).re + 1 :=
    le_of_mul_le_mul_right (by rw [zero_mul];linarith) (pow_pos hr' 2)
  refine ⟨hp, fun hw => ?_⟩
  apply le_of_mul_le_mul_left _ ha
  linarith only [hv, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hp]

def dampedRatio (x v z a : ℝ) := (Real.exp (-2 * a) : ℂ) * mode x v z 1

theorem dampedRatio_pow (x v z a : ℝ) (k : ℕ) :
    dampedRatio x v z a ^ k = (Real.exp (-2 * a) : ℂ)^k * mode x v z k := by
  rw [dampedRatio, mul_pow]
  congr 1
  induction k with
  | zero => simp [mode_zero]
  | succ k ih => rw [pow_succ, ih, mode_add, Nat.cast_succ]

theorem dampedRatio_norm (x v z a : ℝ) :
    ‖dampedRatio x v z a‖ = Real.exp (v - 2 * a) := by
  rw [dampedRatio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mode_norm, Int.cast_one, mul_one, ← Real.exp_add]
  ring_nf

theorem dampedRatio_near {x v z a : ℝ} (ha : a ≤ 1 / 4)
    (hv : |v| ≤ a) (hx : 2 * π * |offset x z| ≤ a) :
    ‖1 - dampedRatio x v z a‖ ≤ 8 * a := by
  let w : ℂ := (↑(v - 2 * a) : ℂ) + (↑(2 * π * offset x z) : ℂ) * Complex.I
  have he : dampedRatio x v z a = Complex.exp w := by
    rw [dampedRatio, mode, wave_angle, Int.cast_one, mul_one, Complex.ofReal_exp,
      sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold w
    push_cast
    ring
  have h : ‖w‖ ≤ 4 * a := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have h' : |v - 2 * a| ≤ 3 * a := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [norm_sub_rev, he]
  exact (Complex.norm_exp_sub_one_le (by linarith : ‖w‖ ≤ 1)).trans (by linarith)

def dampedReading (α T z a : ℝ) (n : ℕ) (i : Copies T) :=
  damped (dampedRatio (point α T i) (heightTilt α T i) z a) n

theorem damped_sum_bound {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ, 0 < n →
      2 * π * α * n ≤ Real.log T / 4 → ∀ z a : ℝ, 0 ≤ a →
      ∑ i : Copies T, (dampedReading α T z a n i).re ≤
        (Ncount 0 T : ℝ) + n * (C * T) := by
  obtain ⟨C, hC, hh⟩ := centered_decay ha
  refine ⟨C, hC, ?_⟩
  intro T ht n hn hband z a h0
  have hT := zero_lt_one.trans ht
  let r := (Real.exp (-2 * a) : ℂ)
  have hr : ‖r‖ ≤ 1 := by
    rw [show r = (Real.exp (-2 * a) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have he : ∑ i : Copies T, dampedReading α T z a n i =
      (Ncount 0 T : ℂ) + ∑ k ∈ Finset.range n, r^k * centeredRow α T z k := by
    simp only [dampedReading, damped, dampedRatio_pow]
    rw [Finset.sum_comm]
    have hdiag : (Ncount 0 T : ℂ) =
        ∑ k ∈ Finset.range n, r^k * (if (k : ℤ) = 0 then (Ncount 0 T : ℂ) else 0) := by
      simp [mul_ite, hn]
    conv_rhs => lhs; rw [hdiag]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← mul_add, centeredRow, add_sub_cancel]
    rfl
  rw [← Complex.re_sum, he, Complex.add_re, Complex.natCast_re]
  refine add_le_add le_rfl ((Complex.re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_))
  refine le_trans (b := ∑ _ ∈ Finset.range n, C * T) (Finset.sum_le_sum fun k hk => ?_)
    (by simp)
  have hb : 2 * π * α * |((k : ℤ) : ℝ)| ≤ Real.log T / 4 := by
    rw [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)
      (by positivity : 0 ≤ 2 * π * α)).trans hband
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg (centeredRow α T z k))
    (pow_le_one₀ (norm_nonneg r) hr)).trans ?_
  refine (hh T z ht k hb).trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.exp_le_one_iff, neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem damped_abs {α T a : ℝ} (ha : 0 < α) (ha' : 0 ≤ a)
    {n : ℕ} (hband : 2 * π * α * n ≤ Real.log T / 4) (z : ℝ) (i : Copies T) :
    ‖dampedReading α T z a n i‖ ≤ (n : ℝ) * tilt T (1 / 2) i := by
  have hp : 0 < 2 * π * α := by positivity
  have hl : 0 ≤ Real.log T := by linarith [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) n)]
  unfold dampedReading damped
  refine (_root_.norm_sum_le (Finset.range n)
    (fun k => dampedRatio (point α T i) (heightTilt α T i) z a ^ k)).trans ?_
  refine le_trans (b := ∑ _ ∈ Finset.range n, tilt T (1 / 2) i)
    (Finset.sum_le_sum fun k hk => ?_) (by simp)
  rw [norm_pow, dampedRatio_norm, ← Real.exp_nat_mul, tilt, Real.exp_le_exp]
  have ht : |heightTilt α T i| = 2 * π * α * copyDisplacement T i := by
    rw [heightTilt, abs_mul, abs_of_pos hp]; rfl
  have hv : (k : ℝ) * (heightTilt α T i - 2 * a) ≤ n * |heightTilt α T i| :=
    calc
      _ ≤ (k : ℝ) * |heightTilt α T i| :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (heightTilt α T i)]) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)
        (abs_nonneg _)
  rw [ht] at hv
  have hd : 0 ≤ copyDisplacement T i := abs_nonneg _
  linarith only [hv, mul_le_mul_of_nonneg_right hband hd, mul_nonneg hl hd]

theorem damped_detect {α T a W : ℝ} {n : ℕ} (ha : 0 < α) (hl : 0 < Real.log T)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4)
    (hband : 2 * π * α * n ≤ Real.log T / 4)
    (hna : 1 ≤ (n : ℝ) * a)
    (hcore : 2 * π * α * radiusCut 1 1 (1 / 2) T 0 ≤ a)
    (hwidth : 2 * π * W ≤ a * Real.log T) (htail : Real.exp (-(n : ℝ) * a) ≤ a / 2)
    (z : ℝ) (i : Copies T) :
    (if Real.log T * |offset (point α T i) z| ≤ W then (1 : ℝ) else 0) ≤
      128 * a * (((dampedReading α T z a n i).re + 1) + (2 * (n : ℝ)) *
        (if radiusCut 1 1 (1 / 2) T 0 < copyDisplacement T i then tilt T (1 / 2) i else 0)) := by
  by_cases hd : radiusCut 1 1 (1 / 2) T 0 < copyDisplacement T i
  · rw [if_pos hd]
    have hd' := (Complex.abs_re_le_norm _).trans (damped_abs ha ha₀.le hband z i)
    have hh := (abs_le.mp hd').1
    have hw : (1 : ℝ) ≤ tilt T (1 / 2) i :=
      Real.one_le_exp (mul_nonneg (by positivity) (abs_nonneg _))
    have hy := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)
    have hh' : (n : ℝ) ≤ (dampedReading α T z a n i).re + 1 + 2 * n * tilt T (1 / 2) i := by
      linarith only [hh, hy]
    split <;> linarith only [hna, mul_le_mul_of_nonneg_left hh' ha₀.le]
  rw [if_neg hd, mul_zero, add_zero]
  have hv : |heightTilt α T i| ≤ a := by
    rw [heightTilt, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * α)]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt hd)
      (by positivity : 0 ≤ 2 * π * α)).trans hcore
  let q := dampedRatio (point α T i) (heightTilt α T i) z a
  have hq : ‖q‖ ≤ Real.exp (-a) := by
    unfold q
    rw [dampedRatio_norm, Real.exp_le_exp]
    linarith [(abs_le.mp hv).2]
  have hn : ‖q‖ ^ n ≤ a / 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hq n).trans ?_
    rw [← Real.exp_nat_mul, mul_neg, ← neg_mul]
    exact htail
  obtain ⟨hp, hh⟩ := damped_lower ha₀ (by linarith) hq hn
  split
  · rename_i hi
    apply hh
    apply dampedRatio_near ha₁ hv
    apply le_of_mul_le_mul_right _ hl
    linarith only [hwidth, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * π)]
  exact mul_nonneg (by positivity) hp

end RiemannResearch.Analysis.FZInterval
