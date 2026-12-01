import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import RiemannResearch.Analysis.ConreyBaluyotGridMomentPerturbation

/-! # A logarithmic cutoff for the actual endpoint grid
The full exponential rate of Baluyot's Lambert coefficients gives a smaller
integer cutoff for the same dyadic moment criterion.  The clipped *moment*
estimate remains an analytic hypothesis. -/

noncomputable section
open Complex Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Logarithmic loss in exchange for any rate below the full coefficient rate. -/
theorem norm_mollifierCoefficient_le_lambert_tail {σ y η : ℝ} (hσ : 1 / 2 < σ)
    (hy : 1 ≤ y) (hη : 0 < η) {n : ℕ} (hn : y ≤ (n : ℝ)) :
    ‖mollifierCoefficient σ y n‖ ≤ (2 * Real.exp 1 / η) * Real.exp (-(1 - η) * ((n : ℝ) / y)) := by
  have hyp : 0 < y := by linarith
  have hnp : 0 < n := by exact_mod_cast (hyp.trans_le hn)
  let t := (n : ℝ) / y
  let x := 1 / y
  have hx : 0 < x := one_div_pos.mpr hyp
  have hx1 : x ≤ 1 := by dsimp [x]; exact (div_le_iff₀ hyp).2 (by linarith)
  have ht : 1 ≤ t := (le_div_iff₀ hyp).2 (by linarith only [hn])
  have hu := Real.add_one_le_exp (-x)
  have hev := mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hev
  have he1 : Real.exp x - 1 ≤ x * Real.exp 1 := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) hx.le
    linarith
  have he2 : 2 ≤ Real.exp t := by linarith only [ht, Real.add_one_le_exp t]
  have hd : 0 < Real.exp t - 1 := by linarith
  have he3 : (n : ℝ) * (Real.exp x - 1) / (Real.exp t - 1) ≤ (2 * Real.exp 1 * t) * Real.exp (-t) := by
    rw [Real.exp_neg,← div_eq_mul_inv, div_le_div_iff₀ hd (Real.exp_pos t)]
    have hnt : (n : ℝ) * x = t := by dsimp [x, t]; ring
    have hu' := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, hnt] at hu'
    have h := mul_le_mul_of_nonneg_right hu' (Real.exp_pos t).le
    have hlo := mul_nonneg (mul_nonneg (Real.exp_pos 1).le (show 0 ≤ t by linarith)) (sub_nonneg.mpr he2)
    nlinarith only [h, hlo]
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖≤1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> simp [h]
  have hratio : 0 ≤ (n : ℝ) * (Real.exp x - 1) / (Real.exp t - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx.le))) hd.le
  have hpoint := (norm_mollifierCoefficient_le_lambertRatio hσ hyp hnp).trans
    ((mul_le_mul_of_nonneg_right hμ hratio).trans_eq (one_mul _))
  have hex : t ≤ Real.exp (η * t) / η := (le_div_iff₀ hη).2 (by linarith only [Real.add_one_le_exp (η * t)])
  calc
    _ ≤ (2 * Real.exp 1 * t) * Real.exp (-t) := hpoint.trans he3
    _ ≤ (2 * Real.exp 1 * (Real.exp (η * t) / η)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      change _ = (2 * Real.exp 1 / η) * Real.exp (-(1 - η) * t)
      rw [show -(1 - η) * t = η * t + (-t) by ring, Real.exp_add]
      ring

/-- Tail of the actual complex Dirichlet polynomial, uniform in its upper cutoff. -/
theorem norm_integerMollifier_sub_min_lambert {σ y η : ℝ} (hσ : 1 / 2 < σ)
    (hy : 1 ≤ y) (hη : 0 < η) (hη' : η ≤ 1 / 2) {s : ℂ} (hs : 0 ≤ s.re)
    (M N : ℕ) (hN : y ≤ (N : ℝ)) :
    ‖integerMollifier σ y M s - integerMollifier σ y (min M N) s‖ ≤
      (6 * Real.exp 1 / η) * y ^ (1 - s.re) * Real.exp (-(1 - η) * (N : ℝ) / y) := by
  have hyp : 0 < y := by linarith
  let c := 1 - η
  let q := Real.exp (-c / y)
  let D := (2 * Real.exp 1 / η) * Real.exp (-c * (N : ℝ) / y) / y ^ s.re
  have hc : 0 < c := by dsimp [c]; linarith only [hη']
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hyp)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left D
  have hq : (1 - q)⁻¹ ≤ 3 * y := by
    have hq' : q ≤ Real.exp (-1 / (2 * y)) := Real.exp_le_exp.mpr (by
      dsimp [c]; field_simp [hyp.ne']; nlinarith)
    exact (inv_anti₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (by norm_num) (show 0 < 2 * y by positivity)))) (sub_le_sub_left hq' 1)).trans (geometric_denominator_inv_le hy)
  by_cases h : M ≤ N
  · rw [min_eq_left h, sub_self, norm_zero]; positivity
  rw [min_eq_right (by omega : N ≤ M)]
  rw [integerMollifier_sub_eq_tail σ y s M N (by omega)]
  calc
    _ ≤ ∑ j ∈ Finset.range (M - N),
        ‖mollifierCoefficient σ y (N + 1 + j) / ((N + 1 + j : ℕ) : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (M - N), D * q ^ j := by
      apply Finset.sum_le_sum
      intro j _
      have hn : y ≤ ((N + 1 + j : ℕ) : ℝ) := by push_cast; linarith only [hN, Nat.cast_nonneg (α := ℝ) j]
      have hb := norm_mollifierCoefficient_le_lambert_tail hσ hy hη hn
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (show 0 < N + 1 + j by omega)]
      have hp := Real.rpow_le_rpow hyp.le hn hs
      apply (div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hyp _) hp).trans
      apply (div_le_div_of_nonneg_right hb (Real.rpow_pos_of_pos hyp _).le).trans
      dsimp [D, q]
      rw [← Real.exp_nat_mul]
      rw [show (2 * Real.exp 1 / η) * Real.exp (-c * (N : ℝ) / y) / y ^ s.re * Real.exp ((j : ℝ) * (-c / y)) = ((2 * Real.exp 1 / η) * Real.exp (-c * (N : ℝ) / y + (j : ℝ) * (-c / y))) / y ^ s.re by rw [Real.exp_add]; ring]
      apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hyp _).le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      dsimp [c] at hc ⊢
      push_cast
      field_simp [hyp.ne']
      nlinarith
    _ ≤ ∑' j : ℕ, D * q ^ j := hg.summable.sum_le_tsum _ fun j _ => mul_nonneg hD (pow_nonneg hq0.le j)
    _ = D * (1 - q)⁻¹ := hg.tsum_eq
    _ ≤ D * (3 * y) := mul_le_mul_of_nonneg_left hq hD
    _ = _ := by
      rw [Real.rpow_sub hyp, Real.rpow_one]
      dsimp [D, c]
      ring

/-- Retain the first ceil(y ((1 + θσ) log S + log log S + 4)) indices,
subject to the original polynomial length. -/
def lambertGridCap (θ σ S : ℝ) : ℕ :=
  ⌈S ^ θ * ((1 + θ * σ) * Real.log S + Real.log (Real.log S) + 4)⌉₊

theorem omittedPolynomialBound_lambertGridCap {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ε : ℝ) :
    GridOmittedPolynomialBound θ ε (fun S σ => lambertGridCap θ σ S) := by
  refine ⟨6 * Real.exp 1, Real.exp 4, by positivity, Real.one_lt_exp_iff.mpr (by norm_num),?_⟩
  intro S hS σ hσ t _
  let L := Real.log S
  let y := S ^ θ
  let B := (1 + θ * σ) * L
  let N := lambertGridCap θ σ S
  have hSp := (Real.exp_pos 4).trans_le hS
  have hL4 : 4 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 4) hS
  have hLp : 0 < L := by linarith
  have hS1 : 1 ≤ S := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 4)).trans hS
  have hy : 1 ≤ y := Real.one_le_rpow hS1 hθ
  have hyp : 0 < y := by linarith
  have hspos : 0 ≤ σ := by linarith only [hσ.1]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hbL : L ≤ B := by dsimp [B]; nlinarith only [mul_nonneg (mul_nonneg hθ hspos) hLp.le]
  have hbU : B ≤ 2 * L := by
    have hb := mul_le_mul hθ' hσ.2 hspos zero_le_one
    dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_right hb hLp.le]
  have hcap : y * (B + Real.log L + 4) ≤ (N : ℝ) := Nat.le_ceil _
  have hN : y ≤ (N : ℝ) := (show y ≤ y * (B + Real.log L + 4) by
    exact (mul_one y).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) hyp.le)).trans hcap
  have hcap' : B + Real.log L + 4 ≤ (N : ℝ) / y := (le_div_iff₀ hyp).2 (by linarith only [hcap])
  have hη' : 1 / L ≤ 1 / 2 := (div_le_div_iff₀ hLp (by norm_num)).2 (by linarith)
  have hfour : B + Real.log L + 4 ≤ 4 * L := by linarith only [hbU, Real.log_le_sub_one_of_pos hLp, hL4]
  have hcost : B + Real.log L ≤ (1 - 1 / L) * ((N : ℝ) / y) := by
    have hpart : (B + Real.log L + 4) * L⁻¹ ≤ 4 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hLp).mpr hfour
    calc
      B + Real.log L ≤ (1 - 1 / L) * (B + Real.log L + 4) := by
        rw [one_div]
        linarith only [hpart]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap' (show 0 ≤ 1 - 1 / L by linarith only [hη'])
  have hsre : (((σ : ℂ) + (t : ℂ) * I) : ℂ).re = σ := by simp
  have hb := norm_integerMollifier_sub_min_lambert hσ.1 hy (one_div_pos.mpr hLp) hη'
    (s := (σ : ℂ) + (t : ℂ) * I) (by rwa [hsre]) ⌊y ^ (1 + ε)⌋₊ N hN
  rw [hsre] at hb
  apply hb.trans
  have he := Real.exp_le_exp.mpr (show -(1 - 1 / L) * (N : ℝ) / y ≤ -B + -(Real.log L) by
    rw [show -(1 - 1 / L) * (N : ℝ) / y = -((1 - 1 / L) * ((N : ℝ) / y)) by ring]
    simpa only [neg_add] using neg_le_neg hcost)
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 6 * Real.exp 1 / (1 / L) * y ^ (1 - σ) by positivity)).trans
  rw [Real.exp_add, Real.exp_neg (Real.log L), Real.exp_log hLp, Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hSp,
    show Real.log y = L * θ by dsimp [y, L]; rw [Real.log_rpow hSp, mul_comm]]
  rw [show 6 * Real.exp 1 / (1 / L) * Real.exp (L * θ * (1 - σ)) * (Real.exp (-B) * L⁻¹) = 6 * Real.exp 1 * Real.exp (L * θ * (1 - σ) + (-B)) by rw [Real.exp_add]; field_simp]
  have ee : L * θ * (1 - σ) + (-B) = Real.log S * (-(1 + 2 * θ * (σ - 1 / 2))) := by dsimp [B, L]; ring
  rw [ee]

/-- The original grid and the shorter Lambert grid impose equivalent moment bounds. -/
theorem gridTransitionMoment_iff_lambertCutoff {θ ε A : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hA : 0 ≤ A) :
    GridTransitionMoment θ ε A ↔ GridMomentAtCutoff θ ε A (fun S σ => lambertGridCap θ σ S) :=
  gridTransitionMoment_iff_gridMomentAtCutoff_of_tail hθ hA _ (omittedPolynomialBound_lambertGridCap hθ hθ' ε)

theorem uniformSelbergDensity_eightSevenths_of_lambertCutoffGrid {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hm : GridMomentAtCutoff (4 / 7) ε A (fun S σ => lambertGridCap (4 / 7) σ S)) :
    UniformSelbergDensity (8 / 7) := by
  have hgrid := (gridTransitionMoment_iff_lambertCutoff (by norm_num) (by norm_num) hA).2 hm
  convert uniformSelbergDensity_of_gridTransitionMoment (θ := 4 / 7)
    (by norm_num) (by norm_num) hε hgrid using 1 <;> norm_num

/-- In the 8 / 7 transition window the leading coefficient is 9 / 7, including
the explicitly bounded log-log and rounding terms. -/
theorem lambertGridCap_endpoint_le {S σ : ℝ} (hS : Real.exp 4 ≤ S) (hσ : 1 / 2 ≤ σ)
    (hwin : (σ - 1 / 2) * Real.log (2 * S) ≤ (21 / 2) * Real.log (Real.log (2 * S))) :
    (lambertGridCap (4 / 7) σ S : ℝ) ≤ S ^ (4 / 7 : ℝ) * ((9 / 7) * Real.log S + 7 * Real.log (Real.log (2 * S)) + 4) + 1 := by
  have hSp := (Real.exp_pos 4).trans_le hS
  have hL : 4 ≤ Real.log S := by simpa using Real.log_le_log (Real.exp_pos 4) hS
  have hL' := Real.log_le_log hSp (show S ≤ 2 * S by linarith)
  have hl2 := Real.log_le_log (by linarith : 0 < Real.log S) hL'
  have hd := (mul_le_mul_of_nonneg_left hL' (sub_nonneg.mpr hσ)).trans hwin
  have hx : 0 ≤ S ^ (4 / 7 : ℝ) * ((1 + 4 / 7 * σ) * Real.log S + Real.log (Real.log S) + 4) := by
    have hs : 0 ≤ σ := by linarith
    have hlog := Real.log_nonneg (show 1 ≤ Real.log S by linarith)
    have hL₀ : 0 ≤ Real.log S := by linarith
    positivity
  have hb : (1 + 4 / 7 * σ) * Real.log S + Real.log (Real.log S) + 4 ≤
      9 / 7 * Real.log S + 7 * Real.log (Real.log (2 * S)) + 4 := by
    linarith only [hd, hl2]
  exact (Nat.ceil_lt_add_one hx).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hSp _).le) (le_refl 1))

#print axioms norm_integerMollifier_sub_min_lambert
#print axioms uniformSelbergDensity_eightSevenths_of_lambertCutoffGrid
#print axioms lambertGridCap_endpoint_le
end RiemannResearch.Analysis.ConreyBaluyot
