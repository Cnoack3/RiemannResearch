import RiemannResearch.Analysis.PrimeBoundaryMaskContour
import RiemannResearch.Analysis.ActualZeroCountUpper

/-!
# The signed horizontal reduction on a finite regular partition

The total real charge of the zeros between the two extreme heights equals
the sum of the signed bottom-minus-top corrections up to an explicit error.
The zero count and the two vertical ray budgets enter quadratically in the
maximum half-width. All sums here are unnormalized.
-/

noncomputable section
open Complex Set MeasureTheory Zeta23
open scoped BigOperators
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

def stripCurvature (u : ℝ) : ℝ :=
  curvature (leftRadius u) (rightRadius u) (Real.exp (u / 2))

def verticalConstant (u : ℝ) : ℝ := edgeConstant u 2 + edgeConstant u (-1)

def center (e : ℕ → ℝ) (j : ℕ) : ℝ := (e j + e (j + 1)) / 2

/-- A signed, real-valued horizontal observation over a whole partition. -/
def horizontalMesh (u : ℝ) (e : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (horizontal u (center e j) (e j) (e (j + 1))).re

theorem cutoffMass_sub_eq_window {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (u : ℝ) :
    cutoffMass B u - cutoffMass A u =
      ∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℝ) * mark u (ρ.re - 1 / 2) := by
  have he := congrArg Complex.re (sum_sub_eq_window_sum A B hA hAB
    (fun ρ => ((mark u (ρ.re - 1 / 2) : ℝ) : ℂ)))
  simpa [cutoffMass, realSum, ActualZeroOrdinate.sum, Complex.re_sum, Complex.mul_re] using he

private theorem windowCount_eq (A B : ℝ) :
    (Ncount A B : ℝ) = ∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℝ) := by
  rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite A B), Nat.cast_sum]

theorem abs_window_weight_sub_mass_le {u c A B h : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hAB : A ≤ B) (hh : ∀ t ∈ Icc A B, |t - c| ≤ h) :
    |(∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℂ) * weight u c ρ).re -
      (cutoffMass B u - cutoffMass A u)| ≤
        stripCurvature u * (u * h) ^ 2 * (Ncount A B : ℝ) := by
  rw [Complex.re_sum, cutoffMass_sub_eq_window hA hAB, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ ρ ∈ (zerosIn_finite A B).toFinset,
        |((zeroMult ρ : ℂ) * weight u c ρ).re - (zeroMult ρ : ℝ) * mark u (ρ.re - 1 / 2)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ ρ ∈ (zerosIn_finite A B).toFinset, (stripCurvature u * (u * h) ^ 2) *
        (zeroMult ρ : ℝ) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hz : ρ ∈ zerosIn A B := (zerosIn_finite A B).mem_toFinset.mp hρ
      have hb := abs_weight_re_sub_mark_le hu c hz.1.2.2.le
      have ht := hh ρ.im ⟨hz.2.1.le, hz.2.2⟩
      have hp := pow_le_pow_left₀ (abs_nonneg (ρ.im - c)) ht 2
      rw [sq_abs] at hp
      have hs : (u * (ρ.im - c)) ^ 2 ≤ (u * h) ^ 2 := by
        simpa only [mul_pow] using mul_le_mul_of_nonneg_left hp (sq_nonneg u)
      have hc := hb.trans (mul_le_mul_of_nonneg_left hs
        (curvature_nonneg _ _ (Real.exp_pos _).le))
      have hm : 0 ≤ (zeroMult ρ : ℝ) := Nat.cast_nonneg _
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        ← mul_sub, abs_mul, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_left hc hm).trans_eq (mul_comm _ _)
    _ = _ := by rw [← Finset.mul_sum, ← windowCount_eq]

/-- All four sides are accounted for before estimating either of the vertical sides. -/
theorem abs_cell_mass_sub_horizontal_le {u c A B h M : ℝ} (hu : 0 ≤ u)
    (hA : 0 < A) (hAB : A ≤ B) (hh : ∀ t ∈ Icc A B, |t - c| ≤ h)
    (hM : ∀ t ∈ Icc A B, ∀ σ : ℝ, σ = -1 ∨ σ = 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + t * I)‖ ≤ M)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    |(cutoffMass B u - cutoffMass A u) - (horizontal u c A B).re| ≤
      stripCurvature u * (u * h) ^ 2 * (Ncount A B : ℝ) +
        verticalConstant u * (u * h) ^ 2 * M * (B - A) := by
  let W := ∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℂ) * weight u c ρ
  let V := vertical u c 2 A B - vertical u c (-1) A B
  have hw : W = V + horizontal u c A B := window_eq_four_sides hA hAB hgoodA hgoodB u c
  have hcent := abs_window_weight_sub_mass_le hu hA.le hAB hh
  have vr := norm_vertical_le (u := u) hAB (Or.inr rfl) hh (fun t ht => hM t ht 2 (Or.inr rfl))
  have vl := norm_vertical_le (u := u) hAB (Or.inl rfl) hh (fun t ht => hM t ht (-1) (Or.inl rfl))
  have hv : |V.re| ≤ verticalConstant u * (u * h) ^ 2 * M * (B - A) := by
    have he := (Complex.abs_re_le_norm V).trans
      (norm_sub_le (vertical u c 2 A B) (vertical u c (-1) A B))
    exact he.trans ((add_le_add vr vl).trans_eq (by unfold verticalConstant; ring))
  have he : (cutoffMass B u - cutoffMass A u) - (horizontal u c A B).re =
      V.re - (W.re - (cutoffMass B u - cutoffMass A u)) := by
    rw [hw, Complex.add_re]
    ring
  rw [he]
  calc
    _ ≤ |V.re| + |W.re - (cutoffMass B u - cutoffMass A u)| := abs_sub _ _
    _ ≤ _ := (add_le_add hv hcent).trans_eq (add_comm _ _)

private theorem sum_increments (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f (j + 1) - f j) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm]; ring

private theorem sum_windowCounts (e : ℕ → ℝ) (hm : Monotone e) (m : ℕ) :
    ∑ j ∈ Finset.range m, (Ncount (e j) (e (j + 1)) : ℝ) = (Ncount (e 0) (e m) : ℝ) := by
  induction m with
  | zero =>
    have hi := Ncount_add (a := e 0) (b := e 0) (c := e 0) le_rfl le_rfl
    have hn : Ncount (e 0) (e 0) = 0 := by omega
    simp [hn]
  | succ m hi =>
    rw [Finset.sum_range_succ, hi]
    exact_mod_cast (Ncount_add (a := e 0) (b := e m) (c := e (m + 1))
      (hm (Nat.zero_le m)) (hm (Nat.le_succ m))).symm

theorem centered_cell_radius_le {e : ℕ → ℝ} {j : ℕ} {h : ℝ}
    (hj : e (j + 1) - e j ≤ 2 * h) (t : ℝ) (ht : t ∈ Icc (e j) (e (j + 1))) :
    |t - center e j| ≤ h := by
  unfold center
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- At every finite regular partition the signed horizontal sum approximates
the complete positive mass with an explicit error. Only the elementary
logarithmic ray bound and the true zero count enter the right-hand side. -/
theorem exists_horizontalMesh_error_bound {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ), 0 ≤ u → ∀ (e : ℕ → ℝ) (m : ℕ) (h : ℝ),
      A ≤ e 0 → Monotone e →
      (∀ j < m, e (j + 1) - e j ≤ 2 * h) →
      (∀ j ≤ m, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ e j) →
      |(cutoffMass (e m) u - cutoffMass (e 0) u) - horizontalMesh u e m| ≤
        stripCurvature u * (u * h) ^ 2 * (Ncount (e 0) (e m) : ℝ) +
        verticalConstant u * (u * h) ^ 2 * (K + Real.log (e m + 8)) * (e m - e 0) := by
  obtain ⟨K, hK, hb⟩ := exists_vertical_budget hA
  refine ⟨K, hK, ?_⟩
  intro u hu e m h he₀ hmono hthin hreg
  let X := stripCurvature u * (u * h) ^ 2
  let Y := verticalConstant u * (u * h) ^ 2 * (K + Real.log (e m + 8))
  have one (j : ℕ) (hj : j < m) :
      |(cutoffMass (e (j + 1)) u - cutoffMass (e j) u) -
          (horizontal u (center e j) (e j) (e (j + 1))).re| ≤
        X * (Ncount (e j) (e (j + 1)) : ℝ) + Y * (e (j + 1) - e j) := by
    have hAj := he₀.trans (hmono (Nat.zero_le j))
    apply abs_cell_mass_sub_horizontal_le hu (hA.trans_le hAj) (hmono (Nat.le_succ _))
      (centered_cell_radius_le (hthin j hj)) _ (hreg j hj.le) (hreg _ hj)
    intro t ht σ hσ
    exact (hb t (hAj.trans ht.1) σ hσ).trans (add_le_add le_rfl
      (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2, hmono hj])))
  have hi := sum_increments (fun j => cutoffMass (e j) u) m
  have hx := sum_windowCounts e hmono m
  rw [← hi, horizontalMesh, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ Finset.range m,
        (X * (Ncount (e j) (e (j + 1)) : ℝ) + Y * (e (j + 1) - e j)) :=
      Finset.sum_le_sum fun j hj => one j (Finset.mem_range.mp hj)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, sum_increments]

/-- On meshes of maximum half-width 1/T both vertical and phase errors tend
to zero absolutely at rate (1+log T)/T, using the actual unconditional zero count. -/
theorem exists_reciprocal_horizontalMesh_error {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e : ℕ → ℝ) (m : ℕ),
      A ≤ e 0 → Monotone e → 9 ≤ e m →
      (∀ j < m, e (j+1) - e j ≤ 2 * (e m)⁻¹) →
      (∀ j ≤ m, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ e j) →
      |(cutoffMass (e m) u - cutoffMass (e 0) u) - horizontalMesh u e m| ≤
        D * ((1 + Real.log (e m)) / (e m)) := by
  obtain ⟨K,hK,hfinite⟩ := exists_horizontalMesh_error_bound hA
  obtain ⟨C,hC,hcount⟩ := exists_count_le_height_log
  let U := stripCurvature u * u^2
  let V := verticalConstant u * u^2
  have hU : 0 ≤ U := mul_nonneg (curvature_nonneg _ _ (Real.exp_pos _).le) (sq_nonneg _)
  have hV : 0 ≤ V := mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨U*C + V*(K+2),by positivity,?_⟩
  intro e m he hmono h9 hthin hreg
  let T := e m
  have h9' : 9 ≤ T := h9
  have hp : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbase : 0 ≤ e 0 := hA.le.trans he
  have hNT : (Ncount (e 0) T : ℝ) ≤ C*T*Real.log T := by
    have hN : (Ncount (e 0) T : ℝ) ≤ (Ncount 0 T : ℝ) := by
      exact_mod_cast Ncount_mono (a := e 0) (b := T) (c := 0) (d := T) hbase le_rfl
    exact hN.trans (hcount T h9')
  have hlogT : Real.log (T+8) ≤ 2 * Real.log T := by
    have hh := Real.log_le_log (by linarith : 0 < T + 8) (by nlinarith : T+8 ≤ T*T)
    rwa [Real.log_mul hp.ne' hp.ne', ← two_mul] at hh
  have hfin := hfinite u hu e m T⁻¹ he hmono hthin hreg
  apply hfin.trans
  have hs : 0 ≤ stripCurvature u * (u*T⁻¹)^2 :=
    mul_nonneg (curvature_nonneg _ _ (Real.exp_pos _).le) (sq_nonneg _)
  have hv : 0 ≤ verticalConstant u * (u*T⁻¹)^2 :=
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hfirst := mul_le_mul_of_nonneg_left hNT hs
  have hbudget : K + Real.log (T+8) ≤ K + 2*Real.log T := add_le_add le_rfl hlogT
  have hlast := mul_le_mul (mul_le_mul_of_nonneg_left hbudget hv)
    (by linarith : T - e 0 ≤ T) (sub_nonneg.mpr (hmono (Nat.zero_le m)))
    (mul_nonneg hv (by linarith : 0 ≤ K + 2*Real.log T))
  calc
    _ ≤ stripCurvature u * (u*T⁻¹)^2 * (C*T*Real.log T) +
        verticalConstant u * (u*T⁻¹)^2 * (K+2*Real.log T) * T := add_le_add hfirst hlast
    _ = (U*C*Real.log T + V*(K+2*Real.log T)) / T := by
      dsimp [U,V]
      field_simp [hp.ne'] <;> ring
    _ ≤ ((U*C+V*(K+2))*(1+Real.log T)) / T := by
      apply div_le_div_of_nonneg_right _ hp.le
      have h₁ := mul_le_mul_of_nonneg_left (by linarith : Real.log T ≤ 1 + Real.log T)
        (mul_nonneg hU hC.le)
      have h₂ := mul_le_mul_of_nonneg_left
        (show K+2*Real.log T ≤ (K+2)*(1+Real.log T) by nlinarith [mul_nonneg hK hlog]) hV
      nlinarith only [h₁,h₂]
    _ = _ := by change _ = (U*C+V*(K+2))*((1+Real.log T)/T); ring

end RiemannResearch.Analysis.PrimeBoundaryMask
