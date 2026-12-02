import RiemannResearch.Analysis.PrimePhaseTensorFejer
import RiemannResearch.Analysis.DyadicBinSmoothing

/-!
# The ordinary positive Fejér packet for a dyadic bin

Source: the user-provided dyadic coupling. The degree is `D`, the width is
`D + 1`, and the Fourier cube consists of differences of two box indices.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.DyadicFejerPacket
open PrimeTorusHaar PrimePhasePassage.TensorFejer FractionalFejer DyadicBinSmoothing

def density (P : Finset ℕ) (D : ℕ) : C(Torus P, ℝ) :=
  ⟨fun x => boxDensity P D x 0, by
    unfold boxDensity circleWeight dirichlet
    fun_prop⟩

def complexDensity (P : Finset ℕ) (D : ℕ) : C(Torus P, ℂ) :=
  ⟨fun x => (density P D x : ℂ), Complex.continuous_ofReal.comp (density P D).continuous⟩

theorem density_nonneg (P : Finset ℕ) (D : ℕ) (x : Torus P) : 0 ≤ density P D x :=
  boxDensity_nonneg P D x 0

theorem density_mass (P : Finset ℕ) (D : ℕ) :
    ∫ x, density P D x ∂haar P = 1 := by
  simp only [density, ContinuousMap.coe_mk, boxDensity, Pi.zero_apply, sub_zero, haar]
  rw [integral_fintype_prod_eq_prod (fun _ : P => circleWeight D)]
  simp only [circleWeight, normalized_dirichlet_mass (Nat.succ_pos D), prod_const_one]

theorem geodesic_moment (P : Finset ℕ) (D : ℕ) :
    (∫ x, density P D x * ∑ j, ‖x j‖ ∂haar P) ≤
      Fintype.card P * (6 * Real.log (1 + ((D+1 : ℕ) : ℝ)/2) / ((D+1 : ℕ) : ℝ) / 4) := by
  classical
  let w := circleWeight D
  have hm : (∫ t, w t ∂AddCircle.haarAddCircle) = 1 := normalized_dirichlet_mass (Nat.succ_pos D)
  have hcoord (p : P) : (∫ x, density P D x * ‖x p‖ ∂haar P) =
      ∫ t, w t * ‖t‖ ∂AddCircle.haarAddCircle := by
    let q (j : P) (t : Circle₁) := w t * (if j = p then ‖t‖ else 1)
    have he (x : Torus P) : density P D x * ‖x p‖ = ∏ j, q j (x j) := by
      simp only [q, prod_mul_distrib, density, ContinuousMap.coe_mk, boxDensity,
        Pi.zero_apply, sub_zero, w]
      simp
    simp_rw [he, haar]
    rw [integral_fintype_prod_eq_prod q]
    have hq (j : P) : (∫ t, q j t ∂AddCircle.haarAddCircle) =
        if j = p then (∫ t, w t * ‖t‖ ∂AddCircle.haarAddCircle) else 1 := by
      by_cases hj : j = p <;> simp [q, hj, hm]
    simp_rw [hq]
    simp
  simp_rw [Finset.mul_sum]
  have hi (j : P) : Integrable (fun x : Torus P => density P D x * ‖x j‖) (haar P) :=
    ((density P D).continuous.mul (continuous_apply j).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [hcoord]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (normalized_dirichlet_normMoment_le (Nat.succ_pos D))
    (Nat.cast_nonneg _)

/-- Grouping equal difference modes pays the Fourier budget only once per mode. -/
theorem packet_representation (P : Finset ℕ) (D : ℕ) :
    ∃ (s : Finset (P → ℤ)) (c : (P → ℤ) → ℂ),
      complexDensity P D = packet s c ∧
      (∀ k ∈ s, k ≠ 0 ∧ ∀ j, |k j| ≤ (D : ℤ)) ∧ (∀ k ∈ s, ‖c k‖ ≤ 1) := by
  classical
  let B := P → Fin (D + 1)
  let m : B → P → ℤ := boxMode (P := P) (H := D)
  let diff (q : B × B) := m q.1 - m q.2
  let S := Finset.univ.image diff
  let N := Fintype.card B
  have hN : 0 < N := Fintype.card_pos
  let coeff (k : P → ℤ) : ℝ :=
    (∑ i : B, ∑ j : B, if m i - m j = k then (1 : ℝ) else 0) / N
  have hi := injective_boxMode P D
  have h0 (i j : B) : m i - m j = 0 ↔ i = j := sub_eq_zero.trans hi.eq_iff
  have hc0 : coeff 0 = 1 := by
    have hdiag (i : B) : (∑ j : B, if m i - m j = 0 then (1:ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hne
        simp [h0,Ne.symm hne]
      · simp
    simp only [coeff,hdiag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast hN.ne' : (N:ℝ) ≠ 0)
  have hz : (0 : P → ℤ) ∈ S := by
    exact Finset.mem_image.mpr ⟨(0,0), Finset.mem_univ _, sub_self _⟩
  have hc (k : P → ℤ) : ‖(coeff k : ℂ)‖ ≤ 1 := by
    have hrow (i : B) : (∑ j : B, if m i - m j = k then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h : ∃ j, m i - m j = k
      · obtain ⟨j, hj⟩ := h
        have he (l : B) : m i - m l = k ↔ l = j := by
          rw [← hj, sub_right_inj]
          exact hi.eq_iff
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro l _ hne
          simp [he,hne]
        · simp
      · push Not at h
        simp [h]
    have hn : 0 ≤ coeff k := by unfold coeff; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    apply (div_le_one (by exact_mod_cast hN : (0:ℝ) < N)).2
    simpa [N] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  refine ⟨S.erase 0, fun k => coeff k, ?_, ?_, fun k _ => hc k⟩
  · ext x
    have hpow := congrArg (fun f : C(Torus P,ℂ) => f 0) (translatedPacket_power m x)
    have hcchar (k : P → ℤ) : character k (0 : Torus P) = 1 := by
      simp [character_apply, fourier_apply]
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hcchar, map_one, mul_one] at hpow
    have hgroup : (∑ k ∈ S, (coeff k : ℂ) * character k x) =
        (∑ i : B, ∑ j : B, character (m i - m j) x) / N := by
      simp only [coeff, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, div_mul_eq_mul_div,
        ← Finset.sum_div, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hmem : m i - m j ∈ S := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
      simp [hmem]
    change (boxDensity P D x 0 : ℂ) = _
    rw [← box_translatedPacket_norm, Complex.ofReal_div, Complex.ofReal_natCast, hpow, ← hgroup,
      ← Finset.add_sum_erase _ _ hz, hc0]
    simp [packet, character_apply]
  · intro k hk
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨hne, fun p => ?_⟩
    change |((i p).val : ℤ) - ((j p).val : ℤ)| ≤ D
    rw [abs_le]
    have hi' := (i p).isLt
    have hj' := (j p).isLt
    omega

end RiemannResearch.Analysis.DyadicFejerPacket
