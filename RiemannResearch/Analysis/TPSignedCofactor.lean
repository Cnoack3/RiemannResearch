import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Signed cofactor envelopes

Elementary bounds for normalized real-root factors and nonpositive cofactors
multiplied by a square. These support the signed cofactor sieve estimates in
the fixed-shift prime-pair program without asserting a prime-pair asymptotic.
-/

open scoped BigOperators
namespace TPSignedCofactor

theorem normalized_root_abs_le_one {x z : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |(z - x) / (1 - x)| ≤ 1 := by
  have hd : 0 < 1 - x := by linarith
  rw [abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem normalized_root_product_bound {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (z : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hx2 : ∀ i ∈ s, x i ≤ 1/2)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |∏ i ∈ s, (z - x i) / (1 - x i)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    have h1 := normalized_root_abs_le_one (hx i (Finset.mem_insert_self _ _))
      (hx2 i (Finset.mem_insert_self _ _)) hz0 hz1
    have h2 := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hx2 j (Finset.mem_insert_of_mem hj))
    calc
      _ ≤ 1 * |∏ j ∈ s, (z - x j) / (1 - x j)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using h2

theorem signed_square_envelope {v g M B : ℝ}
    (hv₁ : -M ≤ v) (hv₂ : v ≤ 0) (hg : |g| ≤ B) (hM : 0 ≤ M) :
    -M * B ^ 2 ≤ v * g ^ 2 ∧ v * g ^ 2 ≤ 0 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg g) hg
  have hg₂ : g ^ 2 ≤ B ^ 2 := by
    rcases abs_le.mp hg with ⟨h₁, h₂⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ B + g by linarith)]
  constructor
  · exact (mul_le_mul_of_nonneg_right hv₁ (sq_nonneg B)).trans
      (mul_le_mul_of_nonpos_left hg₂ hv₂)
  · exact mul_nonpos_of_nonpos_of_nonneg hv₂ (sq_nonneg g)

/-- info: 'TPSignedCofactor.normalized_root_abs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalized_root_abs_le_one
/-- info: 'TPSignedCofactor.normalized_root_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalized_root_product_bound
/-- info: 'TPSignedCofactor.signed_square_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signed_square_envelope


/-- Finite coefficient norm under explicit alternating signs. -/
theorem alternating_coefficient_l1 (s : Finset ℕ) (b : ℕ → ℝ) (k : ℕ)
    (h : ∀ j ∈ s, 0 ≤ (-1 : ℝ)^k * (-1 : ℝ)^j * b j) :
    (∑ j ∈ s, |b j|) = (-1 : ℝ)^k * ∑ j ∈ s, (-1 : ℝ)^j * b j := by
  calc
    _ = ∑ j ∈ s, (-1 : ℝ)^k * ((-1 : ℝ)^j * b j) := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        |b j| = |(-1 : ℝ)^k * (-1 : ℝ)^j * b j| := by simp [abs_mul, abs_pow]
        _ = (-1 : ℝ)^k * ((-1 : ℝ)^j * b j) := by rw [abs_of_nonneg (h j hj), mul_assoc]
    _ = _ := by rw [Finset.mul_sum]

/-- info: 'TPSignedCofactor.alternating_coefficient_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alternating_coefficient_l1

/-- Majorize a finite signed cofactor loss by the masses of its Gaussian shells.
The geometric and prime-counting estimates are independent inputs. -/
theorem cofactor_shell_majorant {ι : Type*} (s : Finset ι)
    (a P : ι → ℝ) (shell : ι → ℕ) (β : ℕ → ℝ) (M η : ℝ)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (ha : ∀ d ∈ s, 0 ≤ a d)
    (hβ : ∀ j ∈ s.image shell, 0 ≤ β j)
    (hP : ∀ d ∈ s, |P d| ≤ M * Real.exp (-η * (shell d : ℝ)^2))
    (hmass : ∀ j ∈ s.image shell,
      (∑ d ∈ s.filter (fun d => shell d = j), a d) ≤ β j) :
    (∑ d ∈ s, a d * |P d|) ≤
      M * ∑ j ∈ s.image shell, β j * Real.exp (-η * (j : ℝ)^2) := by
  classical
  have hmap : ∀ d ∈ s, shell d ∈ s.image shell :=
    fun d hd => Finset.mem_image_of_mem shell hd
  calc
    _ = ∑ j ∈ s.image shell, ∑ d ∈ s.filter (fun d => shell d = j), a d * |P d| :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun d => a d * |P d|)).symm
    _ ≤ ∑ j ∈ s.image shell, (∑ d ∈ s.filter (fun d => shell d = j), a d) *
          (M * Real.exp (-η * (j : ℝ)^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      have hmem := Finset.mem_filter.mp hd
      apply mul_le_mul_of_nonneg_left _ (ha d hmem.1)
      simpa only [hmem.2] using hP d hmem.1
    _ ≤ ∑ j ∈ s.image shell, β j * (M * Real.exp (-η * (j : ℝ)^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hmass j hj)
        (mul_nonneg hM (Real.exp_pos _).le)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- info: 'TPSignedCofactor.cofactor_shell_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cofactor_shell_majorant

end TPSignedCofactor
