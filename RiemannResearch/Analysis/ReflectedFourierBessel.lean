import RiemannResearch.Analysis.ComplexGramBessel
import RiemannResearch.Analysis.ActualZeroHorizontalExpansion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bessel bound for a reflected Fourier correction

The entire even Taylor series turns a varying cosh mark into one common
mark per Taylor order. A finite Gram bound therefore sums the corrections
over the frequency set. An exponential moment bounds every common mark.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Fourier

/-- Version with a uniform bound on the squared norm of each marked row.
In particular, the bound may itself involve the unmarked difference energy. -/
theorem reflected_fourier_of_moments {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → ℂ) (u : ι → ℝ) (δ : κ → ℝ) {a q D : ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hu : ∀ i, |u i| ≤ q * a) (hD : 0 ≤ D)
    (hmom : ∀ n : ℕ, (∑ i, ‖∑ c, F i c *
      (((a * δ c : ℝ) : ℂ) ^ n / (Nat.factorial n : ℂ))‖ ^ 2) ≤ D) :
    (∑ i, ‖∑ c, F i c * ((Real.cosh (u i * δ c) : ℂ) - 1)‖ ^ 2) ≤
      4 * q ^ 4 * D := by
  classical
  let e (n : ℕ) := 2 * (n + 1)
  let m (n : ℕ) (c : κ) : ℂ := ((a * δ c : ℝ) : ℂ) ^ e n / (Nat.factorial (e n) : ℂ)
  let z (n : ℕ) (i : ι) : ℂ := ∑ c, F i c * m n c
  let t (n : ℕ) (i : ι) : ℂ := ((u i / a : ℝ) : ℂ) ^ e n * z n i
  let y (i : ι) := ∑ c, F i c * ((Real.cosh (u i * δ c) : ℂ) - 1)
  have hsum (i : ι) : HasSum (fun n => t n i) (y i) := by
    have h := hasSum_sum (s := (Finset.univ : Finset κ)) (fun c _ =>
      Complex.hasSum_even_cosh_correction (u i / a) (a * δ c) (F i c))
    have hcancel (c : κ) : u i / a * (a * δ c) = u i * δ c := by field_simp
    simp only [hcancel] at h
    convert h using 1
    funext n
    dsimp only [t,z,m,e]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hz (n : ℕ) : (∑ i, ‖z n i‖ ^ 2) ≤ D := hmom (e n)
  let V (n : ℕ) : EuclideanSpace ℂ ι := WithLp.toLp 2 (t n)
  let U := Real.sqrt D
  let g (n : ℕ) := q ^ 2 * ((1:ℝ)/4) ^ n
  have hg0 (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU2 : U ^ 2 = D := Real.sq_sqrt hD
  have hV (n : ℕ) : ‖V n‖ ≤ g n * U := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hg0 _) hU0)).mp
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hU2]
    change (∑ i, ‖t n i‖ ^ 2) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz n) (sq_nonneg (g n)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [t]
    rw [norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ha]
    refine (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).2 (hu i)) _).trans ?_
    have hq2 : q ^ 2 ≤ 1/4 := by nlinarith only [mul_self_le_mul_self hq hq']
    dsimp only [e,g]
    rw [pow_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg q) hq2 n) (sq_nonneg q)
  have hg (N : ℕ) : (∑ n ∈ Finset.range N, g n) ≤ 2 * q ^ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 1)).sum_le_tsum (Finset.range N)
        (fun n _ => pow_nonneg (by norm_num) n)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    dsimp only [g]
    rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg q), sq_nonneg q]
  have hlim : Tendsto (fun N : ℕ => ∑ i, ‖∑ n ∈ Finset.range N, t n i‖ ^ 2) atTop
      (𝓝 (∑ i, ‖y i‖ ^ 2)) :=
    tendsto_finsetSum _ (fun i _ => (hsum i).tendsto_sum_nat.norm.pow 2)
  apply le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  have hnorm : ‖∑ n ∈ Finset.range N, V n‖ ≤ (2 * q ^ 2) * U := by
    refine (_root_.norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hV n)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hg N) hU0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hU2] at hsq
  refine le_trans (le_of_eq ?_) (hsq.trans_eq (by ring))
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ n ∈ Finset.range N, V n) i = ∑ n ∈ Finset.range N, t n i :=
    map_sum (EuclideanSpace.projₗ (𝕜 := ℂ) i) V (Finset.range N)
  rw [he]

/-- The mass M is the exponential moment at twice the tilt a. The gain q⁴
is in the squared norm, where q bounds the largest frequency divided by a. -/
theorem reflected_fourier_bessel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → ℂ) (u : ι → ℝ) (δ : κ → ℝ) {a q B M : ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hu : ∀ i, |u i| ≤ q * a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, ‖∑ c, F i c * star (F j c)‖ ≤ B)
    (hmass : ∑ c, Real.exp (2 * a * |δ c|) ≤ M) :
    (∑ i, ‖∑ c, F i c * ((Real.cosh (u i * δ c) : ℂ) - 1)‖ ^ 2) ≤
      4 * q ^ 4 * B * M := by
  rw [mul_assoc (4 * q ^ 4)]
  apply reflected_fourier_of_moments F u δ ha hq hq' hu (mul_nonneg hB hM)
  intro n
  let m (c : κ) : ℂ := ((a * δ c : ℝ) : ℂ) ^ n / (Nat.factorial n : ℂ)
  refine (marked_fourier_bessel Finset.univ F m hB (fun i _ => hrow i)).trans
    (mul_le_mul_of_nonneg_left ?_ hB)
  refine (Finset.sum_le_sum (fun c _ => ?_)).trans hmass
  have hbound := Real.pow_div_factorial_le_exp (a * |δ c|)
    (mul_nonneg ha.le (abs_nonneg _)) n
  have hnorm : ‖m c‖ = (a * |δ c|) ^ n / (Nat.factorial n : ℝ) := by
    simp [m, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [hnorm]
  refine (pow_le_pow_left₀ (by positivity) hbound 2).trans_eq ?_
  rw [sq, ← Real.exp_add]
  congr 1
  ring

end RiemannResearch.Fourier
