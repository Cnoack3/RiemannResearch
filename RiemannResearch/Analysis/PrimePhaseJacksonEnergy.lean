import RiemannResearch.Analysis.PrimePhaseTensorJackson
import RiemannResearch.Analysis.DyadicMarkedAtomSmoothing
import RiemannResearch.Analysis.PrimeTorusFourierProducts

/-!
# Squared geodesic transport for tensor squared Fejér smoothing

Period-one angles. The radial factor (2π)² is applied at the passage step.
Retain the mark through the density repair, paying only the linear distance
for that repair since squared distance has Lipschitz constant one here.
-/
noncomputable section
open MeasureTheory AddCircle Set
open scoped ENNReal NNReal
namespace RiemannResearch.Analysis.FractionalFejer

theorem jackson_second {H : ℕ} (hH : 0 < H) :
    (∫ t : Circle₁, jacksonDensity H t * ‖t‖ ^ 2 ∂haarAddCircle) ≤ 1 / (H : ℝ)^2 := by
  have hHp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hMp := jacksonMass_pos hH
  have hc : Continuous (fun t : Circle₁ => ‖dirichlet H t‖) := by
    unfold dirichlet
    fun_prop
  have hh : (∫ t : Circle₁, ‖dirichlet H t‖ ^ 2 ∂haarAddCircle) = H := by
    have hm := normalized_dirichlet_mass hH
    rw [integral_div, div_eq_iff hHp.ne'] at hm
    simpa only [one_mul] using hm
  have hpoint (t : Circle₁) :
      jacksonDensity H t * ‖t‖ ^ 2 ≤ ‖dirichlet H t‖ ^ 2 / (4 * jacksonMass H) := by
    have h := mul_le_mul_of_nonneg_left (four_mul_norm_le_chord t)
      (norm_nonneg (dirichlet H t))
    rw [← norm_mul, dirichlet_mul_first_sub_one] at h
    have hx : ‖dirichlet H t‖ * (4 * ‖t‖) ≤ 2 := by
      refine h.trans ((norm_sub_le _ _).trans ?_)
      norm_num [fourier_apply, Circle.norm_coe]
    have hs := pow_le_pow_left₀ (by positivity) hx 2
    unfold jacksonDensity
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖dirichlet H t‖)]
  have hi : Integrable (fun t : Circle₁ => jacksonDensity H t * ‖t‖ ^ 2) haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold jacksonDensity
    fun_prop
  refine (integral_mono hi (((hc.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).div_const _) hpoint).trans ?_
  simp only [Pi.pow_apply]
  rw [integral_div, hh, div_le_div_iff₀ (by positivity) (by positivity), jacksonMass_eq]
  nlinarith [pow_nonneg hHp.le 3]

end RiemannResearch.Analysis.FractionalFejer

namespace RiemannResearch.Analysis.PrimePhasePassage.TensorJackson
open PrimeTorusHaar FractionalFejer
variable {ι : Type*} [Fintype ι]

private theorem kernel_sq_marginal {H : ℕ} (hH : 0 < H) (p : ι) :
    ∫ x : Torus ι, kernel ι H x * ‖x p‖ ^ 2 ∂haar ι =
      ∫ t : Circle₁, jacksonDensity H t * ‖t‖ ^ 2 ∂haarAddCircle := by
  classical
  let q (j : ι) (t : Circle₁) := jacksonDensity H t * (if j = p then ‖t‖ ^ 2 else 1)
  have hprod (x : Torus ι) : kernel ι H x * ‖x p‖ ^ 2 = ∏ j, q j (x j) := by
    change (∏ j, jacksonDensity H (x j)) * ‖x p‖ ^ 2 = _
    simp only [q, Finset.prod_mul_distrib]
    simp
  simp_rw [hprod, haar]
  rw [integral_fintype_prod_eq_prod q]
  have hq (j : ι) : (∫ t : Circle₁, q j t ∂haarAddCircle) =
      if j = p then (∫ t : Circle₁, jacksonDensity H t * ‖t‖ ^ 2 ∂haarAddCircle) else 1 := by
    by_cases h : j = p
    · simp only [q, if_pos h]
    · simp only [q, if_neg h, mul_one, jacksonDensity_mass hH]
  simp_rw [hq]
  simp

theorem kernel_second (ι : Type*) [Fintype ι] {H : ℕ} (hH : 0 < H) :
    (∫ x : Torus ι, kernel ι H x * ∑ j, ‖x j‖ ^ 2 ∂haar ι) ≤ (Fintype.card ι : ℝ) / H ^ 2 := by
  have hi (j : ι) : Integrable (fun x : Torus ι => kernel ι H x * ‖x j‖ ^ 2) (haar ι) :=
    ((kernel ι H).continuous.mul ((continuous_apply j).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ ∑ _j : ι, (1 / (H : ℝ) ^ 2) := Finset.sum_le_sum fun j _ =>
      (kernel_sq_marginal hH j).trans_le (jackson_second hH)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.TensorJackson.kernel_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_second

end RiemannResearch.Analysis.PrimePhasePassage.TensorJackson

/-!
# Parseval for the marked squared Fejér mixture

The smoothing coefficient at k is the Jackson coefficient times the
conjugated empirical character. Each signed frequency occurs only once.
-/

open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.TensorJackson
open PrimeTorusHaar FractionalFejer DyadicAngularCoupling

variable {ι I : Type*} [Fintype ι] [Fintype I]

theorem packet_energy (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) :
    (∫ x, ‖∑ k ∈ s, c k * character k x‖ ^ 2 ∂haar ι) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  classical
  let F := ∑ k ∈ s, c k • character k
  have hprod : F * star F =
      ∑ k ∈ s, ∑ l ∈ s, (c k * conj (c l)) • character (k - l) := by
    ext x
    simp only [F, ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, Complex.star_def, smul_eq_mul, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, ← character_mul_star]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have he : haarIntegral (F * star F) = ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hprod, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_sum, Finset.sum_eq_single_of_mem k hk]
    · rw [map_smul, haarIntegral_character_eq, if_pos (sub_self k), smul_eq_mul, mul_one,
        Complex.mul_conj, Complex.sq_norm]
    · intro l _ h
      rw [map_smul, haarIntegral_character_eq, if_neg (sub_ne_zero.mpr (Ne.symm h)), smul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← he, haarIntegral_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, Complex.star_def, smul_eq_mul, Complex.mul_conj, Complex.sq_norm]

private theorem character_sub_point (k : ι → ℤ) (x y : Torus ι) :
    character k (x - y) = character k x * conj (character k y) := by
  classical
  have hs (j : ℤ) (u v : AddCircle (1 : ℝ)) :
      fourier j (u - v) = fourier j u * conj (fourier j v) := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
      AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [character_apply, character_apply, character_apply, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => hs (k j) (x j) (y j))

def empirical (a : I → Torus ι) (k : ι → ℤ) : ℂ :=
  (∑ i, character k (a i)) / (Fintype.card I : ℂ)

def mixture (a : I → Torus ι) (H : ℕ) (x : Torus ι) : ℝ :=
  mixtureDensity Finset.univ (fun _ : I => (Fintype.card I : ℝ≥0)⁻¹) a id (kernel ι H) x

theorem mixture_expansion [Nonempty I] (a : I → Torus ι) {H : ℕ} (hH : 0 < H) (x : Torus ι) :
    (mixture a H x : ℂ) - 1 =
      ∑ k ∈ nonzeroModes ι H, (coefficient H k * conj (empirical a k)) * character k x := by
  classical
  have hN : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx (i : I) : (kernel ι H (x - a i) : ℂ) =
      1 + ∑ k ∈ nonzeroModes ι H, coefficient H k *
        (character k x * conj (character k (a i))) := by
    change complexKernel ι H (x - a i) = _
    rw [complexKernel_eq_packet ι hH]
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, character_sub_point]
  have he := equal_weight_mixture Finset.univ a id (kernel ι H) x
  simp only [Finset.card_univ, id_eq] at he
  unfold mixture
  rw [he, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hx]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    add_div, div_self hN, add_sub_cancel_left, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [empirical, map_div₀, map_natCast, map_sum, ← Finset.mul_sum]
  ring

theorem count_modes (ι : Type*) [Fintype ι] (H : ℕ) :
    ((nonzeroModes ι H).card : ℝ) ≤ (4 * (H : ℝ) + 1) ^ Fintype.card ι := by
  classical
  refine (Nat.cast_le.mpr (Finset.card_le_card
    (show nonzeroModes ι H ⊆ frequencyBox ι H from Finset.erase_subset _ _))).trans ?_
  rw [frequencyBox, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    jacksonFrequencies, Int.card_Icc]
  exact_mod_cast Nat.pow_le_pow_left (show
    (2 * ((H - 1 : ℕ) : ℤ) + 1 - -(2 * ((H - 1 : ℕ) : ℤ))).toNat ≤ 4 * H + 1 by omega)
      (Fintype.card ι)

theorem mixture_energy [Nonempty I] (a : I → Torus ι) {H : ℕ} (hH : 0 < H)
    {b : ℝ} (hb : ∀ k ∈ nonzeroModes ι H, ‖empirical a k‖ ≤ b) :
    (∫ x, |1 - mixture a H x| ^ 2 ∂haar ι) ≤
      (4 * (H : ℝ) + 1) ^ Fintype.card ι * b ^ 2 := by
  let c := fun k => coefficient H k * conj (empirical a k)
  have he (x : Torus ι) : |1 - mixture a H x| =
      ‖∑ k ∈ nonzeroModes ι H, c k * character k x‖ := by
    rw [← mixture_expansion a hH x, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simp_rw [he]
  rw [packet_energy]
  calc
    _ ≤ ∑ _k ∈ nonzeroModes ι H, b ^ 2 := by
      refine Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold c
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (coefficient_norm_le_one hH k)).trans (hb k hk)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count_modes ι H) (sq_nonneg _)

theorem mixture_l1 (a : I → Torus ι) (H : ℕ) {b : ℝ} (hb : 0 < b)
    (hs : (∫ x, |1 - mixture a H x| ^ 2 ∂haar ι) ≤ b ^ 2) :
    (∫ x, |1 - mixture a H x| ∂haar ι) ≤ b := by
  let f := fun x => |1 - mixture a H x|
  have hc : Continuous f := (continuous_const.sub
    (mixture_continuous Finset.univ (fun _ : I => (Fintype.card I : ℝ≥0)⁻¹) a id
      (kernel ι H))).abs
  have hi := hc.integrable_of_hasCompactSupport (μ := haar ι) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => f x ^ 2) (haar ι) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : (∫ x, (2*b) * f x ∂haar ι) ≤ ∫ x, f x ^ 2 + b ^ 2 ∂haar ι :=
    integral_mono (hi.const_mul _) (hj.add (integrable_const _)) fun x => by
      nlinarith only [sq_nonneg (f x - b)]
  rw [integral_const_mul, integral_add hj (integrable_const _), integral_const] at hl
  simp only [probReal_univ, one_smul] at hl
  change (∫ x, f x ^ 2 ∂haar ι) ≤ b ^ 2 at hs
  change (∫ x, f x ∂haar ι) ≤ b
  apply le_of_mul_le_mul_left _ hb
  linarith only [hl,hs]

/--
info: 'RiemannResearch.Analysis.PrimePhasePassage.TensorJackson.mixture_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixture_energy

end RiemannResearch.Analysis.PrimePhasePassage.TensorJackson
