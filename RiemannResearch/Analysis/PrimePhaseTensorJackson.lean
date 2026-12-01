import RiemannResearch.Analysis.PrimePassageJacksonMoment
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A normalized finite-torus Jackson packet for dyadic sampling

The real kernel is the product of the squared Fejér densities. Its complex
extension has one constant term and a finite, explicit signed-character
expansion on the integer cube of radius 2(H−1). The normalized transport cost
uses the sum of the period-one circle geodesic distances.
-/

noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace RiemannResearch.Analysis.FractionalFejer
private abbrev Quad (H : ℕ) := Fin H × Fin H × Fin H × Fin H

private def quadMode {H : ℕ} (q : Quad H) : ℤ := jacksonMode q.1 q.2.1 q.2.2.1 q.2.2.2

/-- All integer frequencies in the circle packet's doubled one-sided degree. -/
def jacksonFrequencies (H : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * ((H - 1 : ℕ) : ℤ))) (2 * ((H - 1 : ℕ) : ℤ))

theorem jacksonFrequency_mem (H : ℕ) (k : ℤ) :
    k ∈ jacksonFrequencies H ↔ |k| ≤ 2 * ((H - 1 : ℕ) : ℤ) := by
  simp only [jacksonFrequencies, Finset.mem_Icc, abs_le]

private theorem quad_mem {H : ℕ} (q : Quad H) : quadMode q ∈ jacksonFrequencies H :=
  (jacksonFrequency_mem _ _).2 (jacksonMode_abs_le _ _ _ _)

/-- Summing by equal signed frequencies gives the exact integral coefficients in
the doubled degree box, with one term for each integer frequency. -/
theorem jacksonDensity_eq_coeff_sum (H : ℕ) (t : Circle₁) :
    (jacksonDensity H t : ℂ) =
      ∑ k ∈ jacksonFrequencies H, jacksonCoefficient H k * fourier k t := by
  classical
  let c : ℂ := (jacksonMass H : ℂ)⁻¹
  let V (q : Quad H) : Circle₁ → ℂ := fourier (quadMode q)
  have hex : (fun u : Circle₁ => (jacksonDensity H u : ℂ)) =
      c • ∑ q : Quad H, V q := by
    funext u
    rw [jacksonDensity_fourier_sum]
    simp only [c, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Quad, Fintype.sum_prod_type,
      V, quadMode]
  have hi (q : Quad H) : Integrable (V q) haarAddCircle :=
    (fourier (T := (1 : ℝ)) (quadMode q)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcoeff (k : ℤ) :
      jacksonCoefficient H k = c * ∑ q : Quad H, (if quadMode q = k then (1 : ℂ) else 0) := by
    change fourierCoeff (fun u : Circle₁ => (jacksonDensity H u : ℂ)) k = _
    rw [hex, fourierCoeff.const_smul, fourierCoeff.sum _ V (fun q _ => hi q)]
    simp only [smul_eq_mul, Finset.sum_apply, V, fourierCoeff_fourier, Pi.single_apply]
    apply congrArg (c * ·)
    apply Finset.sum_congr rfl
    intro q _
    by_cases he : quadMode q = k
    · simp [he]
    · simp [he, Ne.symm he]
  have hgroup : (∑ k ∈ jacksonFrequencies H,
      (∑ q : Quad H, (if quadMode q = k then (1 : ℂ) else 0)) * fourier k t) =
        ∑ q : Quad H, V q t := by
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    simp [quad_mem, V]
  calc
    _ = c * ∑ q : Quad H, V q t := by
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using congrFun hex t
    _ = _ := by
      rw [← hgroup, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hcoeff]
      ring

end RiemannResearch.Analysis.FractionalFejer

namespace RiemannResearch.Analysis.PrimePhasePassage.TensorJackson
open PrimeTorusHaar FractionalFejer
variable {ι : Type*} [Fintype ι]

private theorem continuous_density (H : ℕ) : Continuous (jacksonDensity H) := by
  unfold jacksonDensity dirichlet
  fun_prop

/-- Product Jackson probability density on the period-one prime phase torus. -/
def kernel (ι : Type*) [Fintype ι] (H : ℕ) : C(Torus ι, ℝ) :=
  ⟨fun x => ∏ j, jacksonDensity H (x j), by
    apply continuous_finsetProd
    intro j _
    exact (continuous_density H).comp (continuous_apply j)⟩

def complexKernel (ι : Type*) [Fintype ι] (H : ℕ) : C(Torus ι, ℂ) :=
  ⟨fun x => (kernel ι H x : ℂ), Complex.continuous_ofReal.comp (kernel ι H).continuous⟩

theorem kernel_nonneg {H : ℕ} (hH : 0 < H) (x : Torus ι) : 0 ≤ kernel ι H x :=
  Finset.prod_nonneg (fun j _ => jacksonDensity_nonneg hH (x j))

theorem kernel_mass (ι : Type*) [Fintype ι] {H : ℕ} (hH : 0 < H) :
    ∫ x : Torus ι, kernel ι H x ∂haar ι = 1 := by
  change (∫ x : Torus ι, ∏ j, jacksonDensity H (x j) ∂Measure.pi
    (fun _ : ι => haarAddCircle (T := (1 : ℝ)))) = 1
  rw [integral_fintype_prod_eq_prod (fun _ : ι => jacksonDensity H)]
  simp only [jacksonDensity_mass hH, Finset.prod_const_one]

/-- Fourier coefficient on the multidimensional signed lattice. -/
def coefficient (H : ℕ) (k : ι → ℤ) : ℂ := ∏ j, jacksonCoefficient H (k j)

theorem coefficient_zero (ι : Type*) [Fintype ι] {H : ℕ} (hH : 0 < H) :
    coefficient H (0 : ι → ℤ) = 1 := by
  simp [coefficient, jacksonCoefficient_zero hH]

theorem coefficient_norm_le_one {H : ℕ} (hH : 0 < H) (k : ι → ℤ) :
    ‖coefficient H k‖ ≤ 1 := by
  rw [coefficient, norm_prod]
  calc
    _ ≤ ∏ _j : ι, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => jacksonCoefficient_norm_le_one hH (k j))
    _ = 1 := by simp

/-- The product coefficients are the Haar Fourier coefficients of the actual
nonnegative normalized density. -/
theorem coefficient_eq_haar (H : ℕ) (k : ι → ℤ) :
    coefficient H k = haarIntegral (complexKernel ι H * star (character k)) := by
  classical
  rw [haarIntegral_apply]
  have hX (x : Torus ι) : complexKernel ι H x = ∏ j, (jacksonDensity H (x j) : ℂ) :=
    map_prod (algebraMap ℝ ℂ) _ _
  have hp (x : Torus ι) :
      (complexKernel ι H * star (character k)) x =
        ∏ j, fourier (-(k j)) (x j) * (jacksonDensity H (x j) : ℂ) := by
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def,
      hX, character_apply, map_prod, fourier_neg, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact mul_comm _ _
  simp_rw [hp, haar]
  rw [integral_fintype_prod_eq_prod (fun (j : ι) (t : Circle₁) =>
    fourier (-(k j)) t * (jacksonDensity H t : ℂ))]
  rfl

private def latticeEmbedding (ι : Type*) (H : ℕ) :
    (ι → ↥(jacksonFrequencies H)) ↪ (ι → ℤ) :=
  ⟨fun b j => (b j : ℤ), fun _ _ h => funext fun j => Subtype.ext (congrFun h j)⟩

def frequencyBox (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℤ) := by
  classical
  exact Finset.univ.map (latticeEmbedding ι H)

def nonzeroModes (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℤ) := by
  classical
  exact (frequencyBox ι H).erase 0

theorem mem_frequencyBox (H : ℕ) (k : ι → ℤ) :
    k ∈ frequencyBox ι H ↔ ∀ j, |k j| ≤ 2 * ((H - 1 : ℕ) : ℤ) := by
  classical
  change k ∈ Finset.univ.map (latticeEmbedding ι H) ↔ _
  constructor
  · intro hk
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hk
    intro j
    exact (jacksonFrequency_mem _ _).1 (b j).property
  · intro h
    let b : ι → ↥(jacksonFrequencies H) := fun j => ⟨k j, (jacksonFrequency_mem _ _).2 (h j)⟩
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

theorem mem_nonzeroModes (H : ℕ) (k : ι → ℤ) :
    k ∈ nonzeroModes ι H ↔ k ≠ 0 ∧ ∀ j, |k j| ≤ 2 * ((H - 1 : ℕ) : ℤ) := by
  classical
  simp only [nonzeroModes, Finset.mem_erase, mem_frequencyBox]

/-- Exact expansion with one term per signed frequency in the integer box. -/
theorem complexKernel_eq_fullSum (ι : Type*) [Fintype ι] (H : ℕ) :
    complexKernel ι H = ∑ k ∈ frequencyBox ι H, coefficient H k • character k := by
  classical
  ext x
  have hX : complexKernel ι H x = ∏ j, (jacksonDensity H (x j) : ℂ) :=
    map_prod (algebraMap ℝ ℂ) _ _
  have hj (j : ι) : (jacksonDensity H (x j) : ℂ) =
      ∑ a : ↥(jacksonFrequencies H), jacksonCoefficient H (a : ℤ) * fourier (a : ℤ) (x j) := by
    exact (jacksonDensity_eq_coeff_sum H (x j)).trans
      (Finset.sum_coe_sort (jacksonFrequencies H)
        (fun a : ℤ => jacksonCoefficient H a * fourier a (x j))).symm
  rw [hX]
  simp_rw [hj]
  rw [Fintype.prod_sum (fun (j : ι) (a : ↥(jacksonFrequencies H)) =>
      jacksonCoefficient H (a : ℤ) * fourier (a : ℤ) (x j))]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, frequencyBox,
    Finset.sum_map, Function.comp_apply, coefficient, character_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib]
  rfl

/-- Constant-plus-nonzero-mode form for the dyadic empirical Fourier comparison. -/
theorem complexKernel_eq_packet (ι : Type*) [Fintype ι] {H : ℕ} (hH : 0 < H) :
    complexKernel ι H = 1 + ∑ k ∈ nonzeroModes ι H, coefficient H k • character k := by
  classical
  have hz : (0 : ι → ℤ) ∈ frequencyBox ι H := by
    apply (mem_frequencyBox _ _).2
    intro j
    simp
  have hcz : character (0 : ι → ℤ) = 1 := by ext x; simp [character_apply]
  rw [complexKernel_eq_fullSum, ← Finset.add_sum_erase _ _ hz]
  simp only [coefficient_zero ι hH, one_smul, hcz, nonzeroModes]

private theorem kernel_norm_marginal {H : ℕ} (hH : 0 < H) (p : ι) :
    ∫ x : Torus ι, kernel ι H x * ‖x p‖ ∂haar ι =
      ∫ t : Circle₁, jacksonDensity H t * ‖t‖ ∂haarAddCircle := by
  classical
  let q (j : ι) (t : Circle₁) := jacksonDensity H t * (if j = p then ‖t‖ else 1)
  have hprod (x : Torus ι) : kernel ι H x * ‖x p‖ = ∏ j, q j (x j) := by
    change (∏ j, jacksonDensity H (x j)) * ‖x p‖ = _
    simp only [q, Finset.prod_mul_distrib]
    simp
  simp_rw [hprod, haar]
  rw [integral_fintype_prod_eq_prod q]
  have hq (j : ι) : (∫ t : Circle₁, q j t ∂haarAddCircle) =
      if j = p then (∫ t : Circle₁, jacksonDensity H t * ‖t‖ ∂haarAddCircle) else 1 := by
    by_cases h : j = p
    · simp only [q, if_pos h]
    · simp only [q, if_neg h, mul_one, jacksonDensity_mass hH]
  simp_rw [hq]
  simp

/-- Under the Jackson noise law the mean sum of geodesic coordinate travel
is at most the number of coordinates divided by the width. -/
theorem kernel_geodesicCost_le (ι : Type*) [Fintype ι] {H : ℕ} (hH : 0 < H) :
    (∫ x : Torus ι, kernel ι H x * ∑ j, ‖x j‖ ∂haar ι) ≤ (Fintype.card ι : ℝ) / H := by
  have hi (j : ι) : Integrable (fun x : Torus ι => kernel ι H x * ‖x j‖) (haar ι) :=
    ((kernel ι H).continuous.mul (continuous_apply j).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ ∑ _j : ι, (1 / (H : ℝ)) := Finset.sum_le_sum fun j _ =>
      (kernel_norm_marginal hH j).trans_le (jacksonDensity_geodesicMoment_le hH)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

end RiemannResearch.Analysis.PrimePhasePassage.TensorJackson
