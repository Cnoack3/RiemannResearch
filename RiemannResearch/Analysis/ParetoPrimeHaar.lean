import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.CompactGaugeOrbitLaw
import RiemannResearch.Analysis.InfiniteTorusCharacters
import RiemannResearch.RH.ParetoWeights
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Infinite prime-torus realization of the complex Pareto coefficients

Source: Christian Noack, user-provided reflected Landau rows note, §1,
15 December 2026. Build each positive integer from a word of primes and
prove orthogonality using the action of the logarithmic one-parameter group.
Only finite characters are evaluated along the orbit.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.ParetoPrimeHaar
open CompactCharacter CompactGaugeOrbitLaw ActualInfinitePrimeTorus
open RiemannResearch.RH.Pareto

theorem word_exists (n : ℕ) (hn : 0 < n) :
    ∃ w : List (Nat.Primes × ℤ), wordFrequency w = Real.log n ∧
      ∀ i ∈ w, i.2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨[], by simp [wordFrequency, h], by simp⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have he := Nat.mul_div_cancel' hd
    have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    obtain ⟨w, hw, hw'⟩ := ih (n / p) (Nat.div_lt_self hn hp.one_lt) hm
    refine ⟨(⟨p,hp⟩,1) :: w, ?_, ?_⟩
    · have he' : (p : ℝ) * ((n / p : ℕ) : ℝ) = n := by exact_mod_cast he
      have pp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simpa [wordFrequency, hw, Real.log_mul pp (Nat.cast_ne_zero.mpr hm.ne')] using
        congrArg Real.log he'
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rfl
      · exact hw' _ hi

def word (n : ℕ) := (word_exists (n + 1) (Nat.succ_pos _)).choose

def chi (n : ℕ) : C(PrimeTorus, ℂ) := character (word n)

theorem chi_orbit (n : ℕ) (t : ℝ) :
    chi n (phasePoint t) = ZeroOrdinate.phase (Real.log ((n : ℝ) + 1)) t := by
  rw [chi, character_phasePoint]
  have h : wordFrequency (word n) = Real.log ((n + 1 : ℕ) : ℝ) :=
    (word_exists (n + 1) (Nat.succ_pos _)).choose_spec.1
  simp [h]

theorem chi_mul (n : ℕ) (z y : PrimeTorus) : chi n (z * y) = chi n z * chi n y := by
  unfold chi
  generalize word n = w
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨p,k⟩
    simp only [character, ContinuousMap.mul_apply, ih]
    change (((z p * y p) ^ k : Circle) : ℂ) * _ = _
    rw [mul_zpow, Circle.coe_mul]
    change _ = (((z p) ^ k : Circle) : ℂ) * _ * ((((y p) ^ k : Circle) : ℂ) * _)
    ring

theorem chi_norm (n : ℕ) (z : PrimeTorus) : ‖chi n z‖ = 1 := by
  unfold chi
  generalize word n = w
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨p,k⟩
    simp only [character, ContinuousMap.mul_apply, norm_mul, ih, mul_one]
    exact Circle.norm_coe _

variable (μ : Measure PrimeTorus) [IsProbabilityMeasure μ]

def vector (n : ℕ) : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (chi n)

theorem haar_pair (n m : ℕ) :
    inner ℂ (vector μ n) (vector μ m) = ∫ z, chi m z * conj (chi n z) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (chi n),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (chi m)] with z hn hm
  rw [vector, vector, hn, hm]
  rfl

theorem chi_pair (n m : ℕ) (hne : n ≠ m) :
    ∃ z, chi m z * conj (chi n z) = -1 := by
  let a := Real.log ((n : ℝ) + 1)
  let b := Real.log ((m : ℝ) + 1)
  have h : b - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h' := Real.log_injOn_pos (show (m : ℝ) + 1 ∈ Set.Ioi 0 from by
      simp only [Set.mem_Ioi]; positivity) (show (n : ℝ) + 1 ∈ Set.Ioi 0 from by
      simp only [Set.mem_Ioi]; positivity) he
    exact hne (by exact_mod_cast (add_right_cancel h').symm)
  refine ⟨phasePoint (Real.pi / (b - a)), ?_⟩
  rw [chi_orbit, chi_orbit, ZeroOrdinate.phase, ZeroOrdinate.phase, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  congr 1
  change ((b * (Real.pi / (b - a)) : ℝ) : ℂ) * Complex.I +
    conj (((a * (Real.pi / (b - a)) : ℝ) : ℂ) * Complex.I) = _
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul,
    ← Complex.ofReal_sub, ← sub_mul, mul_div_cancel₀ _ h]

variable [μ.IsMulLeftInvariant]

theorem orthonormal : Orthonormal ℂ (vector μ) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [haar_pair]
  split
  next h =>
    subst m
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]
  next h =>
    obtain ⟨x,hx⟩ := chi_pair n m h
    let F (z : PrimeTorus) := chi m z * conj (chi n z)
    have he : (fun z => F (x * z)) = fun z => -F z := by
      funext z
      unfold F
      rw [chi_mul, chi_mul, map_mul, mul_mul_mul_comm, hx, neg_one_mul]
    have hh := integral_mul_left_eq_self F x (μ := μ)
    rw [he, integral_neg] at hh
    exact neg_eq_self.mp hh

def coeff (f : ℕ → ℂ) (n : ℕ) : ℂ := Real.sqrt (paretoWeight n) * f n

theorem coeff_sq (f : ℕ → ℂ) (n : ℕ) :
    ‖coeff f n‖ ^ 2 = paretoWeight n * ‖f n‖ ^ 2 := by
  rw [coeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (paretoWeight_pos n).le]

def FiniteEnergy (f : ℕ → ℂ) : Prop :=
  Summable (fun n => paretoWeight n * ‖f n‖ ^ 2)

def encode (f : ℕ → ℂ) : Lp ℂ 2 μ := ∑' n, coeff f n • vector μ n

theorem encode_series (f : ℕ → ℂ) (hf : FiniteEnergy f) :
    HasSum (fun n => coeff f n • vector μ n) (encode μ f) := by
  have h : Summable (fun n => ‖coeff f n‖ ^ 2) := by simpa only [coeff_sq, FiniteEnergy] using hf
  exact (((orthonormal μ).orthogonalFamily.summable_iff_norm_sq_summable (coeff f)).mpr h).hasSum

theorem coefficient (f : ℕ → ℂ) (hf : FiniteEnergy f) (n : ℕ) :
    inner ℂ (vector μ n) (encode μ f) = coeff f n := by
  have h := (encode_series μ f hf).mapL (innerSL ℂ (vector μ n))
  have hi := orthonormal_iff_ite.mp (orthonormal μ)
  change HasSum (fun i => inner ℂ (vector μ n) (coeff f i • vector μ i))
    (inner ℂ (vector μ n) (encode μ f)) at h
  simpa [inner_smul_right, hi] using h.tsum_eq.symm

theorem decode (f : ℕ → ℂ) (hf : FiniteEnergy f) (n : ℕ) :
    inner ℂ (vector μ n) (encode μ f) / (Real.sqrt (paretoWeight n) : ℂ) = f n := by
  rw [coefficient μ f hf, coeff]
  have hp := Real.sqrt_pos.mpr (paretoWeight_pos n)
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne' : (Real.sqrt (paretoWeight n) : ℂ) ≠ 0)

theorem encode_norm (f : ℕ → ℂ) (hf : FiniteEnergy f) :
    ‖encode μ f‖ ^ 2 = ∑' n, paretoWeight n * ‖f n‖ ^ 2 := by
  have h := (encode_series μ f hf).mapL (innerSL ℂ (encode μ f))
  change HasSum (fun i => inner ℂ (encode μ f) (coeff f i • vector μ i))
    (inner ℂ (encode μ f) (encode μ f)) at h
  have he (i : ℕ) : inner ℂ (encode μ f) (coeff f i • vector μ i) =
      ((paretoWeight i * ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, coefficient μ f hf, ← coeff_sq,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [he] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  have hh := h.tsum_eq
  rw [← Complex.ofReal_tsum] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hh.symm

/-- Normalization on the compact group itself. -/
def full : TopologicalSpace.PositiveCompacts PrimeTorus :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def haar : Measure PrimeTorus := Measure.haarMeasure full

instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self (K₀ := full)⟩

instance : haar.IsMulLeftInvariant := by unfold haar; infer_instance

abbrev Coords := lp (fun _ : ℕ => ℂ) 2

def unscale (a : Coords) (n : ℕ) : ℂ := a n / Real.sqrt (paretoWeight n)

theorem coeff_unscale (a : Coords) (n : ℕ) : coeff (unscale a) n = a n := by
  have hp := Real.sqrt_pos.mpr (paretoWeight_pos n)
  unfold coeff unscale
  exact mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (Real.sqrt (paretoWeight n) : ℂ) ≠ 0)

theorem summable_coords (a : Coords) : Summable (fun i => ‖a i‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp a)
  simpa [Real.rpow_two] using h

theorem unscale_finite (a : Coords) : FiniteEnergy (unscale a) := by
  unfold FiniteEnergy
  simp_rw [← coeff_sq, coeff_unscale]
  exact summable_coords a

def synth (a : Coords) := ∑' n, a n • vector μ n

theorem synth_sum (a : Coords) :
    Summable (fun n => a n • vector μ n) :=
  ((orthonormal μ).orthogonalFamily.summable_iff_norm_sq_summable a).mpr (summable_coords a)

theorem synth_norm (a : Coords) : ‖synth μ a‖ = ‖a‖ := by
  have he := encode_norm μ _ (unscale_finite a)
  unfold encode at he
  simp_rw [← coeff_sq, coeff_unscale] at he
  have ha : ‖a‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ENNReal).toReal) a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (he.trans ha.symm)

theorem synth_isometry : Isometry (synth μ) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← synth_norm μ (a - b)]
  unfold synth
  rw [← (synth_sum μ a).tsum_sub (synth_sum μ b)]
  simp only [lp.coeFn_sub, Pi.sub_apply, sub_smul]

theorem closed_image : IsClosed {v | ∃ f, FiniteEnergy f ∧ encode μ f = v} := by
  have he : {v | ∃ f, FiniteEnergy f ∧ encode μ f = v} = Set.range (synth μ) := by
    ext v
    constructor
    · rintro ⟨f,hf,rfl⟩
      have ha : Memℓp (coeff f) 2 := by
        apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
        simpa [Real.rpow_two, coeff_sq, FiniteEnergy] using hf
      exact ⟨⟨coeff f,ha⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      refine ⟨unscale a, unscale_finite a, ?_⟩
      simp only [encode, coeff_unscale, synth]
  rw [he]
  exact (synth_isometry μ).isClosedEmbedding.isClosed_range

open RiemannResearch.RH.Pareto.ReflectedTransport

theorem reflected_finite {z : ℂ} (hz : Strip z) : FiniteEnergy (row z) := by
  have h := summable_mass Set.univ hz hz
  apply h.congr
  intro n
  simp [mass, norm_row, sq, mul_assoc]

theorem difference_finite (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    FiniteEnergy (E.indicator (fun n => row w n - row z n)) := by
  classical
  apply (spatial_summable E hz hw).congr
  intro n
  by_cases hn : n ∈ E <;> simp [spatialEdge, hn]

/-- Haar realization of the spatial term before radial subtraction. -/
theorem haar_edge (E : Set ℕ) {z w : ℂ} (hz : Strip z) (hw : Strip w) :
    ‖encode μ (E.indicator (fun n => row w n - row z n))‖ ^ 2 -
      (∑' n, radialEdge E z w n) = energy E z w := by
  classical
  rw [encode_norm μ _ (difference_finite E hz hw), energy]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n ∈ E <;> simp [spatialEdge, hn]

end RiemannResearch.Analysis.ParetoPrimeHaar
