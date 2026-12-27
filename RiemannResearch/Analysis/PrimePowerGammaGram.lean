import RiemannResearch.Analysis.PrimeOrdinateMinors
import RiemannResearch.Probability.ZeroOrdinateDPPSampling
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ZetaFockEnergy

/-!
# The prime-power coherent Gram on zero occurrences

We take the site r - iλ so that Mathlib's conjugate-linear first argument
gives ζ(2r + i(λ₁ - λ₂)). Every r > 1 / 2 gives exactly the Pareto kernel.
The Gamma in the file name denotes the ordinate labels γ, not a special function.
Centering the coefficients within each fiber accounts for every lost direction.
-/

noncomputable section
open Filter Zeta23
open scoped Topology Matrix ComplexConjugate
namespace RiemannResearch.Analysis.PrimePowerZetaGram
open ActualZeroOrdinate ActualZeroCollisionCertificate SelbergSharp ParetoMultiplicity
open ZetaDirichletKernel
open RiemannResearch.RH.Pareto.GramTransport RiemannResearch.RH.Pareto.ReflectedTransport

def point (r t : ℝ) : ℂ := (r : ℂ) - (t : ℂ) * Complex.I

theorem point_re {r : ℝ} (hr : 1 / 2 < r) (t : ℝ) : 1 / 2 < (point r t).re := by
  simpa [point] using hr

def kernel (r t u : ℝ) : ℂ :=
  riemannZeta (star (point r t) + point r u)

theorem kernel_eq (r t u : ℝ) :
    kernel r t u = riemannZeta (2 * (r : ℂ) + ((t-u : ℝ) : ℂ) * Complex.I) := by
  unfold kernel
  congr 1
  simp [point]
  ring

theorem prime_power_gram {r : ℝ} (hr : 1 / 2 < r) (t u : ℝ) :
    inner ℂ (ZetaFockKernel.coherent (point r t) (point_re hr t))
      (ZetaFockKernel.coherent (point r u) (point_re hr u)) =
        riemannZeta (2 * (r : ℂ) + ((t-u : ℝ) : ℂ) * Complex.I) := by
  rw [ZetaFockKernel.coherent_inner]
  exact kernel_eq r t u

def occurrenceGram (T r : ℝ) : Matrix (Copies T) (Copies T) ℂ :=
  Matrix.of fun i j => kernel r (copyOrdinate T i) (copyOrdinate T j)

theorem synthesis_factor {T : ℝ} (v : Copies T → ℂ) (r : ℝ) (n : ℕ) :
    (∑ i, v i * feature (point r (copyOrdinate T i)) n) =
      Complex.exp (-(r : ℂ) * (Real.log ((n : ℝ)+1) : ℂ)) * synth v n := by
  rw [synth, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [feature, rootPhase, ZeroOrdinate.phase, mul_left_comm (Complex.exp _)]
  rw [← Complex.exp_add]
  unfold point copyOrdinate
  push_cast
  ring_nf

theorem kernel_eq_pareto (rh : RiemannHypothesis) (T : ℝ) {r : ℝ} (hr : 1 / 2 < r) :
    LinearMap.ker (occurrenceGram T r).mulVecLin = LinearMap.ker (gram T).mulVecLin := by
  ext v
  change occurrenceGram T r *ᵥ v = 0 ↔ gram T *ᵥ v = 0
  constructor
  · intro hv
    let s := fun i => point r (copyOrdinate T i)
    have hh := Complex.reCLM.hasSum (finite_gram_hasSum s v (fun i => point_re hr _))
    have he : (∑ i, ∑ j, star (v i) * riemannZeta (star (s i) + s j) * v j) =
        ∑ i, star (v i) * (occurrenceGram T r *ᵥ v) i := by
      simp only [occurrenceGram, Matrix.mulVec, dotProduct, Matrix.of_apply,
        kernel, s, Finset.mul_sum, mul_assoc]
    rw [hv] at he
    change HasSum (fun n => (star (∑ i, v i * feature (s i) n) *
      (∑ i, v i * feature (s i) n)).re)
      (∑ i, ∑ j, star (v i) * riemannZeta (star (s i) + s j) * v j).re at hh
    rw [he] at hh
    have star_mul_re (x : ℂ) : (star x * x).re = ‖x‖ ^ 2 := by
      rw [mul_comm]
      change RCLike.re (inner ℂ x x) = ‖x‖ ^ 2
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re,
      star_mul_re] at hh
    rw [gram_null_iff_sites]
    intro n
    have hl := hh.summable.le_tsum n (fun k _ => sq_nonneg _)
    rw [hh.tsum_eq] at hl
    have hz := le_antisymm hl (sq_nonneg _)
    have hv' : (∑ i, v i * feature (s i) n) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    unfold s at hv'
    rw [synthesis_factor] at hv'
    exact (mul_eq_zero.mp hv').resolve_left (Complex.exp_ne_zero _)
  · intro hv
    have ht := (gram_null_iff rh v).mp hv
    funext i
    simp only [occurrenceGram, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sigma, copyOrdinate, ← Finset.mul_sum, Pi.zero_apply]
    unfold total at ht
    simp only [ht, mul_zero, Finset.sum_const_zero]

theorem simple_iff_gram (rh : RiemannHypothesis) {r : ℝ} (hr : 1 / 2 < r) :
    Simple ↔
      ∀ T : ℝ, Module.finrank ℂ (LinearMap.ker (occurrenceGram T r).mulVecLin) = 0 := by
  rw [simple_iff_lost rh]
  apply forall_congr'
  intro T
  have he : Module.finrank ℂ (LinearMap.ker (occurrenceGram T r).mulVecLin) = lost T :=
    congrArg (fun K : Submodule ℂ (Copies T → ℂ) => Module.finrank ℂ K)
      (kernel_eq_pareto rh T hr)
  rw [he]

open ZetaFockScaling

open Classical in
def block (T : ℝ) : Matrix (Copies T) (Copies T) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then 1 else 0

/-- The pole limit multiplies fiber constants by their multiplicity. -/
theorem block_action (T : ℝ) (v : Roots T → ℂ) (i : Copies T) :
    (block T *ᵥ (fun j => v j.1)) i = (zeroMult i.1.val : ℂ) * v i.1 := by
  simp [block, Matrix.mulVec, dotProduct, Fintype.sum_sigma]

theorem normalized_entry (t u v : ℝ) :
    kernel ((1+t)/2) u v / riemannZeta (1 + (t : ℂ)) = overlap t (u-v) := by
  rw [kernel_eq, overlap]
  push_cast
  ring_nf

theorem pole_limit (rh : RiemannHypothesis) (T : ℝ) (i j : Copies T) :
    Tendsto (fun t : ℝ => occurrenceGram T ((1+t)/2) i j / riemannZeta (1 + (t : ℂ)))
      (𝓝[>] 0) (𝓝 (block T i j)) := by
  classical
  simp only [occurrenceGram, Matrix.of_apply, normalized_entry, block]
  by_cases h : i.1 = j.1
  · rw [if_pos h]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [copyOrdinate, h, sub_self, overlap_zero (show 0 < t from ht)]
  · rw [if_neg h]
    apply overlap_limit
    apply sub_ne_zero.mpr
    intro he
    exact h (Subtype.ext (Complex.ext
      ((RH_implies_on_line rh (mem_cutoff.mp i.1.property).1).trans
        (RH_implies_on_line rh (mem_cutoff.mp j.1.property).1).symm) he))

theorem simple_iff_crossing (rh : RiemannHypothesis) :
    Simple ↔
      ∀ T : ℝ, ∃ t : ℝ, 0 < t ∧ energy (copyOrdinate T) t < 2 := by
  rw [simple_iff_lost rh]
  apply forall_congr'
  intro T
  rw [lost_zero_iff rh, energy_test, copyOrdinate_injective_iff]
  exact ⟨fun h z hz => ⟨RH_implies_on_line rh (mem_cutoff.mp hz).1, h z hz⟩,
    fun h z hz => (h z hz).2⟩

open RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

def logSites (k : ℕ) := Real.log ((k : ℝ) + 1)

private theorem same_height (rh : RiemannHypothesis) {T : ℝ} (i j : Copies T) :
    copyOrdinate T j = copyOrdinate T i ↔ j.1 = i.1 := by
  constructor
  · intro h
    exact Subtype.ext (Complex.ext
      ((RH_implies_on_line rh (mem_cutoff.mp j.1.property).1).trans
        (RH_implies_on_line rh (mem_cutoff.mp i.1.property).1).symm) h)
  · intro h
    simp [copyOrdinate, h]

theorem copy_card (rh : RiemannHypothesis) (T : ℝ) (i : Copies T) :
    (ordinateFiber (liftCopy T i)).card = zeroMult i.1.val := by
  classical
  rw [ordinateFiber_liftCopy, Finset.card_map]
  have he : (Finset.univ.filter
      (fun j : Copies T => copyOrdinate T j = copyOrdinate T i)).card =
      ∑ j : Copies T, if copyOrdinate T j = copyOrdinate T i then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [he]
  simp only [same_height rh, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The existing logarithmic DPP kernel is the block projection. -/
theorem dpp_entry (rh : RiemannHypothesis) (T : ℝ) (i j : Copies T) :
    (limitingKernel logSites (liftCopy T i) (liftCopy T j) : ℂ) =
      (zeroMult i.1.val : ℂ)⁻¹ * block T i j := by
  classical
  unfold logSites
  rw [logarithmic_limitingKernel, copy_card rh]
  change ((if copyOrdinate T j = copyOrdinate T i then
    (zeroMult i.1.val : ℝ)⁻¹ else 0 : ℝ) : ℂ) = _
  by_cases h : j.1 = i.1
  · rw [if_pos ((same_height rh i j).mpr h)]
    simp [block, h]
  · rw [if_neg (mt (same_height rh i j).mp h)]
    simp [block, Ne.symm h]

/-- Expected vacancies equal the actual nullity of each zeta Gram matrix. -/
theorem zeta_vacancy (rh : RiemannHypothesis) (T : ℝ) {r : ℝ} (hr : 1 / 2 < r) :
    cutoffVacancy logSites T =
      (Module.finrank ℂ (LinearMap.ker (occurrenceGram T r).mulVecLin) : ℝ) := by
  have he : Module.finrank ℂ (LinearMap.ker (occurrenceGram T r).mulVecLin) = lost T :=
    congrArg (fun K : Submodule ℂ (Copies T → ℂ) => Module.finrank ℂ K)
      (kernel_eq_pareto rh T hr)
  rw [he, lost, gram_nullity_eq_trace rh, cutoffVacancy]
  apply Finset.sum_congr rfl
  intro i _
  unfold logSites
  rw [logarithmic_limitingKernel, copy_card rh]
  simp [diag_eq, one_div]

theorem simple_iff_vacancy (rh : RiemannHypothesis) :
    Simple ↔
      ∀ T : ℝ, cutoffVacancy logSites T < 1 := by
  rw [simple_iff_gram rh (by norm_num : (1 : ℝ) / 2 < 1)]
  apply forall_congr'
  intro T
  rw [zeta_vacancy rh T (by norm_num : (1 : ℝ) / 2 < 1), ← Nat.lt_one_iff]
  norm_cast

/-- The normalized overlap along M equally spaced spectral labels.
For integer sites n,m the angle is the spacing times log(m/n).
Reversing the order conjugates the overlap. -/
def rowOverlap (M : ℕ) (θ : ℝ) : ℂ :=
  (∑ j ∈ Finset.range M, Complex.exp (Complex.I * (θ : ℂ)) ^ j) / (M : ℂ)

/-- A cross-multiplied identity valid even at exact returns. -/
theorem sine_product (M : ℕ) (θ : ℝ) :
    ‖rowOverlap M θ‖ * ((M : ℝ) * |Real.sin (θ / 2)|) =
      |Real.sin ((M : ℝ) * θ / 2)| := by
  by_cases hM : M = 0
  · simp [hM]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have h := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (Complex.exp (Complex.I * (θ : ℂ))) M)
  have hex : Complex.exp (Complex.I * (θ : ℂ)) ^ M =
      Complex.exp (Complex.I * (((M : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [norm_mul, hex, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_exp_I_mul_ofReal_sub_one] at h
  rw [rowOverlap, norm_div, Complex.norm_natCast]
  rw [← mul_assoc, div_mul_cancel₀ _ hm]
  norm_num [norm_mul, Real.norm_eq_abs, abs_mul] at h
  linarith only [h]

/-- The normalized two-site determinant for the integer DPP away from returns. -/
theorem sine_minor (M : ℕ) (θ : ℝ) (hm : 0 < M) (hs : Real.sin (θ / 2) ≠ 0) :
    1 - ‖rowOverlap M θ‖ ^ 2 =
      1 - (Real.sin ((M : ℝ) * θ / 2) / ((M : ℝ) * Real.sin (θ / 2))) ^ 2 := by
  have h : ‖rowOverlap M θ‖ =
      |Real.sin ((M : ℝ) * θ / 2) / ((M : ℝ) * Real.sin (θ / 2))| := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
    exact (eq_div_iff (by positivity)).mpr (sine_product M θ)
  rw [h, sq_abs]

end RiemannResearch.Analysis.PrimePowerZetaGram
