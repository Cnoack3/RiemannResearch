import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.CanonicalMobiusPNT
import RiemannResearch.RH.CanonicalMobiusFullEnergy
import RiemannResearch.RH.ParetoSublinearResidualTail
import RiemannResearch.RH.ExactHeadResidualTail
import RiemannResearch.RH.PointTargetDilationSynthesis
import RiemannResearch.RH.TailCapacityDilationCorrection
import RiemannResearch.Analysis.FiniteHilbertGramMatrix

/-! # The first-site inverse Gram matrix on a Möbius trial error

The dyadic difference of the canonical Möbius trial agrees with the first-site
indicator through the cutoff. The prime number theorem bounds the complete error
energy by o(N), so its pairings with all individual legal residues tend to zero
uniformly in the conductor. Polarizing the finite legal projection gives the
exact signed inverse-Gram pairing that remains after this cancellation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

/-- The dyadic difference of the canonical legal Möbius approximation to the constant. -/
def firstSiteMobiusTrial (N : ℕ) : ThresholdHilbert :=
  canonicalMobiusHilbert N - unscaledResidueDilation 2 (by decide) (canonicalMobiusHilbert N)

def firstSiteMobiusError (N : ℕ) : ThresholdHilbert :=
  paretoPointHilbert 0 - firstSiteMobiusTrial N

theorem firstSiteMobiusTrial_mem (N : ℕ) : firstSiteMobiusTrial N ∈ finiteSpace (2 * N + 1) := by
  apply Submodule.sub_mem
  · exact ExhaustiveWalk.walkSpan_mono residueAtom id (by omega : N ≤ 2 * N + 1)
      (canonicalMobiusHilbert_mem_finiteSpace N)
  · have h := unscaledResidueDilation_mem_finiteSpace N 2 (by decide)
      _ (canonicalMobiusHilbert_mem_finiteSpace N)
    rwa [show 2 * (N + 1) - 1 = 2 * N + 1 by omega] at h

private theorem mobiusError_difference (N : ℕ) :
    let f := hilbertOne - canonicalMobiusHilbert N
    firstSiteMobiusError N = f - unscaledResidueDilation 2 (by decide) f := by
  dsimp only
  have he : paretoPointHilbert 0 = hilbertOne - unscaledResidueDilation 2 (by decide) hilbertOne :=
    firstPoint_eq_dilation_difference
  rw [firstSiteMobiusError, firstSiteMobiusTrial, he, map_sub]
  abel

theorem firstSiteMobiusError_head (N k : ℕ) (hk : k < N) : firstSiteMobiusError N k = 0 := by
  let f := hilbertOne - canonicalMobiusHilbert N
  have hzero (n : ℕ) (hn : n ≤ N) : hilbertSequence f n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      exact hilbertSequence_zero f
    · change hilbertSequenceLinear (hilbertOne - canonicalMobiusHilbert N) n = _
      rw [map_sub]
      change hilbertSequence hilbertOne n - hilbertSequence (canonicalMobiusHilbert N) n = _
      rw [canonicalMobiusHilbert_exact N n h hn, hilbertOne_sequence]
      simp [zeroAnchor, h.ne']
  have hp : hilbertSequence (firstSiteMobiusError N) (k + 1) = 0 := by
    rw [mobiusError_difference]
    change hilbertSequenceLinear (f - unscaledResidueDilation 2 (by decide) f) (k + 1) = 0
    rw [map_sub]
    change hilbertSequence f (k + 1) -
      hilbertSequence (unscaledResidueDilation 2 (by decide) f) (k + 1) = _
    rw [unscaledResidueDilation_sequence, hzero (k + 1) (by omega),
      hzero ((k + 1) / 2) (by omega), sub_zero]
  change firstSiteMobiusError N k / Real.sqrt (paretoWeight k) = 0 at hp
  exact (div_eq_zero_iff.mp hp).resolve_right (Real.sqrt_pos.mpr (paretoWeight_pos k)).ne'

/-- Uniform upper bound for the absolute raw load on a physical test bounded by one. -/
def firstSiteLoadBound (N : ℕ) : ℝ :=
  Real.sqrt (‖firstSiteMobiusError N‖ ^ 2 / ((N : ℝ) + 1))

/-- Taking a dyadic difference increases the canonical approximation error by at most two. -/
theorem firstSiteMobiusError_norm_le (N : ℕ) :
    ‖firstSiteMobiusError N‖ ≤ 2 * ‖hilbertOne - canonicalMobiusHilbert N‖ := by
  let f := hilbertOne - canonicalMobiusHilbert N
  rw [mobiusError_difference]
  have h := norm_sub_le f (unscaledResidueDilation 2 (by decide) f)
  rw [unscaledResidueDilation_two_norm] at h
  linarith only [h, mul_le_mul_of_nonneg_right dyadicContraction_lt_one.le (norm_nonneg f)]

theorem firstSiteLoadBound_tendsto :
    Tendsto firstSiteLoadBound atTop (𝓝 0) := by
  let f (N : ℕ) := hilbertOne - canonicalMobiusHilbert N
  have he : Tendsto (fun N => ‖f N‖ ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
    error_energy_div_tendsto_zero_of_energy _ canonicalMobiusHilbert_sublinear
  have hs : Tendsto (fun N => ‖firstSiteMobiusError N‖ ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N => 4 * (‖f N‖ ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul 4
    apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc
      _ ≤ (2 * ‖f N‖) ^ 2 / ((N : ℝ) + 1) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (firstSiteMobiusError_norm_le N) 2) (by positivity)
      _ ≤ (2 * ‖f N‖) ^ 2 / (N : ℝ) := div_le_div_of_nonneg_left (sq_nonneg _) hpos (by linarith)
      _ = _ := by ring
  change Tendsto (fun N : ℕ => Real.sqrt (‖firstSiteMobiusError N‖ ^ 2 / ((N : ℝ) + 1))) atTop
    (𝓝 0)
  simpa only [Real.sqrt_zero] using hs.sqrt

theorem firstSiteMobius_pairing_le (N : ℕ) (g : ThresholdHilbert)
    (hg : ∀ n, 0 < n → |hilbertSequence g n| ≤ 1) :
    |inner ℝ g (firstSiteMobiusError N)| ≤ firstSiteLoadBound N := by
  have he := hilbertTailShift_inner_sq_le g (firstSiteMobiusError N) N
    (firstSiteMobiusError_head N)
  have hw := hilbertTailShift_norm_sq_le_of_bounded g N 1 (by norm_num) hg
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  calc
    _ ≤ _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring

private theorem residueAtom_abs_le_one (d n : ℕ) : |hilbertSequence (residueAtom d) n| ≤ 1 := by
  rw [residueAtom, normalizedResidueHilbert_sequence]
  unfold ArithmeticCumulative.residueFraction
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (Nat.mod_lt n (by omega : 0 < d + 2)).le

theorem firstSiteMobius_residue_load_le (N i : ℕ) :
    |inner ℝ (residueAtom i) (firstSiteMobiusError N)| ≤ firstSiteLoadBound N :=
  firstSiteMobius_pairing_le N _ (fun n _ => residueAtom_abs_le_one i n)

/-- Every raw normal-equation coordinate is small simultaneously, even at moving conductors. -/
theorem firstSiteMobius_loads_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ d : ℕ, |inner ℝ (residueAtom d) (firstSiteMobiusError N)| < ε := by
  filter_upwards [firstSiteLoadBound_tendsto.eventually_lt_const hε] with N hN
  intro d
  exact (firstSiteMobius_residue_load_le N d).trans_lt hN

/-- Inverse-Gram coefficients of the actual first-site projection. -/
def firstSiteGramCoefficients (r : ℕ) : Fin r → ℝ :=
  (IntegerDPP.fullGram r)⁻¹.mulVec
    (FiniteHilbertGram.cross (fun i : Fin r => residueAtom i.val) (paretoPointHilbert 0))

/-- Exact pairing of the uniformly small loads with the rank-dependent first-site coefficients. -/
theorem firstSiteMobius_signed_gram (N r : ℕ) (hN : 0 < N) (hr : 2 * N + 1 ≤ r) :
    ‖finiteSiteResidual r‖ ^ 2 = -dotProduct
      (FiniteHilbertGram.cross (fun i : Fin r => residueAtom i.val) (firstSiteMobiusError N))
      (firstSiteGramCoefficients r) := by
  let S := finiteSpace r
  have hm : firstSiteMobiusTrial N ∈ S := ExhaustiveWalk.walkSpan_mono residueAtom id hr
    (firstSiteMobiusTrial_mem N)
  have hz : Sᗮ.starProjection (firstSiteMobiusTrial N) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hm,
      sub_self]
  have he : Sᗮ.starProjection (firstSiteMobiusError N) = finiteSiteResidual r := by
    rw [firstSiteMobiusError, map_sub, hz, sub_zero]
    rfl
  have h0 : inner ℝ (firstSiteMobiusError N) (paretoPointHilbert 0) = 0 := by
    rw [inner_paretoPoint]
    simp only [hilbertGibbsPhysical, firstSiteMobiusError_head N 0 hN, zero_div, mul_zero]
  have h := finite_residual_inverseGram r (firstSiteMobiusError N) (paretoPointHilbert 0)
  change inner ℝ (Sᗮ.starProjection (firstSiteMobiusError N)) (finiteSiteResidual r) =
    _ - dotProduct _ (firstSiteGramCoefficients r) at h
  simpa only [he, real_inner_self_eq_norm_sq, h0, zero_sub] using h

/-- The only growing factor in this absolute bound is the one-norm of the inverse-Gram
coefficient vector. The signed theorem above keeps all cancellations. -/
theorem firstSiteMobius_gram_upper (N r : ℕ) (hN : 0 < N) (hr : 2 * N + 1 ≤ r) :
    ‖finiteSiteResidual r‖ ^ 2 ≤ firstSiteLoadBound N * ∑ i, |firstSiteGramCoefficients r i| := by
  let b := FiniteHilbertGram.cross (fun i : Fin r => residueAtom i.val) (firstSiteMobiusError N)
  let c := firstSiteGramCoefficients r
  have he := firstSiteMobius_signed_gram N r hN hr
  change ‖finiteSiteResidual r‖ ^ 2 = -dotProduct b c at he
  have hb (i : Fin r) : |b i| ≤ firstSiteLoadBound N := by
    exact firstSiteMobius_residue_load_le N i.val
  calc
    _ = |dotProduct b c| := by rw [← abs_neg, ← he, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ i, |b i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, firstSiteLoadBound N * |c i| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteMobius_signed_gram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteMobius_signed_gram

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteMobius_loads_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteMobius_loads_uniform

end RiemannResearch.RH.Pareto.OrdinateCosine
