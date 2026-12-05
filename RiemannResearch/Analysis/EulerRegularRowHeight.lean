import RiemannResearch.Analysis.EulerCorrectedQuotient
import RiemannResearch.Analysis.FiniteReflectedPrimeRowContour
import RiemannResearch.Analysis.RegularReflectedRowContour

/-!
# Detecting a regular top edge using finite Dirichlet heads

At a height H ≥ 1 the top segment from 1/2+iH to 2+iH is compact
and avoids the pole. Uniform convergence of the Euler-corrected sums
Z_Q to ζ along this segment gives an arithmetic test for regularity.
The modulus of the finite sum is eventually bounded below by a positive
constant on the entire segment exactly when no nontrivial zero has
ordinate H. The converse needs only a lower bound at arbitrarily large
array sizes. Pointwise convergence rules out a zero on the segment, and
reflection then rules out a zero on the other half of the strip.

The lower bound may depend on H. It can be imposed at the same array
sizes as the upper bound for the signed rows. This removes the reference
to actual zeros from the hypotheses of the two-edge criterion in
EulerTwoEdgeRowContour. Regularity by itself is available at unbounded
rational heights. The open part is the one-sided bound on the signed
difference of the integrals.

For the Euler-corrected sum see EulerCorrectedZeta and
https://dlmf.nist.gov/25.2.E8. The reflected zero symmetry is provided
by the repository's closed zeta seam.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open EulerCorrectedZeta

theorem lastRowPrime_tendsto_atTop : Tendsto lastRowPrime atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [lastLog_tendsto_atTop.eventually_ge_atTop (b : ℝ)] with n hn
  have hp := lastRowPrime_ge_two n
  have hr : (0 : ℝ) < lastRowPrime n := by exact_mod_cast (show 0 < lastRowPrime n by omega)
  have hlog := Real.log_le_sub_one_of_pos hr
  rw [log_lastRowPrime] at hlog
  exact_mod_cast (show (b : ℝ) ≤ (lastRowPrime n : ℝ) by linarith)

theorem regularTopZeta_ne_zero {H σ : ℝ} (hH : RegularRowHeight H)
    (hσ : σ ∈ Set.Icc (1/2 : ℝ) 2) : riemannZeta ⟨σ, H⟩ ≠ 0 := by
  by_cases h : 1 ≤ σ
  · exact riemannZeta_ne_zero_of_one_le_re h
  · intro hz
    have hpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσ.1
    exact hH.2 ⟨σ, H⟩ ⟨hz, hpos, lt_of_not_ge h⟩ rfl

private theorem top_ne_one {H : ℝ} (hH : 1 ≤ H) (σ : ℝ) : (⟨σ, H⟩ : ℂ) ≠ 1 := by
  intro he
  have him : H = 0 := congrArg Complex.im he
  linarith

/-- Uniform positive lower bound on the modulus along the top, at one array size. -/
def EulerTopLower (H δ : ℝ) (n : ℕ) : Prop :=
  ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, δ ≤ ‖zetaApprox (lastRowPrime n) ⟨σ, H⟩‖

/-- The finite Euler-corrected sums have a uniform positive lower bound
on the top segment eventually as the array size tends to infinity. -/
def EulerRegularRowHeight (H : ℝ) : Prop :=
  1 ≤ H ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, EulerTopLower H δ n

theorem eulerRegularRowHeight_of_regular {H : ℝ} (hH : RegularRowHeight H) :
    EulerRegularRowHeight H := by
  let f : ℝ → ℂ := fun σ => ⟨σ, H⟩
  let K := f '' Set.Icc (1/2 : ℝ) 2
  have hc : Continuous f := by
    unfold f
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have hK : IsCompact K := isCompact_Icc.image hc
  have hs : ∀ s ∈ K, (1/2 : ℝ) ≤ s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨hσ.1, top_ne_one hH.1 σ, regularTopZeta_ne_zero hH hσ⟩
  obtain ⟨δ, hδ, hQ⟩ := compact_denominator_lower hK hs
  refine ⟨hH.1, δ, hδ, ?_⟩
  filter_upwards [lastRowPrime_tendsto_atTop.eventually hQ] with n hn
  exact fun σ hσ => hn _ ⟨σ, hσ, rfl⟩

theorem regularRowHeight_of_frequently_eulerTopLower {H δ : ℝ}
    (hH : 1 ≤ H) (hδ : 0 < δ) (hf : ∃ᶠ n : ℕ in atTop, EulerTopLower H δ n) :
    RegularRowHeight H := by
  have hno : ∀ (z : ℂ), IsNontrivialZero z → z.im = H → (1/2 : ℝ) ≤ z.re → False := by
    intro z hz him hre
    have he : (⟨z.re, H⟩ : ℂ) = z := Complex.ext rfl him.symm
    have hne : z ≠ 1 := by
      have ht := top_ne_one hH z.re
      rw [he] at ht
      exact ht
    have hlim : Tendsto (fun n => ‖zetaApprox (lastRowPrime n) z‖) atTop (𝓝 0) := by
      have ht := ((tendsto_zetaApprox hre hne).comp lastRowPrime_tendsto_atTop).norm
      rw [hz.1, norm_zero] at ht
      exact ht
    obtain ⟨n, hl, hu⟩ := (hf.and_eventually (hlim.eventually (gt_mem_nhds hδ))).exists
    have hb := hl z.re ⟨hre, hz.2.2.le.trans (by norm_num)⟩
    rw [he] at hb
    exact (not_lt_of_ge hb) hu
  refine ⟨hH, fun z hz him => ?_⟩
  by_cases hre : (1/2 : ℝ) ≤ z.re
  · exact hno z hz him hre
  · apply hno (Zeta23.reflect z) (zetaSeam.reflect_zero z hz)
    · rw [Zeta23.reflect_im, him]
    · rw [Zeta23.reflect_re]
      linarith

theorem eulerRegularRowHeight_iff (H : ℝ) : EulerRegularRowHeight H ↔ RegularRowHeight H := by
  constructor
  · rintro ⟨hH, δ, hδ, hf⟩
    exact regularRowHeight_of_frequently_eulerTopLower hH hδ hf.frequently
  · exact eulerRegularRowHeight_of_regular

/-- A simultaneous test with a positive lower bound for the Euler
denominator and a one-sided upper bound for all the signed rows. -/
def EulerTopAndRowsBound (H : ℝ) (f : (n : ℕ) → Fin n → ℝ) : Prop :=
  1 ≤ H ∧ ∃ δ B : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    EulerTopLower H δ n ∧ ∀ j : Fin n, f n j ≤ B

theorem eulerTopAndRowsBound_iff (H : ℝ) (f : (n : ℕ) → Fin n → ℝ) :
    EulerTopAndRowsBound H f ↔ RegularRowHeight H ∧ FixedCofinalRowBound f := by
  constructor
  · rintro ⟨hH, δ, B, hδ, hf⟩
    have hr : ∃ᶠ n : ℕ in atTop, EulerTopLower H δ n := by
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, hl, _⟩ := hf N
      exact ⟨n, hn, hl⟩
    refine ⟨regularRowHeight_of_frequently_eulerTopLower hH hδ hr, B, fun N => ?_⟩
    obtain ⟨n, hn, _, hu⟩ := hf N
    exact ⟨n, hn, hu⟩
  · rintro ⟨hr, B, hb⟩
    obtain ⟨hH, δ, hδ, hf⟩ := eulerRegularRowHeight_of_regular hr
    obtain ⟨N₀, hN⟩ := eventually_atTop.1 hf
    refine ⟨hH, δ, B, hδ, fun N => ?_⟩
    obtain ⟨n, hn, hu⟩ := hb (max N N₀)
    exact ⟨n, (le_max_left _ _).trans hn, hN n ((le_max_right _ _).trans hn), hu⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eulerRegularRowHeight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerRegularRowHeight_iff

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
