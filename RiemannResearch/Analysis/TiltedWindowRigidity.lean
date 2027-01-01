import RiemannResearch.Analysis.TiltedFixedCalibration
import RiemannResearch.Analysis.TwoPrimeContour
import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.RH.WeilExplicitFormula.Defs
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Simultaneous interpolation and the signed contour test for clock windows

The spectral support is chosen from the actual ordinate tail above an
arbitrary cutoff. One fit is exact on all prefixes of a bounded sample.
We separate the resulting obstruction at repeated ordinates from the
relative error against a silent singleton. Neither open estimate is assumed
in the interpolation theorem.

Source for the target and the choice of phases 2 and 3: the user's
WindowTest proposal and the fixed calibration in TiltedFixedCalibration.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis
open ActualZeroOrdinate TiltedPrimeOrdinate UnifiedPrimeOrdinate

namespace TwoPrimeTail

/-- A single finite Mellin polynomial works for every lower height and
every tilt, with no restriction on the position of H relative to B. -/
theorem prefix_minimum (H B : ℝ) :
    ∃ f : Fit H, ∀ T : ℝ, T ≤ B → ∀ u : Copies T → ℝ,
      f.cost (copyOrdinate T) u = tieMass (copyOrdinate T) u := by
  classical
  let gaps := (cutoff B ×ˢ cutoff B).image (fun p : ℂ × ℂ => p.1.im - p.2.im)
  obtain ⟨s,c,h⟩ := OrdinateRigidity.interpolate H (fun d : ↥gaps => (d : ℝ))
    Subtype.val_injective (fun d => (weight d.val)⁻¹)
  let f : Fit H := ⟨s,c⟩
  refine ⟨f, ?_⟩
  intro T hT u
  have sub (i : Copies T) : i.1.1 ∈ cutoff B := by
    obtain ⟨hz,hp,hl⟩ := mem_cutoff.mp i.1.property
    exact mem_cutoff.mpr ⟨hz,hp,hl.trans hT⟩
  rw [f.cost_eq, add_eq_left]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  have hd : copyOrdinate T i - copyOrdinate T j ∈ gaps :=
    mem_image.mpr ⟨(i.1.1,j.1.1), mem_product.mpr ⟨sub i,sub j⟩, rfl⟩
  have hv : f.value (copyOrdinate T i - copyOrdinate T j) =
      (weight (copyOrdinate T i - copyOrdinate T j))⁻¹ := h ⟨_,hd⟩
  have hw : weight (copyOrdinate T i - copyOrdinate T j) ≠ 0 :=
    (weight_eq_zero _ _).not.mpr (Ne.symm (mem_filter.mp hj).2)
  rw [Fit.loss, hv, mul_inv_cancel₀ hw]
  simp

end TwoPrimeTail

namespace TiltedPrimeOrdinate.FixedCalibration
open TwoPrimeTail TwoPrimeContour PrimeTupleCountLaws OrdinateCollisionCertificate

/-- A fit chosen once per block minimizes all the scores up to its upper
endpoint, even against competitors with an entirely different tail cutoff. -/
theorem window_minimum (t H : ℕ → ℝ) :
    ∃ f : ∀ X, Fit (H X), ∀ X : ℕ, ∀ T : ℝ, T ≤ t (X+1) →
      ∀ (D : Finset ℕ) (p : Probe),
        score (f X) D X p T = collisions T + error D X p T ∧
        ∀ (K : ℝ) (g : Fit K), score (f X) D X p T ≤ score g D X p T := by
  choose f hf using fun X => prefix_minimum (H X) (t (X+1))
  refine ⟨f, ?_⟩
  intro X T hT D p
  unfold score collisions
  rw [hf X T hT]
  refine ⟨rfl, ?_⟩
  intro K g
  linarith only [g.tieMass_le (copyOrdinate T) 0]

/-- The order of the fit and height quantifiers can be reversed for
any chosen sequence of spectral cutoffs. No recovery hypothesis is needed. -/
theorem window_iff_common (t H : ℕ → ℝ) (cut : ℝ → ℝ) :
    WindowTest t cut ↔ ∃ f : ∀ X, Fit (H X), ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D →
      ∀ (p : Probe) (ε : ℝ), 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ T : ℝ, t X ≤ T → T < t (X+1) → score (f X) D X p T < ε := by
  constructor
  · intro hw
    obtain ⟨f,hf⟩ := window_minimum t H
    refine ⟨f, ?_⟩
    intro D h₁ h₀ p ε he
    filter_upwards [hw D h₁ h₀ p ε he] with X hx T hl hu
    obtain ⟨g,hg⟩ := hx T hl hu
    exact ((hf X T hu.le D p).2 _ g).trans_lt hg
  · rintro ⟨f,hf⟩ D h₁ h₀ p ε he
    filter_upwards [hf D h₁ h₀ p ε he] with X hx T hl hu
    obtain ⟨g,hg⟩ := fit_minimum (cut T) T
    refine ⟨g, lt_of_le_of_lt ?_ (hx T hl hu)⟩
    rw [(hg D X p).1]
    unfold score
    linarith only [(f X).tieMass_le (copyOrdinate T) 0]

/-- Cancel the same fit on both sides, including all of its off-diagonal loss. -/
theorem score_difference {H : ℝ} (g : Fit H) (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) :
    score g D X p T - score g {1} X silent T =
      error D X p T - error {1} X silent T := by
  unfold score
  ring

private theorem reference_small {t : ℕ → ℝ} (ht : Clock t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → error {1} X silent T < ε := by
  obtain ⟨f,hf⟩ := silent_profile ht (fun _ => 0)
  filter_upwards [hf {1} (Or.inl rfl) ε he] with X hX T hT
  have h := (hX T hT).2.2
  unfold score collisions at h
  linarith only [h,(f T).tieMass_le (copyOrdinate T) 0]

/-- The lower side holds uniformly, even for varying patterns and probes. -/
theorem relative_lower {t : ℕ → ℝ} (ht : Clock t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → ∀ (D : Finset ℕ) (p : Probe),
      -ε < error D X p T - error {1} X silent T := by
  filter_upwards [reference_small ht he] with X hX T hT D p
  have hn : 0 ≤ error D X p T := add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith only [hX T hT,hn]

/-- A single failed strip sign blocks all sufficiently late fits. The
barrier is absolute and holds for arbitrary, even moving, patterns and probes. -/
theorem failure_floor (hb : ¬ SignedStrip) :
    ∀ᶠ T : ℝ in atTop, ∀ (H : ℝ) (f : Fit H) (D : Finset ℕ) (X : ℕ) (p : Probe),
      2 ≤ score f D X p T := by
  by_contra hn
  apply hb
  apply signedStrip_iff.mpr
  apply TwoPrimeMesh.strip_iff_silent.mpr
  apply OneSign.silent_probe_iff.mpr
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro B ρ hρ
  obtain ⟨T,hfail,hT⟩ := ((not_eventually.mp hn).and_eventually (eventually_ge_atTop B)).exists
  simp only [not_forall,not_le] at hfail
  obtain ⟨H,f,D,X,p,hf⟩ := hfail
  have hi := ((score_lt_iff H T D X p (le_refl 2)).mp ⟨f,hf⟩).1
  obtain ⟨hz,hp,hB⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp hi ρ (mem_cutoff.mpr ⟨hz,hp,hB.trans hT⟩)

/-- Only the upper side of the relative error is left after interpolation.
Subtracting the reference score uses the same fit, so all its costs cancel. -/
def RelativeUpper (t : ℕ → ℝ) : Prop :=
  ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → ∀ (p : Probe) (ε : ℝ), 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → T < t (X+1) →
      error D X p T - error {1} X silent T < ε

private theorem error_small {t : ℕ → ℝ} (ht : Clock t) (hu : RelativeUpper t)
    {D : Finset ℕ} (h₁ : 1 ∈ D) (h₀ : 0 ∉ D) (p : Probe) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → T < t (X+1) → error D X p T < ε := by
  filter_upwards [reference_small ht (half_pos he),hu D h₁ h₀ p _ (half_pos he)]
    with X hx hy T hl hT
  linarith only [hx T hl,hy T hl hT]

/-- The relative upper estimate alone has exactly the two limit laws
as content, even when multiple zeros or off-line zeros are allowed. -/
theorem relative_iff_limits {t : ℕ → ℝ} (ht : Clock t) :
    RelativeUpper t ↔ GUE ∧ ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D := by
  have recover (D : Finset ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T →
        |moment D X silent T - rate D X| < ε := by
    filter_upwards [ht.2.2 D ε he] with X hX T hT
    simpa only [silent_bulk,add_zero,div_one] using hX T hT silent
  constructor
  · intro h
    constructor
    · intro p
      apply (calibrated_iff p).mp
      apply Metric.tendsto_nhds.mpr
      intro ε he
      obtain ⟨k,hk⟩ := eventually_atTop.1
        (error_small ht h (D := {1}) (by simp) (by simp) p he)
      filter_upwards [eventually_ge_atTop (t k)] with T hT
      obtain ⟨X,hX,lo,hi⟩ := ht.window hT
      have hh := hk X hX T lo hi
      rw [Real.dist_eq]
      unfold error at hh
      exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hh
    · intro D h₁ h₀
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [recover D _ (half_pos he),error_small ht h h₁ h₀ silent (half_pos he)]
        with X hx hy
      have hm := hy (t X) le_rfl (ht.1 (Nat.lt_succ_self X))
      have hr := hx (t X) le_rfl
      rw [Real.dist_eq]
      unfold error at hm
      rw [abs_sub_comm] at hr
      linarith only [hm,hr,abs_sub_le (rate D X) (moment D X silent (t X))
        (tupleSingularSeries D),
        abs_nonneg (moment {1} 2 silent (t X) - Real.log 2 / 2 * (1 + target silent))]
  · rintro ⟨hg,hl⟩ D h₁ h₀ p ε he
    have hr : Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) := hl D h₁ h₀
    have hp := (calibrated_iff p).mpr (hg p)
    have hd : 0 < ε / 3 := by positivity
    obtain ⟨A,hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp _ hd)
    obtain ⟨k,hk⟩ := exists_nat_gt A
    filter_upwards [recover D _ hd,Metric.tendsto_nhds.mp hr _ hd,
      eventually_ge_atTop k] with X hx hy hX T hT _
    have hm := hA T (hk.le.trans ((ht.2.1 k).trans ((ht.1.monotone hX).trans hT)))
    rw [Real.dist_eq] at hm hy
    have hn : 0 ≤ error {1} X silent T := add_nonneg (abs_nonneg _) (abs_nonneg _)
    apply lt_of_le_of_lt (sub_le_self _ hn)
    unfold error
    linarith only [hx T hT,hy,hm,
      abs_sub_le (moment D X silent T) (rate D X) (tupleSingularSeries D)]

/-- Split the remaining task into the signed contour test and the upper
relative estimate. The two directions require no background assumptions
on the zeros beyond the explicit terms of the equivalence. -/
theorem window_iff_signed {t : ℕ → ℝ} (ht : Clock t) (cut : ℝ → ℝ) :
    WindowTest t cut ↔ SignedStrip ∧ RelativeUpper t := by
  constructor
  · intro hw
    obtain ⟨rh,hs⟩ := critical_simple ((window_iff ht cut).mp hw)
    refine ⟨signedStrip_iff.mpr (TwoPrimeMesh.strip_of_rh_simple rh hs),?_⟩
    intro D h₁ h₀ p ε he
    have hd : 0 < min ε 2 := lt_min he (by norm_num)
    filter_upwards [hw D h₁ h₀ p _ hd] with X hx T hl hu
    have he' := ((score_lt_iff _ _ _ _ _ (min_le_right ε 2)).mp (hx T hl hu)).2
    have hn : 0 ≤ error {1} X silent T := add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (sub_le_self _ hn).trans_lt (he'.trans_le (min_le_left _ _))
  · rintro ⟨hs,hrel⟩ D h₁ h₀ p ε he
    obtain ⟨rh,hz⟩ := TwoPrimeMesh.rh_simple_of_strip (signedStrip_iff.mp hs)
    obtain ⟨f,hf⟩ := silent_profile ht cut
    filter_upwards [hf {1} (Or.inl rfl) _ (half_pos he),
      hrel D h₁ h₀ p _ (half_pos he)] with X hx hy T hl hu
    have hi : Function.Injective (copyOrdinate T) := by
      apply (copyOrdinate_injective_iff T).mpr
      intro ρ hρ
      exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1,hz _ (mem_cutoff.mp hρ).1⟩
    have hc : collisions T = 0 := by
      unfold collisions
      simp only [tieMass_inj hi, Pi.zero_apply, Real.exp_zero, sum_const, card_univ,
        card_copies, nsmul_eq_mul, mul_one, sub_self]
    refine ⟨f T, ?_⟩
    linarith only [hc,(hx T hl).2.2,hy T hl hu,score_difference (f T) D X p T]

run_cmd do
  for decl in [``TwoPrimeTail.prefix_minimum, ``window_minimum,
      ``window_iff_common, ``score_difference, ``relative_lower, ``failure_floor,
      ``relative_iff_limits, ``window_iff_signed] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end TiltedPrimeOrdinate.FixedCalibration
end RiemannResearch.Analysis
