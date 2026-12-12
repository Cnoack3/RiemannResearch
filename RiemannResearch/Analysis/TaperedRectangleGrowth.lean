import RiemannResearch.Analysis.TaperedPrimeRectangle
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.PrimeMellinWindowGrowthLimit
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the extremal displacement from the tapered rectangle

The polynomial offset absorbs the signed right-edge error. The resulting
logarithmic rate lies between two actual finite-prefix maxima up to an explicit
4/log T error. The same supremum occurs in the growth theorem for the
reflected prime-phase passage, independently of a limiting edge distribution.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open PrimeMellinWindowEnergy

/-- The two existing definitions of the extremal displacement agree. -/
theorem maximalDisplacement_eq_iSup :
    maximalDisplacement = ⨆ T : ℝ, maxDisplacement T := by
  apply le_antisymm
  · apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨T, z, hz, rfl⟩)
    · exact (maxDisplacement_spec 0).1.trans (le_ciSup maxDisplacement_bdd 0)
    · exact ((maxDisplacement_spec T).2.1 z hz).trans (le_ciSup maxDisplacement_bdd T)
  · apply ciSup_le
    intro T
    rcases (maxDisplacement_spec T).2.2 with h | ⟨z,hz,he⟩
    · exact h.trans_le maximalDisplacement_nonneg
    · exact he.symm.trans_le (displacement_le_maximal hz)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate PrimeMellinWindowEnergy PrimePhasePassage PrimePhasePassage.SharedArray

/-- The offset T³ dominates the signed omitted integral eventually. -/
def taperedRectangleRate (T : ℝ) : ℝ :=
  Real.log (1 + T^3 + taperedRectangle T ((Real.log T)^2)) / (Real.log T)^2

private theorem taperedMass_single {T u : ℝ} {z : ℂ} (hz : z ∈ cutoff (T - 1)) :
    Real.exp (u * (1 / 2 - z.re)) ≤ taperedMass T u := by
  classical
  obtain ⟨hzero,hp,hle⟩ := mem_cutoff.mp hz
  have hm : z ∈ cutoff T := mem_cutoff.mpr ⟨hzero,hp,by linarith⟩
  have hmult : (1 : ℝ) ≤ zeroMult z := by
    exact_mod_cast (show 1 ≤ zeroMult z from multiplicity_pos hm)
  let g := fun w : ℂ => (T - w.im) * Real.exp (u * (1 / 2 - w.re))
  have hg (w : ℂ) (hw : w ∈ cutoff T) : 0 ≤ g w :=
    mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hw).2.2) (Real.exp_pos _).le
  calc
    _ ≤ g z := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith : 1 ≤ T - z.im)
    _ ≤ (zeroMult z : ℝ) * g z := le_mul_of_one_le_left (hg z hm) hmult
    _ ≤ _ := Finset.single_le_sum (f := fun w => (zeroMult w : ℝ) * g w)
      (fun w hw => mul_nonneg (Nat.cast_nonneg _) (hg w hw)) hm

private theorem taperedMass_bounds {T u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u * maxDisplacement (T - 1)) ≤ 1 + taperedMass T u ∧
    taperedMass T u ≤ (Ncount 0 T : ℝ) * (T * Real.exp (u * maxDisplacement T)) := by
  constructor
  · rcases (maxDisplacement_spec (T - 1)).2.2 with h | ⟨z,hz,he⟩
    · rw [h, mul_zero, Real.exp_zero]
      apply le_add_of_nonneg_right
      unfold taperedMass
      apply realSum_nonneg
      intro w hw
      exact mul_nonneg (sub_nonneg.mpr (mem_cutoff.mp hw).2.2) (Real.exp_pos _).le
    · rw [← he]
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      rcases le_total z.re (1 / 2) with hl | hr
      · rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
        exact taperedMass_single hz
      · have hh := taperedMass_single (u := u) (reflect_mem hz)
        rw [Zeta23.reflect_re, show 1 / 2 - (1 - z.re) = z.re - 1 / 2 by ring] at hh
        rw [abs_of_nonneg (sub_nonneg.mpr hr)]
        exact hh
  · calc
      _ ≤ realSum T (fun _ => 1 * (T * Real.exp (u * maxDisplacement T))) := by
        apply realSum_mono
        intro z hz
        obtain ⟨_,hp,ht⟩ := mem_cutoff.mp hz
        have hd : 1 / 2 - z.re ≤ maxDisplacement T := by
          linarith only [neg_le_abs (z.re - 1 / 2), (maxDisplacement_spec T).2.1 z hz]
        rw [one_mul]
        exact mul_le_mul (sub_le_self _ hp.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hu))
          (Real.exp_pos _).le (hp.le.trans ht)
      _ = _ := by rw [realSum_mul_const T (fun _ => 1), realSum_one]

/-- Read the rate between two neighboring height cutoffs. No assumption on
the number of newly arriving zeros or attainment of the supremum is used. -/
theorem taperedRectangleRate_bounds :
    ∀ᶠ T : ℝ in atTop, maxDisplacement (T - 1) ≤ taperedRectangleRate T ∧
      taperedRectangleRate T ≤ maxDisplacement T + 4 / Real.log T := by
  filter_upwards [tapered_cost, eventually_ge_atTop (4 : ℝ)] with T hc hT
  have h1 : 1 < T := by linarith
  have hp : 0 < T := by linarith
  have hL := Real.log_pos h1
  let u := (Real.log T)^2
  let X := 1 + T^3 + taperedRectangle T u
  let E := Real.exp (u * maxDisplacement T)
  have hu : 0 < u := sq_pos_of_pos hL
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hu.le (maxDisplacement_spec T).1)
  have hE0 := zero_lt_one.trans_le hE
  have he := tapered_rectangle_identity h1.le hu.le
  obtain ⟨hl,hr⟩ := abs_le.mp (tapered_tail_le h1.le hu.le)
  have hR := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hN : (Ncount 0 T : ℝ) ≤ T^2 :=
    (le_add_of_nonneg_right (by positivity :
      0 ≤ markedPrefixRadius 2 * (1 + (Real.log T)^2*T))).trans hc
  have htail : T * (markedPrefixRadius 2 * (1 + u * T)) ≤ T^3 := by
    change (Ncount 0 T : ℝ) + markedPrefixRadius 2 * (1 + u*T) ≤ T^2 at hc
    linarith only [mul_le_mul_of_nonneg_left hc hp.le, mul_nonneg hp.le
      (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))]
  obtain ⟨hsmall,hbig⟩ := taperedMass_bounds (T := T) hu.le
  have hx : Real.exp (u * maxDisplacement (T - 1)) ≤ X := by
    dsimp only [X]
    linarith only [he,hr,hsmall,htail]
  have hx0 := (Real.exp_pos _).trans_le hx
  have hy : X ≤ T^4 * E := by
    have hm : taperedMass T u ≤ T^3 * E := by
      calc
        _ ≤ (Ncount 0 T : ℝ) * (T * E) := hbig
        _ ≤ T^2 * (T * E) := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = _ := by ring
    have hpow : 1 ≤ T^3 := one_le_pow₀ h1.le
    have he3 := le_mul_of_one_le_right (show 0 ≤ T^3 by positivity) hE
    have he4 := mul_le_mul_of_nonneg_right hT (show 0 ≤ T^3 * E by positivity)
    dsimp only [X]
    linarith only [he,hl,hm,htail,hpow,he3,he4]
  change maxDisplacement (T - 1) ≤ Real.log X / u ∧
    Real.log X / u ≤ maxDisplacement T + 4 / Real.log T
  constructor
  · apply (le_div_iff₀ hu).mpr
    have h := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp, mul_comm] at h
    exact h
  · apply (div_le_iff₀ hu).mpr
    apply (Real.log_le_log hx0 hy).trans
    rw [Real.log_mul (by positivity) hE0.ne', Real.log_pow]
    dsimp only [E,u]
    rw [Real.log_exp]
    apply le_of_eq
    norm_num
    field_simp
    ring

/-- The one-frequency integral recovers the full extremal displacement. -/
theorem taperedRectangleRate_tendsto :
    Tendsto taperedRectangleRate atTop (𝓝 maximalDisplacement) := by
  have hmax : Tendsto maxDisplacement atTop (𝓝 maximalDisplacement) := by
    rw [maximalDisplacement_eq_iSup]
    exact tendsto_atTop_ciSup maxDisplacement_mono maxDisplacement_bdd
  have hshift : Tendsto (fun T : ℝ => T-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with T h
    linarith
  have hu := hmax.add (Real.tendsto_log_atTop.const_div_atTop (4 : ℝ))
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hmax.comp hshift) hu
    (taperedRectangleRate_bounds.mono (fun _ h => h.1))
    (taperedRectangleRate_bounds.mono (fun _ h => h.2))

theorem taperedRectangleRate_zero_iff_RH :
    Tendsto taperedRectangleRate atTop (𝓝 0) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => tendsto_nhds_unique taperedRectangleRate_tendsto h,
    fun h => by simpa only [h] using taperedRectangleRate_tendsto⟩

/-- The contour and the reflected passage recover the same quantity on
every diverging row schedule. No weak-limit assumption enters this comparison. -/
theorem taperedRectangleRate_sub_passage (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun T : ℝ => taperedRectangleRate T -
      Real.log (prefixOriginMax order (n T) T) / lastLog (n T)) atTop (𝓝 0) := by
  simpa only [sub_self] using
    taperedRectangleRate_tendsto.sub (prefixOriginMax_log_growth order n hn)

#print axioms taperedRectangleRate_bounds
#print axioms taperedRectangleRate_tendsto
#print axioms taperedRectangleRate_sub_passage


/-- Any positive tilt multiplier tending to infinity yields the same
asymptotic displacement as the single signed rectangle. -/
theorem taperedRectangleRate_sub_edgeTiltMean (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {v : ℝ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun T : ℝ => taperedRectangleRate T -
      edgeTiltMean order (n T) T (v T * Real.log (Ncount 0 T))) atTop (𝓝 0) := by
  simpa only [sub_self] using
    taperedRectangleRate_tendsto.sub (edgeTiltMean_maximal order hn hv)

#print axioms taperedRectangleRate_sub_edgeTiltMean

end RiemannResearch.Analysis.PrimeCountingWindow
