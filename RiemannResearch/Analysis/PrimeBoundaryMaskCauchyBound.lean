import RiemannResearch.Analysis.PrimeBoundaryMaskEnergy
import RiemannResearch.Analysis.PrimeBoundaryMaskMesh
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualZeroDisplacementMoments

/-!
# Actual Cauchy density bounds for the prime polynomial cutoff

The actual Cauchy density and total zero count give a loglog-squared
height-normalized rate. Combining their tilted second moment with the
pointwise marked-prime inequality keeps an explicit cubic prime factor
throughout a growing frequency band.
-/

noncomputable section
open Complex Zeta23 Set Filter
open scoped BigOperators Topology
open RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeBoundaryMask

/-- The prime polynomial is bounded directly by the tilted quadratic moment
of all multiplicity copies in the actual cutoff. -/
theorem cutoffMass_le_tilted_copies (T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    cutoffMass T u ≤ (Real.exp (3*u)*u^2) *
      ∑ c : Copies T, copyDisplacement T c^2 * Real.exp (4*u*copyDisplacement T c) := by
  rw [cutoffMass,realSum_eq_copies,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have he := mark_tilted_quadratic_upper hu (displacement_lt_half c.1.2).le
  simpa only [copyDisplacement,mul_assoc] using he

/-- The machine-proved actual-zeta density envelope gives a uniform bound below
its decay rate, with a cubic prefactor exp(3u) at every prime frequency. -/
theorem eventually_cutoffMass_le_actual_tilted :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      4*u < horizontalTailDecay T →
      cutoffMass T u ≤ 4*K*Real.exp (3*u)*u^2*T*Real.log T*horizontalTailDecay T /
        (horizontalTailDecay T-4*u)^3 := by
  obtain ⟨K,hK,htail⟩ := eventually_rightStrictTail_loglog_bound
  refine ⟨K,hK,?_⟩
  filter_upwards [htail,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro u hu hband
  have hTp : 0 < T := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  let V := 2*K*T*Real.log T
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have he (t : ℝ) (hx : t ∈ Icc (0:ℝ) (1/2)) :
      strictTail T t ≤ V * Real.exp (-(horizontalTailDecay T)*t) := by
    rw [strictTail_eq_twice_right T t hx.1]
    exact (mul_le_mul_of_nonneg_left (ht t hx) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [V]; ring)
  have hm := tiltedMoment_le_expTail (T := T) 1 hv (by positivity : 0 ≤ 4*u) hband he
  apply (cutoffMass_le_tilted_copies T hu).trans
  calc
    _ ≤ (Real.exp (3*u)*u^2)*(V*(2*horizontalTailDecay T/(horizontalTailDecay T-4*u)^3)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      norm_num [Nat.factorial] at hm ⊢
      exact hm
    _ = _ := by dsimp [V]; ring

/-- Below one eighth of the actual tail decay, a single constant works for
all prime sizes in the band. At u=log p the leading exponential is p³. -/
theorem eventually_cutoffMass_le_actual_prime_band :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      8*u ≤ horizontalTailDecay T →
      cutoffMass T u ≤ 2048*K*Real.exp (3*u)*u^2*T*horizontalLogRate T := by
  obtain ⟨K,hK,hb⟩ := eventually_cutoffMass_le_actual_tilted
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with T hT htop hll
  intro u hu hband
  let q := horizontalTailDecay T
  have hTp := zero_lt_one.trans htop
  have hL := Real.log_pos htop
  change 0 < Real.log (Real.log T) at hll
  have hq : 0 < q := by dsimp [q,horizontalTailDecay]; positivity
  change 8*u ≤ q at hband
  have hgap : 4*u < q := by linarith
  have hcube := pow_le_pow_left₀ hq.le (show q ≤ 2*(q-4*u) by linarith) 3
  have hscalar : q/(q-4*u)^3 ≤ 8/q^2 := by
    apply (div_le_div_iff₀ (pow_pos (sub_pos.mpr hgap) _) (sq_pos_of_pos hq)).mpr
    nlinarith only [hcube]
  calc
    _ ≤ 4*K*Real.exp (3*u)*u^2*T*Real.log T*q/(q-4*u)^3 := hT u hu hgap
    _ = (4*K*Real.exp (3*u)*u^2*T*Real.log T)*(q/(q-4*u)^3) := by ring
    _ ≤ (4*K*Real.exp (3*u)*u^2*T*Real.log T)*(8/q^2) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _ := by
      dsimp [q,horizontalTailDecay,horizontalLogRate]
      field_simp [hL.ne',hll.ne']
      ring

/-- Every fixed prime cutoff has the actual loglog-squared normalized rate. -/
theorem cutoffMass_div_height_isBigO_loglog {u : ℝ} (hu : 0 ≤ u) :
    Asymptotics.IsBigO atTop (fun T : ℝ => cutoffMass T u / T) horizontalLogRate := by
  have he : Asymptotics.IsBigO atTop (fun T : ℝ => cutoffMass T u / T)
      (fun T : ℝ => horizontalEnergy T/T) := by
    apply Asymptotics.IsBigO.of_bound (upperSlope u^2)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (cutoffMass_nonneg _ _) hT.le),
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg (horizontalEnergy_nonneg _) hT.le)]
    exact (div_le_div_of_nonneg_right (cutoffMass_quadratic_bounds T hu).2 hT.le).trans_eq (by ring)
  exact he.trans horizontalEnergy_div_height_isBigO_loglog_sq_div_log

theorem cutoffMass_div_height_tendsto_zero {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun T : ℝ => cutoffMass T u/T) atTop (𝓝 0) := by
  have hE : Tendsto (fun T : ℝ => horizontalEnergy T/T) atTop (𝓝 0) := sublinearHorizontalEnergy
  have hU : Tendsto (fun T : ℝ => upperSlope u^2*(horizontalEnergy T/T)) atTop (𝓝 0) := by
    simpa using hE.const_mul (upperSlope u^2)
  apply squeeze_zero' _ _ hU
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact div_nonneg (cutoffMass_nonneg _ _) hT.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (div_le_div_of_nonneg_right (cutoffMass_quadratic_bounds T hu).2 hT.le).trans_eq (by ring)

/-- The actual Cauchy budget also controls the whole deterministic signed horizontal
mesh, with the independently proved reciprocal-width discretization error added. -/
theorem exists_reciprocal_horizontalMesh_cauchy {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (e : ℕ → ℝ) (m : ℕ),
      e m = T → A ≤ e 0 → Monotone e →
      (∀ j < m, e (j+1)-e j ≤ 2*T⁻¹) →
      (∀ j ≤ m, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ e j) →
      8*u ≤ horizontalTailDecay T →
      |horizontalMesh u e m| ≤ 2048*K*Real.exp (3*u)*u^2*T*horizontalLogRate T +
        D*((1+Real.log T)/T) := by
  obtain ⟨D,hD,hmesh⟩ := exists_reciprocal_horizontalMesh_error hA hu
  obtain ⟨K,hK,hbound⟩ := eventually_cutoffMass_le_actual_prime_band
  refine ⟨D,K,hD,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (9:ℝ)] with T hb hT
  intro e m heq hbase hmono hthin hreg hband
  subst T
  have hE := hmesh e m hbase hmono hT hthin hreg
  have hmass : 0 ≤ cutoffMass (e m) u - cutoffMass (e 0) u :=
    sub_nonneg.mpr (cutoffMass_monotone u (hmono (Nat.zero_le m)))
  have htop := hb u hu hband
  obtain ⟨hlo,hhi⟩ := abs_le.mp hE
  apply abs_le.mpr
  constructor
  · linarith [cutoffMass_nonneg (e m) u]
  · linarith [cutoffMass_nonneg (e 0) u]

#print axioms eventually_cutoffMass_le_actual_tilted
#print axioms eventually_cutoffMass_le_actual_prime_band
#print axioms cutoffMass_div_height_isBigO_loglog
#print axioms exists_reciprocal_horizontalMesh_cauchy

end RiemannResearch.Analysis.PrimeBoundaryMask
