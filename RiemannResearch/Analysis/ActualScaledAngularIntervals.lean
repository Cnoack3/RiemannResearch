import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Uniform interval counts for rescaled actual zero ordinates
Every zero contributes its analytic multiplicity. Fixed character cancellation
and a monotone finite mesh pass from weak convergence to all half-open intervals
at once, allowing both interval endpoints to vary with height.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.ActualZeroOrdinate

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private abbrev P := 2 * Real.pi

/-- Circle coordinate in the half-open fundamental interval [0,2π). -/
def angleRep (z : OrdinateAngle) : ℝ := (AddCircle.equivIco P 0 z).val

/-- Anchored half-open arc, with its endpoint expressed in turns. -/
def angularPrefix (u : ℝ) : Set OrdinateAngle := {z | angleRep z < P*u}

private theorem measurablePrefix (u : ℝ) : MeasurableSet (angularPrefix u) := by
  exact measurableSet_lt (measurable_subtype_coe.comp (AddCircle.measurableEquivIco P 0).measurable)
    measurable_const

private theorem prefix_mono : Monotone angularPrefix := by
  intro a b hab x hx
  exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hab (by positivity))

private theorem frontier_prefix (u : ℝ) :
    frontier (angularPrefix u) ⊆ ({0, ((P*u : ℝ) : OrdinateAngle)} : Set OrdinateAngle) := by
  intro z hz
  by_contra h
  have hz0 : z ≠ 0 := fun h0 => h (by simp [h0])
  have hzt : z ≠ ((P*u : ℝ) : OrdinateAngle) := fun h0 => h (by simp [h0])
  have hc : ContinuousAt angleRep z := continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (p:=P) (a:=0) (by simpa using hz0))
  have hneq : angleRep z ≠ P*u := by
    intro h0
    apply hzt
    calc z = ((angleRep z : ℝ) : OrdinateAngle) := (AddCircle.coe_equivIco (p:=P) (a:=0)).symm
         _ = _ := by rw [h0]
  rcases lt_or_gt_of_ne hneq with hlo | hhi
  · exact hz.2 (mem_interior_iff_mem_nhds.mpr (hc.eventually (Iio_mem_nhds hlo)))
  · have ho := hc.eventually (Ioi_mem_nhds hhi)
    exact (mem_closure_iff_frequently.mp hz.1) (ho.mono fun y hy => not_lt.mpr (le_of_lt hy))

private theorem haarPrefix_real {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (angularHaar : Measure OrdinateAngle).real (angularPrefix u) = u := by
  have hP : 0 < P := by positivity
  have hPu : P*u ≤ P := by nlinarith [hu.2]
  have he : (QuotientAddGroup.mk ⁻¹' angularPrefix u ∩ Ioc 0 (0+P) : Set ℝ) =ᵐ[volume]
      Ioo 0 (P*u) := by
    filter_upwards [(volume : Measure ℝ).ae_ne P] with x hx
    apply propext
    change x ∈ (QuotientAddGroup.mk ⁻¹' angularPrefix u ∩ Ioc 0 (0+P)) ↔ x ∈ Ioo 0 (P*u)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioo, zero_add]
    constructor
    · rintro ⟨hr,hl,hh⟩
      have hm : x ∈ Ico 0 (0+P) := ⟨hl.le,by simpa using lt_of_le_of_ne hh hx⟩
      change (AddCircle.equivIco P 0 (x : OrdinateAngle) : ℝ) < P*u at hr
      rw [AddCircle.equivIco_coe_of_mem hm] at hr
      exact ⟨hl,hr⟩
    · rintro ⟨hl,hh⟩
      have hm : x ∈ Ico 0 (0+P) := ⟨hl.le,by simpa using hh.trans_le hPu⟩
      refine ⟨?_,hl,(hh.trans_le hPu).le⟩
      change (AddCircle.equivIco P 0 (x : OrdinateAngle) : ℝ) < P*u
      rwa [AddCircle.equivIco_coe_of_mem hm]
  have hv : (volume : Measure OrdinateAngle) (angularPrefix u) = ENNReal.ofReal (P*u) := by
    rw [AddCircle.add_projection_respects_measure P 0 (measurablePrefix u), measure_congr he,
      Real.volume_Ioo,sub_zero]
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hv
  have ht := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hP.le,
    ENNReal.toReal_ofReal (mul_nonneg hP.le hu.1)] at ht
  change (AddCircle.haarAddCircle (angularPrefix u)).toReal = u
  exact (mul_left_cancel₀ hP.ne') ht

private def rawScaledLaw (a T : ℝ) : Measure OrdinateAngle :=
  ∑ c : Copies T, ENNReal.ofReal ((Ncount 0 T : ℝ)⁻¹) •
    Measure.dirac ((a * c.1.1.im : ℝ) : OrdinateAngle)

private theorem rawScaledLaw_probability (a T : ℝ) (hN : 0 < Ncount 0 T) :
    IsProbabilityMeasure (rawScaledLaw a T) := by
  constructor
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  simp only [rawScaledLaw, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  simp [hn]

/-- Empirical measure of angles a γ modulo 2π. Set a=2πα for fractional
parts of αγ modulo one. -/
def scaledAngularLaw (a T : ℝ) : ProbabilityMeasure OrdinateAngle :=
  if hN : 0 < Ncount 0 T then ⟨rawScaledLaw a T, rawScaledLaw_probability a T hN⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- At a populated cutoff the scaled angular probability measure is the explicit
uniform average over zero occurrences. -/
theorem scaledAngularLaw_measure (a T : ℝ) (hN : 0 < Ncount 0 T) :
    (scaledAngularLaw a T : Measure OrdinateAngle) =
      ∑ c : Copies T, ENNReal.ofReal ((Ncount 0 T : ℝ)⁻¹) •
        Measure.dirac ((a * c.1.1.im : ℝ) : OrdinateAngle) := by
  change (scaledAngularLaw a T : Measure OrdinateAngle) = rawScaledLaw a T
  simp [scaledAngularLaw, hN]

private theorem fourier_scaled (k : ℤ) (a t : ℝ) :
    fourier k ((a*t : ℝ) : OrdinateAngle) = ZeroOrdinate.phase ((k : ℝ)*a) t := by
  rw [fourier_coe_apply, ZeroOrdinate.phase]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integral_fourier_scaledAngularLaw (a T : ℝ) (hN : 0 < Ncount 0 T) (k : ℤ) :
    (∫ x : OrdinateAngle, fourier k x ∂(scaledAngularLaw a T : Measure OrdinateAngle)) =
      ordinateSum T ((k : ℝ)*a) / (Ncount 0 T : ℂ) := by
  rw [scaledAngularLaw_measure a T hN]
  rw [integral_finsetSum_measure (fun c _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Ncount 0 T : ℝ)⁻¹),
    ordinateSum, sum_eq_copies, Complex.real_smul, fourier_scaled,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [Finset.mul_sum]

/-- Unconditional weak Haar convergence at each fixed nonzero angular scale. -/
theorem tendsto_scaledAngularLaw_haar {a : ℝ} (ha : a ≠ 0) :
    Tendsto (scaledAngularLaw a) atTop (𝓝 angularHaar) := by
  have hE : Tendsto (fun T : ℝ => horizontalEnergy T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa only [show 1+1 = (2 : ℕ) by decide, displacementMoment_two] using tendsto_displacementMoment 1
  have hs := fixedStrip_of_relativeEnergy_tendsto_zero hE
  apply ProbabilityMeasure.tendsto_of_dense_test_integrals fourier span_fourier_closure_eq_top
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hi : (∫ x : OrdinateAngle, fourier k x ∂(angularHaar : Measure OrdinateAngle)) = 0 := by
    have h := congrFun (fourierCoeff_fourier (T:=2*Real.pi) k) 0
    simpa [fourierCoeff,angularHaar,Pi.single_apply,hk,Ne.symm hk] using h
  rw [hi]
  let u := (k : ℝ)*a
  have hu : u ≠ 0 := mul_ne_zero (by exact_mod_cast hk) ha
  have hm : Tendsto (fun T : ℝ => ordinateSum T u / (Ncount 0 T : ℂ)) atTop (𝓝 0) := by
    rcases lt_or_gt_of_ne hu with h | h
    · have h' := (tendsto_ordinate_div_count_of_pos (neg_pos.mpr h) hs).star
      simpa [ordinateSum_neg] using h'
    · exact tendsto_ordinate_div_count_of_pos h hs
  apply hm.congr'
  filter_upwards [eventually_count_pos] with T hN
  exact (integral_fourier_scaledAngularLaw a T hN k).symm

/-- Probability of the anchored half-open interval, with the true finite
copy measure whenever the zero count is positive. -/
def angularCDF (a T u : ℝ) : ℝ :=
  (scaledAngularLaw a T : Measure OrdinateAngle).real (angularPrefix u)

/-- Weak Haar convergence passes to anchored arcs even when the angular
scale depends on height. -/
theorem tendsto_angularCDF_of_tendsto {a : ℝ → ℝ} {u : ℝ}
    (hLaw : Tendsto (fun T => scaledAngularLaw (a T) T) atTop (𝓝 angularHaar))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T => angularCDF (a T) T u) atTop (𝓝 u) := by
  let : Nontrivial OrdinateAngle := ⟨⟨(Real.pi : OrdinateAngle), 0, Real.Angle.pi_ne_zero⟩⟩
  let : ConnectedSpace OrdinateAngle := inferInstance
  have hnull : (angularHaar : Measure OrdinateAngle) (frontier (angularPrefix u)) = 0 := by
    apply measure_mono_null (frontier_prefix u)
    change AddCircle.haarAddCircle ({0, ((P*u : ℝ) : OrdinateAngle)} : Set OrdinateAngle) = 0
    exact (Set.toFinite _).measure_zero _
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hLaw hnull
  have h : Tendsto (fun T => angularCDF (a T) T u) atTop
      (𝓝 ((angularHaar : Measure OrdinateAngle).real (angularPrefix u))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  simpa only [haarPrefix_real hu] using h

theorem tendsto_angularCDF {a u : ℝ} (ha : a ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T => angularCDF a T u) atTop (𝓝 u) :=
  tendsto_angularCDF_of_tendsto (a := fun _ => a) (tendsto_scaledAngularLaw_haar ha) hu

/-- Integer numerator of the arc count, listing zeros with analytic multiplicities. -/
def angularPrefixCount (a T u : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Copies T =>
    ((a*c.1.1.im : ℝ) : OrdinateAngle) ∈ angularPrefix u).card

theorem angularCDF_eq_count (a T u : ℝ) (hN : 0 < Ncount 0 T) :
    angularCDF a T u = (angularPrefixCount a T u : ℝ)/(Ncount 0 T : ℝ) := by
  classical
  let w := ENNReal.ofReal ((Ncount 0 T : ℝ)⁻¹)
  let hit (c : Copies T) := ((a * c.1.1.im : ℝ) : OrdinateAngle) ∈ angularPrefix u
  have hmass : (scaledAngularLaw a T : Measure OrdinateAngle) (angularPrefix u) =
      w*(angularPrefixCount a T u : ℝ≥0∞) := by
    have he : (scaledAngularLaw a T : Measure OrdinateAngle) = rawScaledLaw a T := by
      simp [scaledAngularLaw,hN]
    rw [he,rawScaledLaw,Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul]
    change (∑ c : Copies T, w * (Measure.dirac ((a*c.1.1.im : ℝ) : OrdinateAngle)) (angularPrefix u)) = _
    rw [← Finset.mul_sum]
    congr 1
    calc
      (∑ c : Copies T, (Measure.dirac ((a*c.1.1.im : ℝ) : OrdinateAngle)) (angularPrefix u)) =
          ∑ c : Copies T, (if hit c then 1 else 0 : ℝ≥0∞) := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : hit c <;> simp [Measure.dirac_apply' _ (measurablePrefix u),hit,Set.indicator,hit] at hc ⊢
            all_goals simp [hc]
      _ = (angularPrefixCount a T u : ℝ≥0∞) := by simp [angularPrefixCount,hit]
  change ((scaledAngularLaw a T : Measure OrdinateAngle) (angularPrefix u)).toReal = _
  rw [hmass,ENNReal.toReal_mul, ENNReal.toReal_natCast,
    show w.toReal = (Ncount 0 T : ℝ)⁻¹ from ENNReal.toReal_ofReal (by positivity)]
  ring

/-- A finite grid certificate; the interpolation cost is one grid cell. -/
theorem angularCDF_mesh_bound (a T : ℝ) {m : ℕ} (hm : 0 < m) {B : ℝ}
    (grid : ∀ j ≤ m, |angularCDF a T ((j : ℝ)/m) - (j : ℝ)/m| ≤ B)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |angularCDF a T u - u| ≤ B + 1/(m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have mono : Monotone (angularCDF a T) := fun _ _ h => measureReal_mono (prefix_mono h)
  by_cases top : u = 1
  · subst u
    have h := grid m le_rfl
    simp [hm'.ne'] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  let j := ⌊u*(m : ℝ)⌋₊
  have hfloor : (j : ℝ) ≤ u*(m : ℝ) := Nat.floor_le (mul_nonneg hu.1 hm'.le)
  have hnext : u*(m : ℝ) < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hjLt : j < m := by
    have h : (j : ℝ) < m := hfloor.trans_lt (by nlinarith [lt_of_le_of_ne hu.2 top])
    exact_mod_cast h
  have hlo : (j : ℝ)/m ≤ u := (div_le_iff₀ hm').mpr hfloor
  have hhi : u ≤ (↑(j+1): ℝ)/m := (le_div_iff₀ hm').mpr (by push_cast; linarith)
  have h1 := (abs_le.mp (grid j hjLt.le)).1
  have h2 := (abs_le.mp (grid (j+1) (Nat.succ_le_of_lt hjLt))).2
  have e : (↑(j+1): ℝ)/m = (j : ℝ)/m + 1/(m : ℝ) := by push_cast; ring
  rw [e] at hhi h2
  have lo := mono hlo
  have hi := mono hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The anchored interval discrepancy tends to zero, uniformly in the endpoint. -/
theorem eventually_uniform_angularCDF_of_tendsto {a : ℝ → ℝ} {ε : ℝ}
    (hLaw : Tendsto (fun T => scaledAngularLaw (a T) T) atTop (𝓝 angularHaar))
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, |angularCDF (a T) T u-u| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hm' : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2/ε).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have hcost : 1/(m : ℝ) < ε/2 := (div_lt_iff₀ hm').mpr (by nlinarith [(div_lt_iff₀ hε).mp hm])
  have hgrid : ∀ᶠ T : ℝ in atTop, ∀ j ∈ Finset.range (m+1),
      |angularCDF (a T) T ((j : ℝ)/m)-(j : ℝ)/m| < ε/2 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hu : (j : ℝ)/m ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity,(div_le_iff₀ hm').mpr (by simpa using (show (j : ℝ) ≤ m by exact_mod_cast hjm))⟩
    simpa [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto_angularCDF_of_tendsto hLaw hu) (ε/2) (by positivity))
  filter_upwards [hgrid] with T hT u hu
  have hh := angularCDF_mesh_bound (a T) T hm0 (B:=ε/2)
    (fun j hj => (hT j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le) hu
  linarith

theorem eventually_uniform_angularCDF {a : ℝ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, |angularCDF a T u-u| < ε :=
  eventually_uniform_angularCDF_of_tendsto (a := fun _ => a) (tendsto_scaledAngularLaw_haar ha) hε

/-- Uniform discrepancy for every half-open subinterval of a turn.
Both endpoints can be chosen after observing the height T. -/
theorem eventually_uniform_angular_intervals {a : ℝ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(scaledAngularLaw a T : Measure OrdinateAngle).real (angularPrefix v \ angularPrefix u)
        - (v-u)| < ε := by
  filter_upwards [eventually_uniform_angularCDF ha (show 0 < ε/2 by positivity)]
    with T ht u v hu huv hv
  have h1 := abs_lt.mp (ht u ⟨hu,huv.trans hv⟩)
  have h2 := abs_lt.mp (ht v ⟨hu.trans huv,hv⟩)
  rw [measureReal_sdiff (prefix_mono huv) (measurablePrefix u)]
  change |angularCDF a T v-angularCDF a T u-(v-u)| < ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem rescaled_mem_angularPrefix (α t u : ℝ) :
    (((P*α*t : ℝ) : OrdinateAngle) ∈ angularPrefix u) ↔ Int.fract (α*t) < u := by
  change (AddCircle.equivIco P 0 (QuotientAddGroup.mk (P*α*t)) : ℝ) < P*u ↔ _
  rw [AddCircle.coe_equivIco_mk_apply]
  have hp : 0 < P := by positivity
  have hproduct : P*α*t/P = α*t := by field_simp [hp.ne']
  rw [hproduct,mul_comm P u]
  exact mul_lt_mul_iff_of_pos_right hp

/-- Vanishing star discrepancy for any height-dependent fractional scale whose
rescaled angular laws converge to Haar measure. -/
theorem eventually_uniform_fractional_zero_count_of_tendsto {α : ℝ → ℝ} {ε : ℝ}
    (hLaw : Tendsto (fun T => scaledAngularLaw (2 * Real.pi * α T) T) atTop (𝓝 angularHaar))
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) 1,
      |((Finset.univ.filter fun c : Copies T => Int.fract (α T*c.1.1.im) < u).card : ℝ) /
        (Ncount 0 T : ℝ) - u| < ε := by
  classical
  filter_upwards [eventually_uniform_angularCDF_of_tendsto hLaw hε, eventually_count_pos]
    with T ht hN u hu
  have h := ht u hu
  rw [angularCDF_eq_count _ _ _ hN] at h
  simpa [angularPrefixCount,rescaled_mem_angularPrefix] using h

/-- The classical height-normalized star discrepancy statement with
fractional parts, half-open intervals and analytic multiplicity. -/
theorem eventually_uniform_fractional_zero_count {α : ℝ} (hα : α ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) 1,
      |((Finset.univ.filter fun c : Copies T => Int.fract (α*c.1.1.im) < u).card : ℝ) /
        (Ncount 0 T : ℝ) - u| < ε :=
  eventually_uniform_fractional_zero_count_of_tendsto (α := fun _ => α)
    (tendsto_scaledAngularLaw_haar (mul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hα)) hε

end RiemannResearch.Analysis.ActualZeroOrdinate
