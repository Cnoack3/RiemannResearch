import RiemannResearch.Analysis.OrdinateTailApproximation
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A tail criterion for the unit limit

The random variable is the joint product Y of the unit readings. The
character is applied to 1 + Y so the logarithm stays bounded even at
zero. The frequency i reads back 1 + Y. The arithmetic convergence at
the sampled frequencies remains an explicit input.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open OrdinateRigidity AriasRodgersHeight PoissonWindow
open RiemannResearch.Probability.OrderedPalm

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def Readings.complexAvg (X : Readings Ω) (f : C(Cube, ℂ)) : ℂ :=
  ∫ u, f (X.sample u) ∂X.μ

lemma Readings.intC (X : Readings Ω) (hx : X.Valid) (f : C(Cube, ℂ)) :
    Integrable (fun u => f (X.sample u)) X.μ := by
  have := hx.1
  exact (integrable_const ‖f‖).mono' (f.continuous.measurable.comp X.meas).aestronglyMeasurable
    (ae_of_all _ fun u => f.norm_coe_le_norm (X.sample u))

lemma Readings.sub_bound (X : Readings Ω) (hx : X.Valid) (f g : C(Cube, ℂ)) :
    dist (X.complexAvg f) (X.complexAvg g) ≤ dist f g := by
  have := hx.1
  rw [dist_eq_norm,dist_eq_norm,Readings.complexAvg,Readings.complexAvg,
    ← integral_sub (X.intC hx f) (X.intC hx g)]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := X.μ) (C := ‖f-g‖)
      (f := fun u => f (X.sample u) - g (X.sample u))
      (ae_of_all _ fun u => (f-g).norm_coe_le_norm (X.sample u)))

def sampledSpace (X : ℝ → Readings Ω) (Y : Readings Ξ)
    (hx : ∀ᶠ T in atTop, (X T).Valid) (hy : Y.Valid) : Submodule ℂ C(Cube, ℂ) where
  carrier := {f | Tendsto (fun T => (X T).complexAvg f) atTop (𝓝 (Y.complexAvg f))}
  zero_mem' := by simp [Readings.complexAvg]
  add_mem' := by
    intro f g hf hg
    simp only [mem_ofPred_eq] at hf hg ⊢
    have ha {A : Type} [MeasurableSpace A] (Z : Readings A) (hz : Z.Valid) :
        Z.complexAvg (f+g) = Z.complexAvg f + Z.complexAvg g :=
      integral_add (Z.intC hz f) (Z.intC hz g)
    rw [ha Y hy]
    apply (hf.add hg).congr'
    exact hx.mono fun _ ht => (ha _ ht).symm
  smul_mem' := by
    intro c f hf
    simp only [mem_ofPred_eq] at hf ⊢
    have ha {A : Type} [MeasurableSpace A] (Z : Readings A) :
        Z.complexAvg (c • f) = c * Z.complexAvg f := integral_const_mul _ _
    simp_rw [ha]
    exact hf.const_mul c

lemma sampled_closed (X : ℝ → Readings Ω) (Y : Readings Ξ)
    (hx : ∀ᶠ T in atTop, (X T).Valid) (hy : Y.Valid) :
    IsClosed (sampledSpace X Y hx hy : Set C(Cube, ℂ)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  change Tendsto (fun T => (X T).complexAvg f) atTop (𝓝 (Y.complexAvg f))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf (ε/3) (by positivity)
  change Tendsto (fun T => (X T).complexAvg g) atTop (𝓝 (Y.complexAvg g)) at hg
  filter_upwards [hx,Metric.tendsto_nhds.mp hg (ε/3) (by positivity)] with T ht hu
  have e := dist_triangle4 ((X T).complexAvg f) ((X T).complexAvg g)
    (Y.complexAvg g) (Y.complexAvg f)
  have hd := Y.sub_bound hy g f
  rw [dist_comm g f] at hd
  linarith [(X T).sub_bound ht f g]

lemma product_pos (s : Finset Center) (x : Cube) : 0 < 1 + product s x := by
  rw [product_apply]
  exact add_pos_of_pos_of_nonneg one_pos (Finset.prod_nonneg fun q _ => (x q).property.1)

def logProduct (s : Finset Center) : C(Cube,ℝ) :=
  ⟨fun x => Real.log (1 + product s x),
    (continuous_const.add (product s).continuous).log fun x => (product_pos s x).ne'⟩

lemma eval_i (s : Finset Center) (X : Readings Ω) (hx : X.Valid) :
    X.complexAvg (mellinPhase (logProduct s) Complex.I) = 1 + (X.avg (product s) : ℂ) := by
  have := hx.1
  have he (x : Cube) : mellinPhase (logProduct s) Complex.I x = 1 + (product s x : ℂ) := by
    rw [mellinPhase_apply,neg_mul,Complex.I_mul_I,neg_neg,one_mul,← Complex.ofReal_exp]
    change (Real.exp (Real.log (1 + product s x)) : ℂ) = _
    rw [Real.exp_log (product_pos s x)]
    simp
  have hi : Integrable (fun u => product s (X.sample u)) X.μ :=
    (integrable_const ‖product s‖).mono'
      ((product s).continuous.measurable.comp X.meas).aestronglyMeasurable
      (ae_of_all _ fun u => (product s).norm_coe_le_norm (X.sample u))
  unfold Readings.complexAvg Readings.avg
  simp_rw [he]
  rw [integral_add (integrable_const _) hi.ofReal,integral_complex_ofReal,
    integral_const,probReal_univ,one_smul]

/-- Each frequency is the imaginary part of a genuine zeta zero.
The argument of the Mellin character ranges from 1 to 2. -/
def TailLimit (H : ℝ) (sine : SineProcessExists) : Prop :=
  ∀ s : Finset Center, ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im →
    Tendsto (fun T => (heights T).complexAvg (mellinPhase (logProduct s) ρ.im)) atTop
      (𝓝 ((readings sineCloud (ordinarySine sine)).complexAvg (mellinPhase (logProduct s) ρ.im)))

lemma complex_of_unit (rh : RiemannHypothesis) (sine : SineProcessExists)
    (h : UnitLimit (ordinarySine sine)) (f : C(Cube, ℂ)) :
    Tendsto (fun T => (heights T).complexAvg f) atTop
      (𝓝 ((readings sineCloud (ordinarySine sine)).complexAvg f)) := by
  obtain ⟨law,hc⟩ := ordinarySine_spec sine
  have hf := sine_finite law hc
  let r : C(Cube,ℝ) := ⟨_,Complex.continuous_re.comp f.continuous⟩
  let i : C(Cube,ℝ) := ⟨_,Complex.continuous_im.comp f.continuous⟩
  have hid {A : Type} [MeasurableSpace A] (X : Readings A) (hx : X.Valid) :
      X.complexAvg f = (X.avg r : ℂ) + (X.avg i : ℂ) * Complex.I := by
    have hm := X.intC hx f
    have er : X.avg r = (X.complexAvg f).re := integral_re hm
    have ei : X.avg i = (X.complexAvg f).im := integral_im hm
    rw [er,ei,Complex.re_add_im]
  rw [hid _ (readings_valid _ inferInstance hf)]
  have ht (g : C(Cube,ℝ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto (fun T => (heights T).avg g) atTop _ from xi_continuous_limit rh hf h g)
  apply ((ht r).add ((ht i).mul_const Complex.I)).congr'
  filter_upwards [actual_finite rh] with T hT
  exact (hid _ (readings_valid _ hT.1 hT.2)).symm

theorem unit_iff_tail (rh : RiemannHypothesis) (sine : SineProcessExists) (H : ℝ) :
    UnitLimit (ordinarySine sine) ↔ TailLimit H sine := by
  refine ⟨fun h _ _ _ _ _ => complex_of_unit rh sine h _, ?_⟩
  intro h s
  obtain ⟨law,hc⟩ := ordinarySine_spec sine
  let Y := readings sineCloud (ordinarySine sine)
  have hy : Y.Valid := readings_valid _ inferInstance (sine_finite law hc)
  have hx : ∀ᶠ T in atTop, (heights T).Valid :=
    (actual_finite rh).mono fun _ ht => readings_valid _ ht.1 ht.2
  let V := sampledSpace heights Y hx hy
  have hsub : Submodule.span ℂ (range fun ρ : {ρ : ℂ // IsNontrivialZero ρ ∧
      0 < ρ.im ∧ H < ρ.im} => mellinPhase (logProduct s) (ρ.val.im : ℂ)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ρ,rfl⟩
    exact h s ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2
  let f := mellinPhase (logProduct s) Complex.I
  have ht : f ∈ V := closure_minimal (show _ ⊆ (V : Set C(Cube, ℂ)) from hsub)
    (sampled_closed heights Y hx hy) (mellinPhase_mem_tail H (logProduct s) Complex.I)
  change Tendsto (fun T => (heights T).complexAvg f) atTop (𝓝 (Y.complexAvg f)) at ht
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp ht).sub_const 1
  have he {A : Type} [MeasurableSpace A] (X : Readings A) (hv : X.Valid) :
      (X.complexAvg f).re - 1 = X.avg (product s) := by
    unfold f
    rw [eval_i s X hv]
    simp
  change Tendsto (fun T => ((heights T).complexAvg f).re - 1) atTop
    (𝓝 ((Y.complexAvg f).re - 1)) at hr
  rw [he Y hy] at hr
  rw [unit_transform]
  apply hr.congr'
  filter_upwards [hx,eventually_gt_atTop (1:ℝ)] with T hT ht'
  rw [he _ hT,xiReading_eq rh ht',unit_transform]
  rfl

end RiemannResearch.Analysis.UnitProbe
