import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiSixthMode
import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Lean.Util.CollectAxioms

/-!
# How much twin mass does the strict minor-arc test require?

Source: the user's Jacobi question and (HL1)-(HL5) in Jacobi_Sixth_Mode.pdf.
The signed energy identity is exact. A fixed relative saving for the minor
arcs forces a cofinal lower bound of Hardy-Littlewood order, provided
the major energy can be captured on fixed frequency intervals. The
analytic major-arc capture and the strict minor-arc saving are separate
inputs, neither is asserted here.
-/
noncomputable section
open Finset MeasureTheory AddCircle Filter Zeta23
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi TwinDelta TwinPowerTransfer CalibratedTwins
local notation "ν₁" => (@AddCircle.haarAddCircle 1 inferInstance)
local notation "𝕋₁" => AddCircle (1 : ℝ)

variable {X : ℕ} {r : ℕ → ℝ} {S : Set 𝕋₁} {T H : ℝ}

def twinWave (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ block X, mellinTest X t n * (bit n : ℂ)

theorem twinWave_bound (X : ℕ) (t : ℝ) : ‖twinWave X t‖ ≤ (delta X : ℝ) := by
  rw [delta_sum,Nat.cast_sum]
  unfold twinWave
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hu : ‖mellinTest X t n‖ = 1 := by
    simp [mellinTest,Complex.norm_exp]
  simp [hu]

theorem twinWave_continuous (X : ℕ) : Continuous (twinWave X) := by
  unfold twinWave mellinTest
  fun_prop

private theorem realArc_continuous (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁)
    (w : ℝ → ℕ → ℝ) (hw : ∀ n, Continuous (fun t => w t n)) :
    Continuous (fun t => realArc X r (w t) S) := by
  let f : ℝ → 𝕋₁ → ℂ :=
    fun t x => fourier (-((2 : ℕ) : ℤ)) x • crossWave X r (w t) x
  have h : Continuous (Function.uncurry f) := by
    have hw' (n : ℕ) : Continuous (fun z : ℝ × 𝕋₁ => w z.1 n) :=
      (hw n).comp continuous_fst
    simp only [f,crossWave,FMZBands.wave]
    fun_prop
  have hi := continuous_parametric_integral_of_continuous (μ := Measure.restrict ν₁ S)
    (f := f) h isCompact_univ
  simp only [Measure.restrict_univ] at hi
  exact hi

theorem arc_continuous (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁) :
    Continuous (fun t => arc X r (mellinTest X t) S) := by
  unfold arc
  refine Continuous.add (realArc_continuous X r S _ ?_) (continuous_const.mul
    (realArc_continuous X r S _ ?_)) <;> intro n <;> unfold mellinTest <;> fun_prop

/-- Twice the signed projection of the full wave against the major arcs. -/
def polarTerm (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁) (T : ℝ) :=
  ∫ t in Set.Icc (-T) T, 2 * (twinWave X t * conj (arc X r (mellinTest X t) S)).re

def fourSiteEnergy (X : ℕ) (T : ℝ) :=
  ∫ t in Set.Icc (-T) T, ‖twinWave X t‖^2

theorem energy_decomposition (hr : Recovered X r) (hS : MeasurableSet S) (T : ℝ) :
    arcEnergy X r Sᶜ T =
      arcEnergy X r S T + fourSiteEnergy X T - polarTerm X r S T := by
  have hm := arc_continuous X r S
  have hv := twinWave_continuous X
  have i₁ : IntegrableOn (fun t => ‖arc X r (mellinTest X t) S‖^2) (Set.Icc (-T) T) :=
    (hm.norm.pow 2).integrableOn_Icc
  have i₂ : IntegrableOn (fun t => ‖twinWave X t‖^2) (Set.Icc (-T) T) :=
    (hv.norm.pow 2).integrableOn_Icc
  have hp (u v : ℝ → ℂ) (hu : Continuous u) (hv' : Continuous v) :
      Continuous (fun t => 2 * (u t * conj (v t)).re) := by fun_prop
  have h₃ := hp _ _ hv hm
  have isum : IntegrableOn (fun t => ‖arc X r (mellinTest X t) S‖^2 +
      ‖twinWave X t‖^2) (Set.Icc (-T) T) := i₁.add i₂
  have i₃ := h₃.integrableOn_Icc (μ := volume) (a := -T) (b := T)
  unfold arcEnergy fourSiteEnergy polarTerm
  rw [← integral_add i₁ i₂,← integral_sub isum i₃]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ‖arc X r (mellinTest X t) Sᶜ‖^2 = ‖arc X r (mellinTest X t) S‖^2 +
    ‖twinWave X t‖^2 - 2 * (twinWave X t * conj (arc X r (mellinTest X t) S)).re
  have eq : twinWave X t = arc X r (mellinTest X t) S + arc X r (mellinTest X t) Sᶜ :=
    (arc_split hr hS _).symm
  rw [eq]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def massScale (X : ℕ) : ℝ := (Real.log X)^2 / X
def twinMass (X : ℕ) : ℝ := massScale X * (delta X : ℝ)
def scaledArc (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁) (T : ℝ) :=
  (massScale X)^2 * arcEnergy X r S T

theorem massScale_nonneg (X : ℕ) : 0 ≤ massScale X := by unfold massScale; positivity
theorem twinMass_nonneg (X : ℕ) : 0 ≤ twinMass X :=
  mul_nonneg (massScale_nonneg X) (Nat.cast_nonneg _)

theorem scaledArc_nonneg (X : ℕ) (r : ℕ → ℝ) (S : Set 𝕋₁) (T : ℝ) : 0 ≤ scaledArc X r S T :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem scalar_bound {a m n d : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (_hn : 0 ≤ n) (hd : 0 ≤ d) (hle : a * m ≤ a * n + d) :
    a^2*m^2 ≤ (1+d)*(a^2*n^2)+d*(1+d) := by
  have hb := pow_le_pow_left₀ (mul_nonneg ha hm) hle 2
  nlinarith only [hb, mul_nonneg hd (sq_nonneg (a*n-1))]

/-- A small mass cannot explain a fixed energy deficit on even one captured interval. -/
theorem captured_bound (hr : Recovered X r) (hS : MeasurableSet S)
    (hH : 0 ≤ H) (ht : H ≤ T) :
    scaledArc X r S H ≤ (1+twinMass X)*scaledArc X r Sᶜ T +
      2*H*(twinMass X*(1+twinMass X)) := by
  let a := massScale X
  let d := twinMass X
  let M := fun t => ‖arc X r (mellinTest X t) S‖^2
  let N := fun t => ‖arc X r (mellinTest X t) Sᶜ‖^2
  have hm : Continuous M := (arc_continuous X r S).norm.pow 2
  have hn : Continuous N := (arc_continuous X r Sᶜ).norm.pow 2
  have iM : IntegrableOn M (Set.Icc (-H) H) := hm.integrableOn_Icc
  have iN : IntegrableOn N (Set.Icc (-H) H) := hn.integrableOn_Icc
  have iC : IntegrableOn (fun _ : ℝ => d*(1+d)) (Set.Icc (-H) H) :=
    continuous_const.integrableOn_Icc
  have hpoint (t : ℝ) : a^2 * M t ≤ (1+d)*(a^2 * N t)+d*(1+d) := by
    have he : arc X r (mellinTest X t) S + arc X r (mellinTest X t) Sᶜ = twinWave X t :=
      arc_split hr hS _
    have hle : ‖arc X r (mellinTest X t) S‖ ≤ ‖arc X r (mellinTest X t) Sᶜ‖ + delta X := by
      have h := norm_sub_le (twinWave X t) (arc X r (mellinTest X t) Sᶜ)
      rw [← he,add_sub_cancel_right,he] at h
      exact h.trans (by linarith [twinWave_bound X t])
    refine scalar_bound (massScale_nonneg X) (norm_nonneg _) (norm_nonneg _)
      (twinMass_nonneg X) ?_
    have hb := mul_le_mul_of_nonneg_left hle (massScale_nonneg X)
    rw [mul_add] at hb
    exact hb
  have he := integral_mono (iM.const_mul (a^2)) (((iN.const_mul (a^2)).const_mul (1+d)).add iC)
    hpoint
  change (∫ t in Set.Icc (-H) H, a^2 * M t) ≤ ∫ t in Set.Icc (-H) H,
    (1+d)*(a^2 * N t)+d*(1+d) at he
  rw [integral_add ((iN.const_mul (a^2)).const_mul (1+d)) iC,integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ H - -H),smul_eq_mul,show H - -H = 2*H by ring] at he
  have hmono : (∫ t in Set.Icc (-H) H, N t) ≤ ∫ t in Set.Icc (-T) T, N t :=
    setIntegral_mono_set hn.integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => Set.Icc_subset_Icc (neg_le_neg ht) ht hx)
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (sq_nonneg a))
    (add_nonneg zero_le_one (twinMass_nonneg X))) le_rfl)

theorem lower_of_capture (hr : Recovered X r) (hS : MeasurableSet S)
    (hH : 0 < H) (ht : H ≤ T) {b m : ℝ} (hb : 0 ≤ b)
    (hm : m ≤ scaledArc X r S H) (hn : scaledArc X r Sᶜ T ≤ b) :
    min 1 ((m-b)/(b+4*H)) ≤ twinMass X := by
  by_cases hd : 1 ≤ twinMass X
  · exact (min_le_left _ _).trans hd
  refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < b+4*H)).mpr ?_)
  have hv := captured_bound hr hS hH.le ht
  have hu := mul_le_mul_of_nonneg_left hn (add_nonneg zero_le_one (twinMass_nonneg X))
  have hq := mul_nonneg (mul_nonneg hH.le (twinMass_nonneg X)) (sub_nonneg.mpr ((not_le.mp hd).le))
  linarith only [hm,hv,hu,hq]

/-- Capture of every strict sublevel of the limiting major-arc mass
on a sufficiently large but fixed frequency interval. -/
def FixedCapture (R : ℕ → ℕ → ℝ) (Q : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ b : ℝ, b < C → ∃ H m : ℝ, 0 < H ∧ b < m ∧
    ∀ᶠ X in atTop, m ≤ scaledArc X (R X) (majorSet X (Q X)) H

/-- Strict liminf cut, valid even without an a priori bound on the energies. -/
def MinorSaving (R : ℕ → ℕ → ℝ) (Q : ℕ → ℕ) (T : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ b : ℝ, b < C ∧ ∃ᶠ X in atTop, scaledArc X (R X) (majorSet X (Q X))ᶜ (T X) < b

theorem saving_of_liminf {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {T : ℕ → ℝ} {C : ℝ}
    (hb : IsCoboundedUnder (· ≥ ·) atTop
      (fun X => scaledArc X (R X) (majorSet X (Q X))ᶜ (T X)))
    (hl : liminf (fun X => scaledArc X (R X) (majorSet X (Q X))ᶜ (T X)) atTop < C) :
    MinorSaving R Q T C := by
  obtain ⟨b,hlb,hbc⟩ := exists_between hl
  exact ⟨b,hbc,frequently_lt_of_liminf_lt hb hlb⟩

/-- In particular a fixed saving implies many pairs on an unbounded sequence.
The analytic hypotheses are explicit. -/
theorem mass_of_saving {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {T : ℕ → ℝ} {C : ℝ}
    (hr : ∀ᶠ X in atTop, Recovered X (R X)) (ht : Tendsto T atTop atTop)
    (hm : FixedCapture R Q C) (hs : MinorSaving R Q T C) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ X in atTop, c ≤ twinMass X := by
  obtain ⟨b,hb,hf⟩ := hs
  obtain ⟨H,m,hH,hm,hg⟩ := hm b hb
  obtain ⟨Y,hY⟩ := hf.exists
  have hb0 := lt_of_le_of_lt (scaledArc_nonneg Y _ _ _) hY
  refine ⟨min 1 ((m-b)/(b+4*H)),lt_min zero_lt_one
    (div_pos (sub_pos.mpr hm) (by positivity)),?_⟩
  apply (((hf.and_eventually hr).and_eventually hg).and_eventually
    (ht.eventually (eventually_ge_atTop H))).mono
  rintro X ⟨⟨⟨hi,hR⟩,hM⟩,hT⟩
  exact lower_of_capture hR (major_measurable _ _) hH hT hb0.le hM hi.le

theorem actual_mass_of_saving (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    {Q : ℕ → ℕ} {T : ℕ → ℝ} {C : ℝ} (ht : Tendsto T atTop atTop)
    (hm : FixedCapture (fun X => read X (η X) (P X)) Q C)
    (hs : MinorSaving (fun X => read X (η X) (P X)) Q T C) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ X in atTop, c ≤ twinMass X) ∧ Twins := by
  have hr : ∀ᶠ X in atTop, Recovered X (read X (η X) (P X)) := by
    filter_upwards [hp,uniform_ball rh] with X h hu
    exact hu _ h.1 _ h.2
  have hmass := mass_of_saving hr ht hm hs
  refine ⟨hmass,?_⟩
  rw [← actual_copy ℂ rh hp]
  obtain ⟨c,hc,hf⟩ := hmass
  apply (hf.and_eventually hr).mono
  rintro X ⟨h,hR⟩
  rw [gain_iff ℂ hR]
  by_contra! hz
  rw [twinMass,Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at h
  exact (not_le.mpr hc) h

run_cmd do
  for decl in [``twinWave_bound,``arc_continuous,``energy_decomposition,
      ``captured_bound,``lower_of_capture,``saving_of_liminf,``mass_of_saving,``actual_mass_of_saving] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
