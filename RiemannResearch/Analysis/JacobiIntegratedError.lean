import RiemannResearch.Analysis.JacobiClassGRH
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# Integrated squared error over all major-arc numerators

Source: JacobiFixedCapture.md. The residue discrepancies are extended
by zero on nonunits. The DFT error is summed over *all* numerators.
-/
noncomputable section
open Finset MeasureTheory FourierTransform
namespace RiemannResearch.Analysis.JacobiGap
open RiemannResearch.NumberTheory.GRHProgressions

def classVector (X q : ℕ) [NeZero q] (Y t v : ℝ) (r : ZMod q) : ℂ :=
  if r.val.Coprime q then
    residueTwist X Y
      (fun n => if n.Prime ∧ n % q = r.val % q then
        Complex.exp (Complex.I * t * Real.log ((n:ℝ)/X)) else 0)
      (fun x => bandWeight X t x * (q.totient : ℂ)⁻¹) v
  else 0

def denominatorEnergy (X Q q : ℕ) (Y t : ℝ) : ℝ :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    let B := (Q:ℝ) / (q * (X : ℝ))
    ∫ v in Set.Icc (-B) B, ∑ a, ‖ZMod.dft (classVector X q Y t v) a‖ ^ 2
  else 0

private theorem twist_cont {X : ℕ} {Y : ℝ} (c : ℕ → ℂ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (X : ℝ) Y)) :
    Continuous (residueTwist X Y c f) := by
  let g := (Set.Ioc (X : ℝ) Y).indicator f
  have hi : Integrable g :=
    ((hf.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have he : (fun v => ∫ x in Set.Ioc (X : ℝ) Y, negTone v x * f x) = 𝓕 g := by
    funext v
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ Set.Ioc (X : ℝ) Y <;> simp [g,h,negTone]
  unfold residueTwist
  exact Continuous.sub (by unfold negTone; fun_prop) (he.symm ▸ hc)

theorem vec_cont (X q : ℕ) [NeZero q] (Y t : ℝ) (hx : 1 < (X : ℝ))
    (r : ZMod q) : Continuous (fun v => classVector X q Y t v r) := by
  by_cases h : r.val.Coprime q
  · simp only [classVector, if_pos h]
    apply twist_cont
    apply continuousOn_of_forall_continuousAt
    intro x hm
    have hx' : 1 < x := hx.trans_le hm.1
    have hn : x ≠ 0 := by linarith
    have hl := (Real.log_pos hx').ne'
    unfold bandWeight bandPhase
    fun_prop (disch := assumption)
  · simp only [classVector, if_neg h]
    exact continuous_const

theorem integrated_all_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 6 ≤ X → Q ≤ X →
      ∀ Y ∈ Set.Icc (X : ℝ) (3*X), ∀ t : ℝ,
        (∑ q ∈ Icc 1 Q, denominatorEnergy X Q q Y t) ≤
          C * (4 + 2*|t|)^2 * (Real.log X)^2 * (Q:ℝ)^3 := by
  obtain ⟨K,hK,h⟩ := integrated_twist_GRH grh
  refine ⟨2 * (4 + 16*Real.pi^2) * K^2, by positivity, ?_⟩
  intro X Q hx hQ Y hY t
  let D := K * (4 + 2*|t|)
  let A := D * Real.sqrt X * Real.log X
  let M := (4 + 16*Real.pi^2) * D^2 * (Real.log X)^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hx' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hX : 0 < (X : ℝ) := by linarith
  refine le_trans (integrated_budget Q (fun q => denominatorEnergy X Q q Y t) hM ?_)
    (le_of_eq (by unfold M D; ring))
  intro q hq
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hq0 : 0 < q := hq₁
  let : NeZero q := ⟨hq0.ne'⟩
  let B := (Q:ℝ) / (q * (X : ℝ))
  have hb : 0 ≤ B := by unfold B; positivity
  let W := 4*B*A^2 + 8*Real.pi^2*B^2*(A^2*(Y-X))
  have hw : 0 ≤ W := by
    have := sub_nonneg.mpr hY.1
    unfold W
    positivity
  rw [denominatorEnergy,dif_pos hq0]
  refine (integrated_numerators (B := B) (M := W) (classVector X q Y t)
    (fun r => ((vec_cont X q Y t hx' r).norm.pow 2).integrableOn_Icc) ?_).trans ?_
  · intro r
    by_cases hr : r.val.Coprime q
    · simp only [classVector, if_pos hr]
      exact h q r.val X hq0 hr (hq₂.trans hQ) hx Y hY t B hb
    · simpa [classVector,hr] using hw
  · have hle : Y-X ≤ 2 * (X : ℝ) := by linarith [hY.2]
    calc
      _ ≤ (q:ℝ)^2 * (4*B*A^2 + 8*Real.pi^2*B^2*(A^2*(2*X))) := by
        unfold W
        gcongr
      _ = D^2 * (Real.log X)^2 *
          (4 * ((q:ℝ) * Q) + 16*Real.pi^2*(Q:ℝ)^2) := by
        unfold A B
        have hs := Real.sq_sqrt hX.le
        simp only [mul_pow, hs]
        field_simp
        ring
      _ ≤ _ := by
        unfold M
        have h₁ : 0 ≤ D^2 * (Real.log X)^2 * (Q:ℝ)^2 := by positivity
        have h₂ : 0 ≤ D^2 * (Real.log X)^2 * Real.pi^2 * (q:ℝ) * Q := by positivity
        linarith only [h₁,h₂]

run_cmd do
  for ax in (← Lean.collectAxioms ``integrated_all_GRH) do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax}"

end RiemannResearch.Analysis.JacobiGap
end
