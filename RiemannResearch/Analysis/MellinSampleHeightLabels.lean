import RiemannResearch.Analysis.MellinSampleHeightShift
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSamplePoles
import RiemannResearch.Analysis.MellinSampleNear
import RiemannResearch.Analysis.MellinSampleField
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# All labels of the translated height field

Source: *Mellin sampling at zeta ordinates*, pp. 3–4. Each zero contributes
its analytic multiplicity at every center. These labels produce the series
for the derivative estimates and characterize the geometric hole event.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow MellinSampleTranslation
open MellinSampleOscillation MontgomeryPositiveGap XiOverlap

abbrev HeightCopy := Σ ρ : NontrivialZero, Fin (zeroMult ρ.val)
abbrev HeightLabel (s : Finset Center) := (↥s) × HeightCopy

def heightPosition (s : Finset Center) (T t : ℝ) (j : HeightLabel s) :=
  (actual T).x t j.2.1 - loc j.1.val

theorem height_no_hole {s : Finset Center} {T t D : ℝ}
    (hh : t ∉ (heightField s).hole T D) :
    ∃ j : HeightLabel s, |heightPosition s T t j| ≤ D := by
  change ¬ (∀ ρ, (actual T).x t ρ ∉ ⋃ q ∈ s, Icc (loc q-D) (loc q+D)) at hh
  simp only [not_forall, not_not, mem_iUnion] at hh
  obtain ⟨ρ,q,hq,h⟩ := hh
  have hρ : 1 ≤ (zeroMult ρ.val : ℝ) := (actual T).one_le ρ
  have hρ' : 1 ≤ zeroMult ρ.val := by exact_mod_cast hρ
  refine ⟨(⟨q,hq⟩,⟨ρ,⟨0,hρ'⟩⟩), ?_⟩
  change |(actual T).x t ρ - loc q| ≤ D
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

private theorem scale_spacing {T : ℝ} (ht : 1 < T) :
    unfoldingScale T * spacing T = 1 := by
  unfold unfoldingScale spacing
  field_simp [(Real.log_pos ht).ne']

theorem translated_atom {T : ℝ} (ht : 1 < T) (q : Center) (ρ : NontrivialZero) (t v : ℝ) :
    atom ((actual T).x t ρ - loc q) v =
      (basis q).test ((actual T).x (t + spacing T * v) ρ) := by
  have h : (actual T).x (t + spacing T * v) ρ = (actual T).x t ρ - v := by
    change unfoldingScale T * (ρ.val.im - (t + spacing T * v)) =
      unfoldingScale T * (ρ.val.im - t) - v
    rw [← sub_sub, mul_sub, ← mul_assoc, scale_spacing ht, one_mul]
  rw [h]
  simp only [basis, Probe.test, K, one_pow, atom,
    show loc q - ((actual T).x t ρ - v) = v - ((actual T).x t ρ - loc q) by ring]
  rw [div_mul_div_comm, one_mul]

theorem height_copies_sum (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (q : Center) (t v : ℝ) :
    HasSum (fun j : HeightCopy => atom ((actual T).x t j.1 - loc q) v)
      ((actual T).value (basis q) (t + spacing T * v)) := by
  let f := fun j : HeightCopy => atom ((actual T).x t j.1 - loc q) v
  have he (ρ : NontrivialZero) :
      ∑' i : Fin (zeroMult ρ.val), f ⟨ρ,i⟩ =
        (actual T).mass ρ * (basis q).test ((actual T).x (t + spacing T * v) ρ) := by
    rw [tsum_fintype]
    simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      translated_atom ht]
    rfl
  have hs : Summable f := by
    apply (summable_sigma_of_nonneg (f := f) (fun j => (atom_pos _ _).le)).mpr
    refine ⟨fun ρ => (hasSum_fintype _).summable, ?_⟩
    simp only [he]
    exact (observation rh ht _ _).summable
  have heq : ∑' j, f j = (actual T).value (basis q) (t + spacing T * v) := by
    rw [hs.tsum_sigma]
    simp only [he, Cloud.value]
  rw [← heq]
  exact hs.hasSum

theorem height_label_sum (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (s : Finset Center) (t v : ℝ) :
    HasSum (fun j => atom (heightPosition s T t j) v) (heightPotential s T t v) := by
  let f := fun j => atom (heightPosition s T t j) v
  have hh (q : ↥s) : HasSum (fun i => f (q,i))
      ((actual T).value (basis q.val) (t + spacing T * v)) :=
    height_copies_sum rh ht q.val t v
  have hs : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (fun _ => (atom_pos _ _).le)).mpr
    exact ⟨fun q => (hh q).summable, (hasSum_fintype _).summable⟩
  have heq : ∑' j, f j = heightPotential s T t v := by
    rw [hs.tsum_prod, tsum_fintype]
    simp only [fun q => (hh q).tsum_eq, heightPotential, heightSum]
    exact (Finset.sum_subtype s (p := fun q => q ∈ s) (fun _ => Iff.rfl)
      (fun q => (actual T).value (basis q) (t + spacing T * v))).symm
  rw [← heq]
  exact hs.hasSum

theorem height_potential_eq (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (s : Finset Center) (t : ℝ) :
    (heightField s).H T t = potential (heightPosition s T t) := by
  funext v
  exact (height_label_sum rh ht s t v).tsum_eq.symm

theorem height_labelled (rh : RiemannHypothesis) (s : Finset Center) :
    Labelled (heightField s) := by
  filter_upwards with u
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  filter_upwards with t _ hh
  exact ⟨HeightLabel s, heightPosition s T t, height_potential_eq rh ht s t,
    (height_label_sum rh ht s t 0).summable, height_no_hole hh⟩

def HeightCrowd (s : Finset Center) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
    limsup (fun T => (heightMeasure T).real ((heightField s).crowd T K)) atTop ≤
      C * Real.exp (-a * (K * Real.log K))

def HeightHole (s : Finset Center) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    limsup (fun T => (heightMeasure T).real (heightHoles s T D)) atTop ≤ C * (D^2)⁻¹

/-- The two height tail estimates and the common deterministic pole
witness suffice for all the analytic estimates on the dyadic height side. -/
theorem height_estimates (rh : RiemannHypothesis) {s : Finset Center}
    {B : ℝ} (hB : 0 ≤ B) (hp : PoleWitness B)
    (hc : HeightCrowd s) (hh : HeightHole s) : fieldEstimates heights s := by
  obtain ⟨C,a,hC,ha,hcrowd⟩ := hc
  obtain ⟨D,hD,hhole⟩ := hh
  obtain ⟨β,hβ,hosc⟩ :=
    ((height_labelled rh s).withWitness hp).oscillation_bound hB
  refine ⟨heightPotential s, heightHoles s, C+D+602, a, β, ?_⟩
  change (heightField s).Estimates (C+D+602) a β
  refine ⟨by linarith, ha, hβ, height_probability s, height_measurableCrowd s,
    height_measurableHole s, ?_, ?_, height_shiftLimit s, ?_⟩
  · intro K hK
    exact (hcrowd K hK).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · filter_upwards [hhole] with R hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · filter_upwards [hosc] with u hu
    filter_upwards [hu] with T hT
    filter_upwards [hT] with t ht hc hh
    exact (ht hc hh).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by unfold MellinSampleDecay.oscillation; positivity))

end RiemannResearch.Analysis.UnitProbe.MellinSampling
