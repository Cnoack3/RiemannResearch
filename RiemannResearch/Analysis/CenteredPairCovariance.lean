import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.OrdinateWindowVariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # A finite ordered pair identity with interval background

Source: the actual-zero covariance note, section 3. Only the anchor
label is removed. The two endpoint losses and the full interval overlap
enter before any upper bound is taken.
-/
noncomputable section
open MeasureTheory Filter Set
namespace RiemannResearch.Analysis.TentSpectralPairing
open TentFourierIntegral OrdinateWindowVariance

def background (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

instance background_finite (a b : ℝ) : IsFiniteMeasure (background a b) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top.ne

def atoms (s : Finset ℕ) (p : ℕ → ℝ) : Measure ℝ := ∑ i ∈ s, Measure.dirac (p i)

instance atoms_finite (s : Finset ℕ) (p : ℕ → ℝ) : IsFiniteMeasure (atoms s p) := by
  unfold atoms
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    infer_instance

theorem atoms_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset ℕ) (p : ℕ → ℝ) (f : ℝ → E) :
    (∫ x, f x ∂atoms s p) = ∑ i ∈ s, f (p i) := by
  unfold atoms
  have hi (i : ℕ) (_ : i ∈ s) : Integrable f (Measure.dirac (p i)) :=
    integrable_dirac (by simp)
  rw [integral_finsetSum_measure hi]
  simp only [integral_dirac]

def row (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in Ioc a b, f (y-x)

theorem row_shift {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (x : ℝ) :
    row a b f x = ∫ u in Ioc (a-x) (b-x), f u := by
  unfold row
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (by linarith : a-x ≤ b-x)]

theorem row_average {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (_hc : Continuous f) (hf : Integrable f) :
    cross (background a b) (background a b) f =
      ∫ u, tent (b-a) u * f u := by
  let k := fun x u => (Ioc (a-x) (b-x)).indicator f u
  have hi : Integrable (Function.uncurry k) ((background a b).prod volume) := by
    let S : Set (ℝ × ℝ) := (fun z => z.2 + z.1) ⁻¹' Ioc a b
    have he : Function.uncurry k = S.indicator (fun z => f z.2) := by
      funext z
      simp only [Function.uncurry,k,S,Set.indicator,mem_preimage,mem_Ioc,sub_lt_iff_lt_add,
        le_sub_iff_add_le]
    rw [he]
    apply (hf.comp_snd _).indicator
    exact measurableSet_Ioc.preimage (by fun_prop)
  have hk (x : ℝ) : row a b f x = ∫ u, k x u := by
    rw [row_shift hab]
    exact (integral_indicator measurableSet_Ioc).symm
  change (∫ x, row a b f x ∂background a b) = _
  simp_rw [hk]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have he : (fun x => k x u) = (Ioc (a-u) (b-u)).indicator (fun _ => f u) := by
    funext x
    simp only [k,Set.indicator,mem_Ioc,sub_lt_iff_lt_add,le_sub_iff_add_le,add_comm u x]
  rw [he,background,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,
    setIntegral_const,Real.volume_real_Ioc, smul_eq_mul]
  have ho := overlap_triangle (b-a) b (b-u)
  rw [show b-(b-a)=a by ring,show b-u-(b-a)=a-u by ring,sub_sub_cancel] at ho
  rw [ho]
  rfl

def pairs (s : Finset ℕ) (p : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, f (p j - p i)

theorem atoms_cross (s : Finset ℕ) (p : ℕ → ℝ) (f : ℝ → ℝ) :
    cross (atoms s p) (atoms s p) f = s.card * f 0 + pairs s p f := by
  unfold cross pairs
  rw [atoms_integral]
  simp_rw [atoms_integral]
  have hc : (s.card : ℝ) * f 0 = ∑ _i ∈ s, f 0 := by simp
  rw [hc,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase s (fun j => f (p j-p i)) hi, sub_self]

theorem centered_exact (s : Finset ℕ) (p : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    centered (atoms s p) (background a b) f =
      s.card * f 0 + pairs s p f - 2 * (∑ i ∈ s, row a b f (p i)) +
      ∫ u, tent (b-a) u * f u := by
  have hx : cross (atoms s p) (background a b) f = ∑ i ∈ s, row a b f (p i) :=
    atoms_integral s p (row a b f)
  have hy : cross (background a b) (atoms s p) f = ∑ i ∈ s, row a b f (p i) := by
    unfold cross
    simp_rw [atoms_integral]
    have hi (i : ℕ) (_ : i ∈ s) :
        Integrable (fun x => f (p i - x)) (background a b) := by
      exact (hc.comp (continuous_const.sub continuous_id)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← neg_sub x,he]
  rw [centered,atoms_cross,hx,hy,row_average hab hc hf]
  ring

end RiemannResearch.Analysis.TentSpectralPairing
