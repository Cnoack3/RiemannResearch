import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct rational products determine a continuous field of readings

Source: user-provided argument on unit Poisson tests, 28 December 2026.
This is the compact-cube step in the width-one criterion. The test
algebra uses a variant of the stabilizer in GapLaplaceDetermination.
An unused rational center can approximate a repeated center in each
product because the readings obey a common modulus of continuity.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe

abbrev Center := ↥(Ioo (0 : ℚ) 1)
abbrev Cube := Center → unitInterval

def loc (q : Center) : ℝ := q.val

theorem fresh (q : Center) (s : Finset Center) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : Center, r ∉ s ∧ |loc q - loc r| < δ := by
  have hq : loc q < 1 := by unfold loc; exact_mod_cast q.property.2
  have hx (a : Finset Center) : ∀ b : ℝ, loc q < b → b ≤ 1 →
      ∃ r : Center, r ∉ a ∧ loc q < loc r ∧ loc r < b := by
    induction a using Finset.induction_on with
    | empty =>
      intro b hb hb'
      obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hb
      have h₁ : 0 < (u:ℝ) := lt_trans (by unfold loc; exact_mod_cast q.property.1 : 0 < loc q) hu
      have h₂ := hu'.trans_le hb'
      exact ⟨⟨u,by exact_mod_cast h₁,by exact_mod_cast h₂⟩,by simp,hu,hu'⟩
    | @insert r a _ ih =>
      intro b hb hb'
      obtain ⟨u,hu,h₁,h₂⟩ := ih b hb hb'
      by_cases hr : u = r
      · subst r
        obtain ⟨v,hv,h₃,h₄⟩ := ih _ h₁ (h₂.le.trans hb')
        have hne : v ≠ u := fun he => h₄.ne (congrArg loc he)
        exact ⟨v,by simp [hne,hv],h₃,h₄.trans h₂⟩
      · exact ⟨u,by simp [hr,hu],h₁,h₂⟩
  obtain ⟨r,hr,h₁,h₂⟩ := hx s (min (loc q + δ) 1)
    (lt_min (by linarith) hq) (min_le_right _ _)
  exact ⟨r,hr,by rw [abs_of_neg (sub_neg.mpr h₁)]; linarith [(lt_min_iff.mp h₂).1]⟩

def coord (q : Center) : C(Cube, ℝ) := ⟨fun z => (z q).val, by fun_prop⟩

def product (s : Finset Center) : C(Cube, ℝ) := ∏ q ∈ s, coord q

theorem product_apply (s : Finset Center) (z : Cube) :
    product s z = ∏ q ∈ s, (z q).val := by
  simp [product,coord]

private theorem product_bound (s : Finset Center) (z : Cube) : |product s z| ≤ 1 := by
  rw [product_apply,abs_of_nonneg (Finset.prod_nonneg (fun q _ => (z q).property.1))]
  exact Finset.prod_le_one (fun q _ => (z q).property.1) (fun q _ => (z q).property.2)

/-- The probability hypothesis is needed only eventually along the height filter. -/
structure Readings (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  sample : Ω → Cube
  meas : Measurable sample

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

namespace Readings
variable (R : Readings Ω)

def Valid : Prop :=
  IsProbabilityMeasure R.μ ∧ ∀ q r : Center, |loc q - loc r| ≤ 1 / 4 →
    ∀ᵐ u ∂R.μ, |coord q (R.sample u) - coord r (R.sample u)| ≤ 4*|loc q - loc r|

def avg (f : C(Cube, ℝ)) : ℝ := ∫ u, f (R.sample u) ∂R.μ

private theorem integrable (hr : R.Valid) (f : C(Cube, ℝ)) :
    Integrable (fun u => f (R.sample u)) R.μ := by
  let _ := hr.1
  exact (integrable_const ‖f‖).mono' (f.continuous.measurable.comp R.meas).aestronglyMeasurable
    (ae_of_all _ fun u => f.norm_coe_le_norm (R.sample u))

private theorem avg_add (hr : R.Valid) (f g : C(Cube, ℝ)) :
    R.avg (f+g) = R.avg f + R.avg g :=
  integral_add (R.integrable hr f) (R.integrable hr g)

private theorem avg_bound (hr : R.Valid) {f g : C(Cube, ℝ)} {d : ℝ}
    (hb : ∀ᵐ u ∂R.μ, |f (R.sample u) - g (R.sample u)| ≤ d) :
    |R.avg f - R.avg g| ≤ d := by
  let _ := hr.1
  rw [avg, avg, ← integral_sub (R.integrable hr f) (R.integrable hr g), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he := integral_mono_ae ((R.integrable hr f).sub (R.integrable hr g)).norm
    (integrable_const d) (by
      filter_upwards [hb] with u hu
      change ‖f (R.sample u) - g (R.sample u)‖ ≤ d
      rwa [Real.norm_eq_abs])
  rw [integral_const, probReal_univ, one_smul] at he
  exact he

private theorem replace_coord (hr : R.Valid) (g : C(Cube, ℝ)) (s : Finset Center)
    {q r : Center} (h : |loc q - loc r| ≤ 1 / 4) :
    |R.avg (coord q * g * product s) - R.avg (coord r * g * product s)| ≤
      4*|loc q - loc r| * ‖g‖ := by
  apply R.avg_bound hr
  filter_upwards [hr.2 q r h] with u hu
  simp only [ContinuousMap.mul_apply, ← sub_mul, abs_mul]
  have hg : |g (R.sample u)| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _
  exact (mul_le_of_le_one_right (by positivity) (product_bound _ _)).trans
    (mul_le_mul hu hg (abs_nonneg _) (by positivity))

end Readings

variable (X : ℝ → Readings Ω) (Y : Readings Ξ)

def Converges (f : C(Cube, ℝ)) : Prop :=
  Tendsto (fun T => (X T).avg f) atTop (𝓝 (Y.avg f))

/-- Joint tests in which every center occurs at most once. -/
def Distinct : Prop := ∀ s : Finset Center, Converges X Y (product s)

private def Good (g : C(Cube, ℝ)) : Prop :=
  ∀ s : Finset Center, Converges X Y (g * product s)

variable (hx : ∀ᶠ T in atTop, (X T).Valid) (hy : Y.Valid)

private def stabilizer (hx : ∀ᶠ T in atTop, (X T).Valid) (hy : Y.Valid) :
    Subalgebra ℝ C(Cube, ℝ) where
  carrier := {f | ∀ g, Good X Y g → Good X Y (f*g)}
  zero_mem' := by
    intro g _ s
    simp [Converges,Readings.avg]
  one_mem' := by
    intro g hg
    simpa using hg
  add_mem' := by
    intro a b ha hb g hg s
    rw [add_mul,add_mul]
    unfold Converges
    rw [Y.avg_add hy]
    have h₁ := ha g hg s
    have h₂ := hb g hg s
    unfold Converges at h₁ h₂
    apply (h₁.add h₂).congr'
    filter_upwards [hx] with T ht
    exact ((X T).avg_add ht _ _).symm
  mul_mem' := by
    intro a b ha hb g hg
    rw [mul_assoc]
    exact ha _ (hb _ hg)
  algebraMap_mem' := by
    intro r g hg s
    rw [mul_assoc]
    have he (R : Readings Ω) :
        R.avg (algebraMap ℝ C(Cube, ℝ) r * (g * product s)) = r * R.avg (g * product s) :=
      integral_const_mul _ _
    have he' : Y.avg (algebraMap ℝ C(Cube, ℝ) r * (g * product s)) =
        r * Y.avg (g * product s) := integral_const_mul _ _
    unfold Converges
    simp_rw [he,he']
    exact (show Tendsto _ _ _ from hg s).const_mul r

private theorem approx_test {f : C(Cube, ℝ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Converges X Y g ∧
      (∀ᶠ T in atTop, |(X T).avg f - (X T).avg g| ≤ ε) ∧ |Y.avg f - Y.avg g| ≤ ε) :
    Converges X Y f := by
  rw [Converges,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g,hg,h₁,h₂⟩ := h (ε/3) (by positivity)
  rw [Converges,Metric.tendsto_nhds] at hg
  filter_upwards [h₁,hg (ε/3) (by positivity)] with T ht hu
  rw [Real.dist_eq,abs_lt] at hu ⊢
  rw [abs_le] at ht h₂
  constructor <;> linarith

include hx hy in
private theorem coord_mem (q : Center) : coord q ∈ stabilizer X Y hx hy := by
  intro g hg s
  apply approx_test X Y
  intro ε he
  let δ := min (1 / 4:ℝ) (ε/(4*(‖g‖+1)))
  obtain ⟨r,hr,hqr⟩ := fresh q s (by unfold δ; positivity : 0 < δ)
  have h₁ : |loc q - loc r| ≤ 1 / 4 := hqr.le.trans (min_le_left _ _)
  have h₂ : 4*|loc q - loc r| * ‖g‖ ≤ ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(‖g‖+1))).mp
      (hqr.trans_le (min_le_right _ _))
    linarith [abs_nonneg (loc q - loc r)]
  refine ⟨coord r * g * product s,?_,?_,(Y.replace_coord hy g s h₁).trans h₂⟩
  · rw [show coord r * g * product s = g * product (insert r s) by
      rw [product,product,Finset.prod_insert hr]; ring]
    exact hg _
  · exact hx.mono fun T ht => ((X T).replace_coord ht g s h₁).trans h₂

include hx hy in
private theorem separates : (stabilizer X Y hx hy).SeparatesPoints := by
  intro x y h
  obtain ⟨q,hq⟩ : ∃ q, x q ≠ y q := Function.ne_iff.mp h
  exact ⟨_,⟨coord q,coord_mem X Y hx hy q,rfl⟩,fun he => hq (Subtype.ext he)⟩

include hx hy in
/-- Distinct products suffice for every continuous statistic of the compact
cube, even one that depends on infinitely many rational coordinates. -/
theorem continuous_limit (hd : Distinct X Y) (f : C(Cube, ℝ)) : Converges X Y f := by
  have h : Good X Y 1 := fun s => by simpa only [one_mul] using hd s
  apply approx_test X Y
  intro ε he
  obtain ⟨g,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (stabilizer X Y hx hy) (separates X Y hx hy) f ε he
  have hb (z : Cube) : |f z - (g : C(Cube, ℝ)) z| ≤ ε := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact (((g : C(Cube, ℝ))-f).norm_coe_le_norm z).trans hg.le
  refine ⟨g,?_,hx.mono (fun T ht => (X T).avg_bound ht (ae_of_all _ fun u => hb _)),
    Y.avg_bound hy (ae_of_all _ fun u => hb _)⟩
  have heq := g.property 1 h ∅
  simpa only [product,Finset.prod_empty,mul_one] using heq

end RiemannResearch.Analysis.UnitProbe
