import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
# From fixed shifts to a uniform estimate

A quantitative transfer for the periodized mollified moment in FZEndpointEstimates.md.
Li–Radziwiłł, https://arxiv.org/abs/1208.2684, Theorem 3 supplies the fixed-shift
motivation. The analytic inputs to this lemma include a uniform approximation
and a restriction inequality such as Tikhonov–Yuditskii, Theorem 1.1,
https://arxiv.org/abs/1809.09726. Neither analytic input is postulated globally.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.FZInterval

/-- On any set of length greater than m the supremum controls the whole period. -/
def Restriction (P : ℝ → ℝ) (m : ℝ≥0∞) (R : ℝ) : Prop :=
  ∀ E : Set ℝ, E ⊆ Icc (0 : ℝ) 1 → MeasurableSet E → m < volume E →
    ∀ b : ℝ, 0 ≤ b → (∀ x ∈ E, |P x| ≤ b) →
    ∀ x ∈ Icc (0 : ℝ) 1, |P x| ≤ R*b

/-- No shift-uniform threshold is required in the pointwise hypothesis. -/
theorem fixed_to_uniform {F P : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {m : ℝ≥0∞}
    (hm : m < volume (Icc (0 : ℝ) 1)) (hr : Tendsto r atTop atTop)
    (hp : ∀ n, Measurable (P n))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ n in atTop, |F n x| ≤ 1 / (r n)^2)
    (ht : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |F n x - P n x| ≤ 1 / (r n)^2)
    (hb : ∀ᶠ n in atTop, Restriction (P n) m (r n)) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |F n x| ≤ 3 / r n := by
  let E (k : ℕ) := Icc (0 : ℝ) 1 ∩ ⋂ n ≥ k, {x : ℝ | |P n x| ≤ 2 / (r n)^2}
  have hme (k : ℕ) : MeasurableSet (E k) := by
    apply measurableSet_Icc.inter
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp (hp n)) measurable_const
  have hmono : Monotone E := by
    intro i j hij x hx
    exact ⟨hx.1,mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hx.2 n (hij.trans hn)⟩
  have hcov : (⋃ k, E k) = Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((hf x hx).and ht)
    refine mem_iUnion.mpr ⟨k,hx,mem_iInter₂.mpr fun n hn => ?_⟩
    change |P n x| ≤ 2 / (r n)^2
    obtain ⟨hu,hv⟩ := hk n hn
    have hd := abs_sub_abs_le_abs_sub (P n x) (F n x)
    rw [abs_sub_comm (P n x) (F n x)] at hd
    rw [show 2 / (r n)^2 = 1 / (r n)^2 + 1 / (r n)^2 by ring]
    linarith [hv x hx]
  have hc := tendsto_measure_iUnion_atTop (μ:=volume) hmono
  rw [hcov] at hc
  filter_upwards [hc.eventually_const_lt hm,ht,hb,hr.eventually (eventually_ge_atTop 1)]
    with n hn hu hv hrn
  have hpos : 0 < r n := zero_lt_one.trans_le hrn
  have hk := hv (E n) inter_subset_left (hme n) hn (2 / (r n)^2) (by positivity)
    (fun x hx => mem_iInter₂.mp hx.2 n le_rfl)
  intro x hx
  have hw : 1 / (r n)^2 + r n * (2 / (r n)^2) ≤ 3 / r n := by
    field_simp
    linarith
  linarith [abs_sub_abs_le_abs_sub (F n x) (P n x),hu x hx,hk x hx]

theorem uniform_zero {F : ℕ → ℝ → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |F n x| ≤ 3 / r n) :
    TendstoUniformlyOn F (fun _ => 0) atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have h : Tendsto (fun n => 3 / r n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hr.inv_tendsto_atTop.const_mul (3 : ℝ)
  filter_upwards [hb,h.eventually_lt_const he] with n hn ht
  intro x hx
  simpa [Real.dist_eq] using (hn x hx).trans_lt ht

#print axioms fixed_to_uniform
#print axioms uniform_zero

end RiemannResearch.Analysis.FZInterval
