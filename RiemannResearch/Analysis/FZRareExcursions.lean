import RiemannResearch.Analysis.FZEndpointBudget
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# A length criterion for all half-open arcs

Ford–Soundararajan–Zaharescu, https://arxiv.org/abs/0805.2745, Theorem 1(ii)
supplies the target constant. Here a Lebesgue length bound replaces RH.
The proof spends the positive and negative excursion lengths only once.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators NNReal
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def upperSet (F : ℝ → ℝ) (a : ℝ) := Icc (0 : ℝ) 1 ∩ {x | a < F x}
def lowerSet (F : ℝ → ℝ) (a : ℝ) := Icc (0 : ℝ) 1 ∩ {x | F x < -a}

def escape (F : ℝ → ℝ) (a : ℝ) :=
  volume.real (Icc (0 : ℝ) 1 ∩ {x | a < |F x|})

theorem escape_eq {F : ℝ → ℝ} (hm : Measurable F) {a : ℝ} (ha : 0 ≤ a) :
    escape F a = volume.real (upperSet F a) + volume.real (lowerSet F a) := by
  have hd : Disjoint (upperSet F a) (lowerSet F a) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (lt_irrefl a) (hx.2.trans (hy.2.trans_le (by linarith)))
  have he : Icc (0 : ℝ) 1 ∩ {x | a < |F x|} = upperSet F a ∪ lowerSet F a := by
    ext x
    simp only [upperSet,lowerSet,mem_inter_iff,mem_union,mem_ofPred_eq,lt_abs,and_or_left]
    rw [show a < -F x ↔ F x < -a by constructor <;> intro h <;> linarith]
  rw [escape,he,measureReal_union hd
    (measurableSet_Icc.inter (measurableSet_lt hm measurable_const))
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne]

theorem excursion_bounds {F : ℝ → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hB : 0 < B) (hs : Slope F B) (h0 : F 0 = 0) (h1 : F 1 = 0)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    F y ≤ a + B * volume.real (upperSet F a) ∧
    -F y ≤ a + B * volume.real (lowerSet F a) := by
  obtain ⟨hl,hu⟩ := hy
  constructor
  · let d := (F y - a) / B
    have he : d*B = F y - a := div_mul_cancel₀ _ hB.ne'
    have hd : y+d ≤ 1 := by
      apply le_of_mul_le_mul_right _ hB
      linarith [hs y 1 hl hu le_rfl]
    have hsub : Ioo y (y+d) ⊆ upperSet F a := by
      intro x hx
      have hx' := hx.2.le.trans hd
      refine ⟨⟨hl.trans hx.1.le,hx'⟩,?_⟩
      change a < F x
      linarith [hs y x hl hx.1.le hx',mul_lt_mul_of_pos_left hx.2 hB]
    have h := measureReal_mono (μ:=volume) hsub
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    rw [Real.volume_real_Ioo] at h
    have h' : d ≤ volume.real (upperSet F a) := by linarith [le_max_left (y+d-y) 0]
    linarith [mul_le_mul_of_nonneg_left h' hB.le]
  · let d := (-F y - a) / B
    have he : d*B = -F y - a := div_mul_cancel₀ _ hB.ne'
    have hd : 0 ≤ y-d := by
      apply le_of_mul_le_mul_right _ hB
      linarith [hs 0 y le_rfl hl hu]
    have hsub : Ioo (y-d) y ⊆ lowerSet F a := by
      intro x hx
      have hx' := hd.trans hx.1.le
      refine ⟨⟨hx',hx.2.le.trans hu⟩,?_⟩
      change F x < -a
      linarith [hs x y hx' hx.2.le hu,mul_lt_mul_of_pos_left hx.1 hB]
    have h := measureReal_mono (μ:=volume) hsub
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    rw [Real.volume_real_Ioo] at h
    have h' : d ≤ volume.real (lowerSet F a) := by linarith [le_max_left (y-(y-d)) 0]
    linarith [mul_le_mul_of_nonneg_left h' hB.le]

theorem arc_escape {F : ℝ → ℝ} {a B : ℝ} (hm : Measurable F) (ha : 0 ≤ a)
    (hB : 0 < B) (hs : Slope F B) (h0 : F 0 = 0) (h1 : F 1 = 0)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |F y - F x| ≤ 2 * a + B * escape F a := by
  rw [escape_eq hm ha,abs_le]
  obtain ⟨hx₁,hx₂⟩ := excursion_bounds ha hB hs h0 h1 hx
  obtain ⟨hy₁,hy₂⟩ := excursion_bounds ha hB hs h0 h1 hy
  constructor <;> linarith


/-- Only the length of the exceptional endpoints is controlled. -/
def Rare (α : ℝ) (G : ℝ → ℝ) (a C : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, escape (residual α G T) a ≤ C / Real.log T

theorem arcs_of_rare {α a C : ℝ} (ha : 0 ≤ a) {G : ℝ → ℝ}
    (hg : ContDiff ℝ 1 G) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hr : Rare α G a C) {b : ℝ} (hb : 2 * a + C / (2 * Real.pi) < b) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(M α T y - M α T x) - (G y - G x)| < b := by
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  filter_upwards [hr,eventually_gt_atTop (0 : ℝ),
    (width_cost (K+1 : ℝ) C).eventually_lt_const
      (show C / (2 * Real.pi) < b - 2 * a by linarith)] with T ht hT hbT
  let B := (Ncount 0 T : ℝ) / T + (K + 1 : ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hs : Slope (residual α G T) B := by
    intro x y hx hxy hy
    unfold B
    linarith [slope_residual hK hT α x y hx hxy hy]
  have hm : Measurable (residual α G T) := (meas_M α T).sub hg.continuous.measurable
  intro x hx y hy
  rw [show M α T y - M α T x - (G y - G x) =
    residual α G T y - residual α G T x by unfold residual; ring]
  refine (arc_escape hm ha hB hs (by simp [residual,(M_ends α T).1,h0])
    (by simp [residual,(M_ends α T).2,h1]) hx hy).trans_lt ?_
  change B * (C / Real.log T) < b - 2 * a at hbT
  linarith [mul_le_mul_of_nonneg_left ht hB.le]

theorem fsz_of_rare {α a C : ℝ} (ha : 0 ≤ a) {G : ℝ → ℝ}
    (hg : ContDiff ℝ 1 G) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hr : Rare α G a C) (hc : 2 * a + C / (2 * Real.pi) ≤ α / 2)
    {b : ℝ} (hb : α / 2 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(M α T y - M α T x) - (G y - G x)| < b :=
  arcs_of_rare ha hg h0 h1 hr (hc.trans_lt hb)

/-- One diagonal tail condition characterizes Conjecture A. -/
theorem uniform_iff_rare {α : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) :
    UniformLimit α G ↔ ∀ a : ℝ, 0 < a → Rare α G a a := by
  constructor
  · intro hu a ha
    filter_upwards [hu a ha,eventually_gt_atTop (1 : ℝ)] with T ht hT
    have he : Icc (0 : ℝ) 1 ∩ {x | a < |residual α G T x|} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun x hx => (ht x hx.1).not_ge (le_of_lt hx.2)
    rw [escape,he,measureReal_empty]
    exact div_nonneg ha.le (Real.log_pos hT).le
  · intro hr ε he
    have h := Real.pi_gt_three
    have hb : 2*(ε/4) + (ε/4) / (2 * Real.pi) < ε := by
      rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [arcs_of_rare (a:=ε/4) (by positivity) hg h0 h1
      (hr _ (by positivity)) hb] with T ht
    intro y hy
    simpa [residual,(M_ends α T).1,h0] using ht 0 (left_mem_Icc.mpr zero_le_one) y hy

#print axioms fsz_of_rare
#print axioms uniform_iff_rare

end RiemannResearch.Analysis.FZInterval
