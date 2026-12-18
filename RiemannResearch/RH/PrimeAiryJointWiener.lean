/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryPinning
import RiemannResearch.RH.PrimeAiryMargin
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import RiemannResearch.RH.PrimeAiryGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RiemannResearch.RH.PrimeAiryUniformRank

/-!
# Joint mesh and rank limits on the Wiener stack

RH gives a uniform negative height margin of one fifth by the prime estimates. The only process
inputs are one-sided tightness of increments and convergence of scalar
readings. We do not assume independence between meshes, ranks, or centers.
The event estimate controls *all* sufficiently fine meshes simultaneously
at each large rank. No growth relation between the two indices is needed.
Source: The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#pinning
and the Wiener rank experiment on the same page.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

/-- The origin is exactly the unit-time scalar reading. -/
theorem first_origin {r : ℕ} (hr : 0 < r) (ω : Stack) : first r ω 0 = chi r ω := by
  simp [first, centered, duration, offset, ratio_self hr, chi]

/-- Only upward increments from the origin matter. The quadratic term
removes the parabola added in the definition of `first`. -/
def originControl (A : ℝ → ℝ) (ε δ M : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, A x - x^2 - A 0 ≤ M ∧ (x < δ → A x - x^2 - A 0 ≤ ε)

/-- The one-sided bounds in probability used here are weaker than full
tightness in continuous path space. The measure of the exceptional set
can equally well be read as outer measure. -/
def OriginTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ M : ℝ, 0 < δ ∧
    ∀ᶠ r : ℕ in atTop, law.real {ω | ¬ originControl (first r ω) ε δ M} < η


/-- Asymptotic compact containment for the actual restrictions to [0,1].
Only the mass of exceptional paths is used, so this formulation does not
require a chosen continuous version or measurability of the restriction map. -/
def CompactContainment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℕ → Ω → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : Set C(↥(Icc (0 : ℝ) 1), ℝ), IsCompact K ∧
    ∀ᶠ r : ℕ in atTop, μ.real {ω | ¬ ∃ f ∈ K, ∀ x : ↥(Icc (0 : ℝ) 1), f x = P r ω x} < η

/-- Joint evaluation is uniformly continuous on K × [0,1] and its range
is bounded. The same compact set supplies both increment estimates. -/
theorem control_of_compact_containment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Ω → ℝ → ℝ)
    (ht : CompactContainment μ (fun r ω x => A r ω x - x ^ 2))
    (ε : ℝ) (he : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, μ.real {ω | ¬ originControl (A r ω) ε δ M} < η := by
  obtain ⟨K, hK, hprob⟩ := ht η hη
  let I := ↥(Icc (0 : ℝ) 1)
  let z : I := ⟨0, by constructor <;> norm_num⟩
  let v : C(I, ℝ) × I → ℝ := fun p => p.1 p.2
  have hv : Continuous v := continuous_eval
  have hD : IsCompact (K ×ˢ (Set.univ : Set I)) := hK.prod isCompact_univ
  obtain ⟨M, hM⟩ := (hD.image hv).bddAbove
  obtain ⟨m, hm⟩ := (hD.image hv).bddBelow
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hv.continuousOn) ε he
  refine ⟨δ, M - m, hd, ?_⟩
  filter_upwards [hprob] with r hr
  refine lt_of_le_of_lt (measureReal_mono ?_) hr
  rintro ω hbad ⟨f, hf, hpath⟩
  apply hbad
  intro x hx
  let y : I := ⟨x, hx⟩
  have hy : (f, y) ∈ K ×ˢ (Set.univ : Set I) := ⟨hf, mem_univ _⟩
  have hz : (f, z) ∈ K ×ˢ (Set.univ : Set I) := ⟨hf, mem_univ _⟩
  have hfy : f y = A r ω x - x ^ 2 := hpath y
  have hfz : f z = A r ω 0 := by simpa [z] using hpath z
  rw [← hfy, ← hfz]
  constructor
  · have hupper : f y ≤ M := hM (mem_image_of_mem v hy)
    have hlower : m ≤ f z := hm (mem_image_of_mem v hz)
    exact sub_le_sub hupper hlower
  · intro hx'
    have hdist : dist (f, y) (f, z) < δ := by
      rw [Prod.dist_eq]
      change max (dist f f) (dist x (0 : ℝ)) < δ
      rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact max_lt hd hx'
    have hinc : dist (f y) (f z) < ε := hδ _ hy _ hz hdist
    rw [Real.dist_eq] at hinc
    exact (abs_lt.mp hinc).2.le

/-- Compact containment of the linearly centered Wiener top line suffices. -/
theorem originTight_of_compact_containment
    (ht : CompactContainment law (fun r ω x => centered r 0 r 0 x ω)) : OriginTight := by
  exact control_of_compact_containment law first (by
    simpa only [first, add_sub_cancel_right] using ht)

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.originTight_of_compact_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originTight_of_compact_containment

/-- Finite estimate. One only needs to pay the excess M - ε away from zero. -/
theorem originControl.grid_bound {A : ℝ → ℝ} {ε δ M : ℝ} {s n : ℕ}
    (hA : originControl A ε δ M) (hd : 0 < δ) (hn : 0 < n)
    (hb : ∀ j : ℕ, height s j ≤ -(1 / 5 : ℝ) * (j : ℝ) ^ (2/3 : ℝ))
    (hN : (M - ε) * Real.sqrt n ≤
      (1 / 5 : ℝ) * δ ^ (2/3 : ℝ) * (n : ℝ) ^ (2/3 : ℝ)) :
    |grid s n A - A 0| ≤ ε := by
  rw [abs_of_nonneg (sub_nonneg.mpr (origin_le s n A)), sub_le_iff_le_add, grid_le_iff]
  intro j hj
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (Nat.cast_le.mpr hj)⟩
  obtain ⟨hglobal, hlocal⟩ := hA _ hx
  rcases lt_or_ge ((j : ℝ) / n) δ with h|h
  · have hnon : height s j ≤ 0 := (hb j).trans
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hdiv := div_nonpos_of_nonpos_of_nonneg hnon (Real.sqrt_nonneg n)
    linarith only [hlocal h, hdiv]
  · have hjd := (le_div_iff₀ hn').mp h
    have hpow := Real.rpow_le_rpow (by positivity) hjd (by norm_num : (0 : ℝ) ≤ 2/3)
    rw [Real.mul_rpow hd.le hn'.le] at hpow
    have hdiv : height s j / Real.sqrt n ≤ ε - M := by
      rw [div_le_iff₀ (by positivity : 0 < Real.sqrt n)]
      nlinarith only [hb j, hN, hpow]
    linarith only [hglobal, hdiv]

private theorem eventually_penalty (ε M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (M - ε) * Real.sqrt n ≤
      (1 / 5 : ℝ) * δ ^ (2/3 : ℝ) * (n : ℝ) ^ (2/3 : ℝ) := by
  let b : ℝ := (1 / 5 : ℝ) * δ ^ (2/3 : ℝ)
  have hb : 0 < b := by unfold b; positivity
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3 - 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_gt_atTop ((M - ε) / b), eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  change (M - ε) / b < (n : ℝ) ^ (2/3 - 1/2 : ℝ) at hn
  rw [Real.rpow_sub hn0, div_lt_div_iff₀ hb (by positivity), ← Real.sqrt_eq_rpow] at hn
  exact (hn.trans_eq (mul_comm _ _)).le

/-- At each large rank a single exceptional set covers all centers and
all sufficiently fine meshes. -/
theorem joint_grid_probability
    (hRH : RiemannHypothesis)
    (ht : OriginTight) (ε : ℝ) (he : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ N R : ℕ, ∀ r ≥ R, law.real {ω | ∃ n ≥ N, ∃ s ≥ 3,
      ε < |grid s n (first r ω) - chi r ω|} < η := by
  obtain ⟨δ, M, hd, hbad⟩ := ht ε he η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_penalty ε M hd).and (eventually_gt_atTop 0))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hbad.and (eventually_gt_atTop 0))
  refine ⟨N, R, fun r hr => ?_⟩
  obtain ⟨hprob, hr'⟩ := hR r hr
  refine lt_of_le_of_lt (measureReal_mono ?_) hprob
  rintro ω ⟨n, hn, s, hs, h⟩ hgood
  rw [← first_origin hr' ω] at h
  exact h.not_ge (originControl.grid_bound hgood hd (hN n hn).2
    (height_margin (polynomial_budget_RH hRH) s hs) (hN n hn).1)

/-- Exact finite comparison at any threshold. -/
theorem grid_reading_bounds (s n r : ℕ) (hr : 0 < r) (a ε : ℝ) :
    reading r (a - ε) ≤ cdf law (first r) s n a +
      law.real {ω | ε < |grid s n (first r ω) - chi r ω|} ∧
    cdf law (first r) s n a ≤ reading r a := by
  constructor
  · refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω hω
    change chi r ω ≤ a - ε at hω
    by_cases h : grid s n (first r ω) ≤ a
    · exact Or.inl h
    · right
      exact lt_of_lt_of_le (by linarith only [h, hω]) (le_abs_self (grid s n (first r ω) - chi r ω))
  · refine measureReal_mono ?_
    intro ω hω
    change chi r ω ≤ a
    rw [← first_origin hr ω]
    exact (origin_le s n (first r ω)).trans hω

/-- Uniform joint convergence at any continuity point of the limiting CDF. -/
theorem joint_cdf
    (hRH : RiemannHypothesis)
    (ht : OriginTight) {F : ℝ → ℝ} {a : ℝ} (hF : ContinuousAt F a)
    (hread : ∀ x : ℝ, Tendsto (fun r => reading r x) atTop (𝓝 (F x)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N R : ℕ, ∀ n ≥ N, ∀ r ≥ R, ∀ s ≥ 3, |cdf law (first r) s n a - F a| < ε := by
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hF (ε / 3) (by positivity)
  have hnear := hδ (x := a - δ / 2) (by
    rw [Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < δ / 2)]
    linarith)
  rw [Real.dist_eq] at hnear
  obtain ⟨N, R, hNR⟩ := joint_grid_probability hRH ht (δ / 2) (by positivity)
    (ε / 3) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((((hread a).eventually (gt_mem_nhds (show F a < F a + ε by linarith))).and
      ((hread (a - δ / 2)).eventually (lt_mem_nhds
        (show F (a - δ / 2) - ε / 3 < F (a - δ / 2) by linarith)))).and (eventually_gt_atTop 0))
  refine ⟨N, max R K, fun n hn r hr s hs => ?_⟩
  obtain ⟨⟨hu, hl⟩, hr'⟩ := hK r ((le_max_right _ _).trans hr)
  have hbad : law.real {ω | δ / 2 < |grid s n (first r ω) - chi r ω|} < ε / 3 := by
    refine lt_of_le_of_lt (measureReal_mono ?_) (hNR r ((le_max_left _ _).trans hr))
    exact fun ω hω => ⟨n, hn, s, hs, hω⟩
  obtain ⟨hlow, hhigh⟩ := grid_reading_bounds s n r hr' a (δ / 2)
  rw [abs_lt]
  constructor
  · linarith only [hlow, hbad, hl, (abs_lt.mp hnear).1]
  · linarith only [hhigh, hu]

/-- The zero-level statistic from the finite Wiener experiment. -/
theorem joint_finiteCDF
    (hRH : RiemannHypothesis)
    (ht : OriginTight) {F : ℝ → ℝ} (hF : ContinuousAt F 0)
    (hread : ∀ x : ℝ, Tendsto (fun r => reading r x) atTop (𝓝 (F x)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N R : ℕ, ∀ n ≥ N, ∀ r ≥ R, ∀ s ≥ 3, |finiteCDF s n r - F 0| < ε :=
  joint_cdf hRH ht hF hread ε he

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.joint_grid_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_grid_probability
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.joint_finiteCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_finiteCDF


/-- For a single continuous path, every maximizer localizes at zero.
The threshold mesh can be chosen independently of the center. -/
theorem uniform_slice_pin
    (hRH : RiemannHypothesis)
    {A : ℝ → ℝ} (hA : Continuous A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≥ 3, |grid s n A - A 0| < ε ∧
      ∀ j ≤ n, grid s n A ≤ score s n A j → (j : ℝ) / n < ε := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hA.continuousOn
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := 0))
    (ε / 2) (by positivity)
  let M := A x - A 0
  have ha : originControl A (ε / 2) δ M := by
    intro y hy
    constructor
    · have hy' : A y ≤ A x := hx hy
      unfold M
      linarith only [hy', sq_nonneg y]
    · intro hl
      have ht := hδ (x := y) (by simpa [Real.dist_eq, abs_of_nonneg hy.1] using hl)
      rw [Real.dist_eq] at ht
      linarith only [(abs_lt.mp ht).2, sq_nonneg y]
  filter_upwards [eventually_penalty (ε / 2) M hd, eventually_penalty (-1) M he,
    eventually_gt_atTop 0] with n hnear hfar hn
  intro s hs
  refine ⟨lt_of_le_of_lt (ha.grid_bound hd hn
    (height_margin (polynomial_budget_RH hRH) s hs) hnear) (by linarith), ?_⟩
  intro j hj hmax
  by_contra! h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (Nat.cast_le.mpr hj)⟩
  have hjd := (le_div_iff₀ hn').mp h
  have hpow := Real.rpow_le_rpow (by positivity) hjd (by norm_num : (0 : ℝ) ≤ 2/3)
  rw [Real.mul_rpow he.le hn'.le] at hpow
  have hdiv : height s j / Real.sqrt n ≤ -1 - M := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt n)]
    nlinarith only [height_margin (polynomial_budget_RH hRH) s hs j, hfar, hpow]
  rw [score] at hmax
  linarith only [(ha _ hy).1, origin_le s n A, hmax, hdiv]

/-- At every atom-free level, convergence on a single random slice is
uniform over all centers. No independence or tail assumptions are used. -/
theorem uniform_slice_cdf
    (hRH : RiemannHypothesis)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ℝ → ℝ) (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) {a : ℝ} (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ a)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≥ 3, |cdf μ A s n a - μ.real {ω | A ω 0 ≤ a}| < ε := by
  let E : ℕ → Set Ω := fun n => {ω | ∀ s ≥ 3, grid s n (A ω) ≤ a}
  let S : Set Ω := {ω | A ω 0 ≤ a}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    simp only [E, grid_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (hm _) measurable_const
  have hS : MeasurableSet S := measurableSet_le (hm 0) measurable_const
  let f := fun n => (E n).indicator (1 : Ω → ℝ)
  let g := S.indicator (1 : Ω → ℝ)
  have ht : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (measurable_one.indicator (hE n) : Measurable (f n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all μ fun ω => by
        by_cases hw : ω ∈ E n <;> simp [f, hw]
    · filter_upwards [ha, hc] with ω hw hn
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hn with h|h
      · filter_upwards [uniform_slice_pin hRH hw (a - A ω 0) (sub_pos.mpr h)] with n hp
        have hω : ω ∈ E n := by
          intro s hs
          linarith only [(abs_lt.mp (hp s hs).1).2]
        have hω' : ω ∈ S := h.le
        simp [f, g, hω, hω']
      · filter_upwards with n
        have hω : ω ∉ E n := by
          intro hmem
          exact h.not_ge ((origin_le 3 n (A ω)).trans (hmem 3 le_rfl))
        have hω' : ω ∉ S := h.not_ge
        simp [f, g, hω, hω']
  have hi (n : ℕ) : (∫ ω, f n ω ∂μ) = μ.real (E n) := integral_indicator_one (hE n)
  have hlim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real S)) := by
    simpa only [hi, g, integral_indicator_one hS] using ht
  filter_upwards [hlim.eventually (lt_mem_nhds (show μ.real S - ε < μ.real S by linarith))]
    with n hn
  intro s hs
  have hlo : μ.real (E n) ≤ cdf μ A s n a := measureReal_mono (fun ω hω => hω s hs)
  have hhi : cdf μ A s n a ≤ μ.real S :=
    measureReal_mono (fun ω hω => (origin_le s n (A ω)).trans hω)
  change |cdf μ A s n a - μ.real S| < ε
  rw [abs_lt]
  constructor <;> linarith only [hn, hlo, hhi, he]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.uniform_slice_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_slice_pin
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.uniform_slice_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_slice_cdf
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
