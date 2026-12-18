import RiemannResearch.Analysis.PrimeAiryWindows
import RiemannResearch.Analysis.PrimeAirySlab
import RiemannResearch.Analysis.PrimeAiryCells
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory ProbabilityTheory Set Topology
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryTransfer
open RiemannResearch.Analysis.PrimeAiryCells
open RiemannResearch.Analysis.PrimeAiryWindows RiemannResearch.Analysis.PrimeAirySlab
open RiemannResearch.Analysis.PrimeAiryCut RiemannResearch.Analysis.PrimeAiryCorrection

/-!
# From one-scale inputs to simultaneous two-source scaling

Source: KPZ_Simultaneous_Scaling, pp. 1–6. Lattice inputs correspond
to LAT11.box and LAT11.two_box_upper and the fixed-scale Theorem 1.1
in the AI-generated lattice project prompted by Kołodziejek, Sorensen
and Zeng at https://github.com/EvSorensen/DL-convergence-generalized-lattice-models
(revision 73720f85). This file does not import their repository.
The interpretation for prime-phase passage requires its own inputs.
-/

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {E I : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace I] [CompactSpace I]
    [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)]

/-- At a fixed scaled window, the limiting oscillation is eventually
zero on a common sheet. Portmanteau is used only at fixed k. -/
theorem oscillation {O : ℕ → ℕ → Ω → ℝ} {D : ℕ → Ξ → ℝ}
    (ho : ∀ n k, Measurable (O n k)) (hd : ∀ k, Measurable (D k))
    (fixed : ∀ k, Tendsto (fun n => lawOf μ (ho n k)) atTop (𝓝 (lawOf ν (hd k))))
    (flat : ∀ᵐ ω ∂ν, ∀ᶠ k in atTop, D k ω = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, μ.real (O n k ⁻¹' Ici δ) < δ / 2 := by
  have he : Tendsto (fun k => ν.real (D k ⁻¹' Ici δ)) atTop (𝓝 0) := by
    refine replace_event (fun k => hd k measurableSet_Ici)
      (t := fun _ : ℕ => (∅ : Set Ξ)) (fun _ => MeasurableSet.empty) ?_ (by simp)
    filter_upwards [flat] with ω hω
    filter_upwards [hω] with k hk
    simp [hk, not_le.mpr hδ]
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))] with k hk
  have h1 : (lawOf ν (hd k) : Measure ℝ).real (Ici δ) < δ / 2 := by
    rw [show (lawOf ν (hd k) : Measure ℝ) = ν.map (D k) from rfl,
      map_measureReal_apply (hd k) measurableSet_Ici]
    exact hk
  filter_upwards [closed_cost (fixed k) isClosed_Ici h1] with n hn
  rw [← map_measureReal_apply (ho n k) measurableSet_Ici]
  exact hn

omit [IsProbabilityMeasure ν] in
/-- A strong form of the flatness input. An arbitrary nonnegative
oscillation below a multiple of the extreme-endpoint difference is
eventually zero. Use y values ±K outside all interpolation sites. -/
theorem flat_extremes {D : ℕ → Ξ → ℝ} {S : Ξ → ℝ → ℝ → ℝ}
    (K : ℝ) (h : ∀ᵐ ω ∂ν,
      (∀ᶠ x in 𝓝 (0 : ℝ), S ω x K - S ω x (-K) = S ω 0 K - S ω 0 (-K)) ∧
      (∀ k : ℕ, let x := ((k:ℝ)+1)⁻¹
                0 ≤ D k ω ∧ D k ω ≤ scale k *
                  (S ω x K - S ω x (-K) - (S ω 0 K - S ω 0 (-K))))) :
    ∀ᵐ ω ∂ν, ∀ᶠ k in atTop, D k ω = 0 := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  filter_upwards [h] with ω hω
  filter_upwards [ht.eventually hω.1] with k hk
  have hh := hω.2 k
  dsimp only at hh
  rw [hk, sub_self, mul_zero] at hh
  exact le_antisymm hh.2 hh.1

def risk (C c K : ℝ) := cost (inflate C c) c / K * Real.exp (-(c/2 * K))

theorem pick_window {C c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (minK : ℝ) :
    ∃ K : ℝ, minK ≤ K ∧ Wide C c K ∧ risk C c K ≤ δ / 2 := by
  have h1 : Tendsto (fun K : ℝ => pathCost c / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun K : ℝ => cost (inflate C c) c / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨K,hm,hk,hl,hp,hq⟩ := ((eventually_ge_atTop minK).and
    ((eventually_ge_atTop (120:ℝ)).and ((eventually_ge_atTop (32000*C/c)).and
    ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (h2.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))))))).exists
  have hk' : 0 < K := by linarith
  have t : 32000*C ≤ c*K := by linarith [(div_le_iff₀ hc).mp hl]
  refine ⟨K,hm,⟨⟨hk,t⟩,hp.le⟩,?_⟩
  have hh : Real.exp (-(c/2*K)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold risk
  refine (mul_le_of_le_one_right ?_ hh).trans hq.le
  unfold cost
  exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _))
    (by positivity)) hk'.le

/-- Input at one scale on the original probability space. The two raw
vertices give the endpoint values for linear interpolation, in either
order. No high-probability estimate for the output is assumed. -/
structure Grid (μ : Measure Ω) (C c K a r : ℝ)
    (H : Ω → C(I, ℝ)) (b O : Ω → ℝ) where
  J : ℕ
  cover : Cells μ C c K J
  vertices : ∀ ω, (∀ j < J, ∀ p, (cover.row j).need (radius K j) p →
      Nonempty (Tilt C c (radius K j) (cover.row j).t ((cover.row j).loss ω p))) →
      ∀ i : I, ∃ u v θ : ℝ,
      Nonempty (Vertex C c K a r (b ω) (O ω) u) ∧
      Nonempty (Vertex C c K a r (b ω) (O ω) v) ∧
      0 ≤ θ ∧ θ ≤ 1 ∧ H ω i = (1 - θ) * u + θ * v

omit [BorelSpace E] [CompactSpace I] [BorelSpace C(I, ℝ)] in
theorem grid_block {C c K a r δ : ℝ}
    {H : Ω → C(I, ℝ)} {b O : Ω → ℝ} {M : Ω → E}
    {P Q : ProbabilityMeasure (E × C(I, ℝ))}
    (hC : 0 ≤ C) (hc : 0 < c) (hw : Wide C c K)
    (budget : risk C c K ≤ δ / 2)
    (G : Grid μ C c K a r H b O)
    (hP : realizes μ (fun ω => (M ω, H ω)) P)
    (hQ : realizes μ (fun ω => (M ω, ContinuousMap.const I (max 0 (b ω - a)))) Q)
    (ho : Measurable O) (osmall : μ.real (O ⁻¹' Ici δ) < δ / 2) :
    Block μ a r δ P Q := by
  obtain ⟨F,hF,hsmall,clean⟩ := G.cover.strips.uniform hC hc (by linarith [hw.1.1])
  refine ⟨M,H,b,F ∪ O ⁻¹' Ici δ,hP,hQ,hF.union (ho measurableSet_Ici),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    have hs : μ.real F ≤ δ / 2 := hsmall.trans budget
    linarith
  intro ω hω i
  obtain ⟨hf,hb⟩ := not_or.mp hω
  have ht : O ω ≤ δ := (lt_of_not_ge hb).le
  obtain ⟨u,v,θ,⟨hu⟩,⟨hv⟩,h0,h1,e⟩ := G.vertices ω (G.cover.frame (clean ω hf)) i
  have pu := hu.produced hC hc hw ht
  have pv := hv.produced hC hc hw ht
  rcases le_total u v with huv | hvu
  · exact ⟨u,v,by nlinarith,by nlinarith,pu,pv⟩
  · exact ⟨v,u,by nlinarith,by nlinarith,pv,pu⟩

/-- Inputs for a fixed K. The convergence concerns only the scalar
oscillation on a single short sheet. No rate, diagonal limit or control
of the long output is part of this hypothesis. -/
structure FixedWindow (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (C c K a : ℝ) (r : ℕ → ℝ)
    (H : ℕ → ℕ → Ω → C(I, ℝ)) (b : ℕ → ℕ → Ω → ℝ) where
  O : ℕ → ℕ → Ω → ℝ
  osc : ℕ → Ξ → ℝ
  meas : ∀ n k, Measurable (O n k)
  limitMeas : ∀ k, Measurable (osc k)
  marginal : ∀ k, Tendsto (fun n => lawOf μ (meas n k)) atTop (𝓝 (lawOf ν (limitMeas k)))
  sheet : Ξ → ℝ → ℝ → ℝ
  ends : ∀ᵐ ω ∂ν,
    (∀ᶠ x in 𝓝 (0 : ℝ), sheet ω x K - sheet ω x (-K) = sheet ω 0 K - sheet ω 0 (-K)) ∧
    (∀ k : ℕ, let x := ((k : ℝ) + 1)⁻¹
              0 ≤ osc k ω ∧ osc k ω ≤ scale k *
                (sheet ω x K - sheet ω x (-K) - (sheet ω 0 K - sheet ω 0 (-K))))
  lattice : ∀ k, ∀ᶠ n in atTop, Nonempty (Grid μ C c K a (r n) (H n k) (b n k) (O n k))

omit [BorelSpace E] [CompactSpace I] [BorelSpace C(I, ℝ)] in
/-- The original cuts obligation, strengthened to all sufficiently
large fixed k. The inner threshold may depend on k. -/
theorem cuts {P : ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {Q : ℕ → ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {M : ℕ → ℕ → Ω → E} {H : ℕ → ℕ → Ω → C(I, ℝ)} {b : ℕ → ℕ → Ω → ℝ}
    {a C c minK : ℝ} {r : ℕ → ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hP : ∀ n k, realizes μ (fun ω => (M n k ω, H n k ω)) (P n))
    (hQ : ∀ n k, realizes μ (fun ω =>
      (M n k ω, ContinuousMap.const I (max 0 (b n k ω - a)))) (Q n k))
    (inputs : ∀ K ≥ minK, Nonempty (FixedWindow μ ν C c K a r H b))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, Block μ a (r n) δ (P n) (Q n k) := by
  obtain ⟨K,mk,hw,hb⟩ := pick_window (C := C) hc hd minK
  obtain ⟨W⟩ := inputs K mk
  filter_upwards [oscillation W.meas W.limitMeas W.marginal (flat_extremes K W.ends) hd] with k hk
  filter_upwards [hk,W.lattice k] with n hn hg
  obtain ⟨G⟩ := hg
  exact grid_block hC hc hw hb G (hP n k) (hQ n k) (W.meas n k) hn

variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {ρ : Measure A} {η : Measure D} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    [SecondCountableTopology E] [SecondCountableTopology C(I, ℝ)]

omit [CompactSpace I] [SecondCountableTopology C(I, ℝ)] in
/-- The clipped constant signal is a continuous function of a single
central evaluation. -/
theorem constant_signal {Z : ℕ → D → ℝ} {B : Ξ → ℝ}
    (hz : ∀ n, Measurable (Z n)) (hb : Measurable B)
    (h : Tendsto (fun n => lawOf η (hz n)) atTop (𝓝 (lawOf ν hb))) (a : ℝ) :
    Tendsto (fun n => lawOf η ((continuous_common I a).measurable.comp (hz n))) atTop
      (𝓝 (lawOf ν ((continuous_common I a).measurable.comp hb))) := by
  let f := continuous_common I a
  have e1 (n : ℕ) : lawOf η (f.measurable.comp (hz n)) =
      (lawOf η (hz n)).map f.measurable.aemeasurable :=
    Subtype.ext (Measure.map_map f.measurable (hz n)).symm
  have e2 : lawOf ν (f.measurable.comp hb) =
      (lawOf ν hb).map f.measurable.aemeasurable :=
    Subtype.ext (Measure.map_map f.measurable hb).symm
  simp_rw [e1, e2]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h f

/-- Simultaneous scaling from one-scale marginal facts and the raw
supporting weights. Neither of the previous joint-limit or localization
obligations occurs as a hypothesis.

For each k the product coordinates group the independent noises outside
and inside the short slab. The limiting probability space is a product
of the landscape and an independent unit-sheet ray. Choosing that space
does not assume the asserted asymptotic independence. -/
theorem from_one_scale
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Measure X} [IsProbabilityMeasure W] [W.WeaklyRegular]
    (R : Reference W) {L : Ξ → E} {ray : Ξ → X}
    (hl : Measurable L) (hr : Measurable ray)
    [(lawOf ν hl : Measure E).InnerRegularCompactLTTop]
    (ac : ν.map ray ≪ W) (prod : IndepFun L ray ν)
    {P : ℕ → ProbabilityMeasure (E × C(I, ℝ))}
    {M : ℕ → ℕ → A × D → E} {H : ℕ → ℕ → A × D → C(I, ℝ)}
    {b : ℕ → ℕ → D → ℝ} (hM : ∀ n k, Measurable (M n k))
    (hb : ∀ n k, Measurable (b n k))
    (hP : ∀ n k, realizes (ρ.prod η) (fun ω => (M n k ω, H n k ω)) (P n))
    (long : ∀ k, Tendsto (fun n => lawOf (ρ.prod η) (hM n k)) atTop (𝓝 (lawOf ν hl)))
    (short : ∀ k, Tendsto (fun n => lawOf η (hb n k)) atTop
      (𝓝 (lawOf ν ((R.mz k).comp hr))))
    (S : Sides (lawOf ν hl))
    (locality : ∀ k i, ∀ᶠ n in atTop, ∀ x u v,
      S.obs i (M n k (x, u)) = S.obs i (M n k (x, v)))
    {m : ℕ → ℕ} {q C c minK a : ℝ} (hq : 0 < q)
    (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    (hC : 0 ≤ C) (hc : 0 < c)
    (fixed : ∀ K ≥ minK, Nonempty (FixedWindow (ρ.prod η) ν C c K a (factor q m) H
      (fun n k ω => b n k ω.2))) :
    Tendsto P atTop (𝓝 (independent ν hl (continuous_common I a).measurable)) := by
  let z := fun n k => (continuous_common I a).measurable.comp (hb n k)
  let Q := fun n k => lawOf (ρ.prod η) ((hM n k).prodMk ((z n k).comp measurable_snd))
  refine mesoscopic_limit (μ := ρ.prod η) (Q := Q) R hl hr ac hq hm rate ?_ ?_
  · intro k
    have hi := prod.comp measurable_id ((continuous_common I a).measurable.comp (R.mz k))
    exact slab (fun n => hM n k) (fun n => z n k) hl
      ((continuous_common I a).measurable.comp ((R.mz k).comp hr)) (long k)
      (constant_signal (I := I) (fun n => hb n k) ((R.mz k).comp hr) (short k) a)
      hi S (locality k)
  · intro δ hd j
    have hQ : ∀ n k, realizes (ρ.prod η) (fun ω => (M n k ω,
        ContinuousMap.const I (max 0 (b n k ω.2 - a)))) (Q n k) :=
      fun n k => realizes_law ((hM n k).prodMk ((z n k).comp measurable_snd))
    have hh := cuts hC hc hP hQ fixed δ hd
    obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop j).and hh).exists
    exact ⟨k,hk,h.mono fun _ h' _ => h'⟩


end RiemannResearch.Analysis.PrimeAiryTransfer
