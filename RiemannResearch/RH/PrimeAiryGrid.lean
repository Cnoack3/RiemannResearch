/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.LegalTailPrimeMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Prime moments as data for a parabolic Airy grid

The deterministic part uses the signed prime moment expansion and its bounded-gap
pole excursions. The probabilistic results below work for any continuous process
with the indicated marginal conditions. For the intended Airy₂ interpretation,
see Corwin, Quastel and Remenik, https://arxiv.org/abs/1106.2717, equations (1.1)
and (1.2) for the finite-grid determinant, and Dauvergne, Ortmann and Virág,
https://arxiv.org/abs/1812.00309, Theorem 2.3 for the marginal and tails.
These probabilistic inputs are kept separate from the arithmetic statements.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.RH.Pareto.PrimePowerSchur

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- Each entry uses one finite prime sum. The origin is pinned to zero. -/
def signal (s j : ℕ) : ℝ :=
  if j = 0 then 0 else Real.log (1 + max (deficit s (testRadius s) (j-1)) 0)

def height (s j : ℕ) : ℝ := signal s j - (j : ℝ) ^ (2/3 : ℝ)

def score (s n : ℕ) (A : ℝ → ℝ) (j : ℕ) : ℝ :=
  A ((j : ℝ) / n) - ((j : ℝ) / n) ^ 2 + height s j / Real.sqrt n

def grid (s n : ℕ) (A : ℝ → ℝ) : ℝ :=
  (Finset.range (n+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (score s n A)

theorem le_grid (s n : ℕ) (A : ℝ → ℝ) {j : ℕ} (hj : j ≤ n) :
    score s n A j ≤ grid s n A :=
  Finset.le_sup' (score s n A) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem origin_le (s n : ℕ) (A : ℝ → ℝ) : A 0 ≤ grid s n A := by
  simpa [score, height, signal, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
    using le_grid s n A (Nat.zero_le n)

/-- This is exactly the finite list of barriers in the extended-kernel formula. -/
theorem grid_le_iff (s n : ℕ) (A : ℝ → ℝ) (a : ℝ) :
    grid s n A ≤ a ↔ ∀ j ≤ n,
      A ((j : ℝ) / n) ≤ a + ((j : ℝ) / n)^2 - height s j / Real.sqrt n := by
  constructor
  · intro h j hj
    have hb := (le_grid s n A hj).trans h
    rw [score] at hb
    linarith
  · intro h
    apply (Finset.sup'_le_iff _ _).mpr
    intro j hj
    rw [score]
    linarith only [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem radius {s : ℕ} (hs : 3 ≤ s) :
    0 < testRadius s ∧ testRadius s < (s : ℝ) - 1 / 2 := by
  have h : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp : 0 < (s : ℝ) ^ 2 - s := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hp, (Real.sqrt_lt hp.le (by linarith)).mpr (by nlinarith)⟩

/-- Boundary poles are allowed and their whole contribution stays bounded. -/
theorem signal_upper {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d)
    (hb : Blocks s (testRadius s) d) :
    ∃ B : ℝ, ∀ j, signal s j ≤ B := by
  obtain ⟨hp, hlt⟩ := radius hs
  have hc := (blocks_iff hs hd hp hlt).mp hb
  obtain ⟨C, hC⟩ := error_bound hs hp hlt
  let R := testRadius s
  let M := C + ∑ z ∈ poles s R, (order z : ℝ)
  refine ⟨max M 0, fun j => ?_⟩
  have hu : deficit s R (j-1) ≤ M := by
    rw [deficit_identity hs]
    apply add_le_add (abs_le.mp (hC _)).2
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz', hl⟩ := (mem_poles s R z).mp hz
    have he : dist z (s : ℂ) = R := le_antisymm hl (hc z hz')
    apply mul_le_of_le_one_right (by positivity)
    refine (Complex.re_le_norm _).trans ?_
    have hn : ‖wave s R z‖ = 1 := by
      have hR : 0 < R := hp
      rw [wave, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        ← dist_eq_norm, dist_comm, he, div_self hR.ne']
    rw [norm_pow, hn, one_pow]
  unfold signal
  split
  · exact le_max_right _ _
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_comm, add_sub_cancel_right]
    exact max_le_max hu le_rfl

/-- Convert the signed pole excursion to a linear peak, keeping its additive error. -/
private theorem log_lower {a q C : ℝ} {j : ℕ} (hq : 0 < q)
    (ha : q ^ j / 2 - C ≤ a) :
    (j : ℝ) * Real.log q - Real.log (2 + 2 * |C|) ≤ Real.log (1 + max a 0) := by
  have h : q ^ j ≤ (2 + 2 * |C|) * (1 + max a 0) := by
    nlinarith [le_abs_self C, le_max_left a (0:ℝ),
      mul_nonneg (abs_nonneg C) (le_max_right a (0:ℝ))]
  have hl := Real.log_le_log (pow_pos hq j) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hl
  linarith

/-- At each large n a near-terminal site has a positive linear size. -/
theorem signal_lower {s : ℕ} (hs : 3 ≤ s) (hb : ¬ Blocks s (testRadius s) 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∃ j ≤ n, b * n ≤ signal s j := by
  obtain ⟨hp, hlt⟩ := radius hs
  rw [blocks_iff hs (by decide : 0 < 1) hp hlt] at hb
  push Not at hb
  obtain ⟨z, hz, hin⟩ := hb
  have hn : z ≠ (s : ℂ) := by
    intro he
    have h := hz.2.2
    rw [he, Complex.natCast_re] at h
    exact h.not_ge (by exact_mod_cast (show 1 ≤ s by omega))
  let q := testRadius s / dist z (s : ℂ)
  have hq : 1 < q := (one_lt_div (dist_pos.mpr hn)).mpr hin
  have hlog := Real.log_pos hq
  obtain ⟨C,L,he⟩ := pole_excursions hs hp hlt hz hin (by decide : 0 < 1)
  refine ⟨Real.log q / 2, by positivity, ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt ((Real.log (2 + 2 * |C|) + L * Real.log q) /
    (Real.log q / 2))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop L] with n hn' hnL
  obtain ⟨j,hj,ha⟩ := he (n-L) (by omega)
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  have hjp : j ≠ 0 := by omega
  have hnj : (n : ℝ) ≤ j + (L : ℝ) := by exact_mod_cast (show n ≤ j + L by omega)
  have hnm : (M : ℝ) ≤ n := by exact_mod_cast hn'
  rw [one_mul] at ha
  have hh := log_lower (j := j) (q := q) (by linarith) ha
  have hc := (div_lt_iff₀ (by positivity : 0 < Real.log q / 2)).mp hM
  refine ⟨j, by omega, ?_⟩
  rw [signal, if_neg hjp]
  nlinarith only [hh, hc, mul_le_mul_of_nonneg_right hnj hlog.le,
    mul_le_mul_of_nonneg_right hnm hlog.le]

private theorem eventually_power (C : ℝ) {b p q : ℝ} (hb : 0 < b) (hp : p < q) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^p < b * (n : ℝ)^q := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_gt_atTop (C / b), eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  change C / b < (n : ℝ) ^ (q - p) at hn
  rw [Real.rpow_sub hn0, div_lt_div_iff₀ hb (by positivity)] at hn
  exact hn.trans_eq (mul_comm _ _)

private theorem eventually_sqrt (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C < ε * Real.sqrt n := by
  simpa only [Real.rpow_zero, mul_one, Real.sqrt_eq_rpow] using
    eventually_power C (p := 0) (q := 1/2) he (by norm_num)

private theorem ratio_mem {j n : ℕ} (hj : j ≤ n) (hn : 0 < n) :
    (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast hj)⟩

/-- All bounded signals localize to the pinned site on the macroscopic scale. -/
theorem grid_pinned {s : ℕ} (h : ∃ B : ℝ, ∀ j, signal s j ≤ B)
    {A : ℝ → ℝ} (hA : Continuous A) :
    Tendsto (fun n => grid s n A) atTop (𝓝 (A 0)) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hA.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := 0))
    (ε / 3) (by positivity)
  have hf := eventually_power (A x - A 0) (p := 1/2) (q := 2/3)
    (show 0 < δ ^ (2/3 : ℝ) by positivity) (by norm_num)
  filter_upwards [hf, eventually_sqrt B (show 0 < ε/3 by positivity),
    eventually_gt_atTop 0] with n hn hε hn0
  have hsn : 0 < Real.sqrt n := by positivity
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (origin_le s n A))]
  suffices hle : grid s n A ≤ A 0 + 2 * (ε/3) by linarith
  apply (Finset.sup'_le_iff _ _).mpr
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hm := ratio_mem hj' hn0
  have hbudget : signal s j ≤ ε/3 * Real.sqrt n := (hB j).trans hε.le
  rw [score, height, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hsn]
  rcases lt_or_ge ((j : ℝ)/n) δ with hl|hl
  · have ht := hδ (x := (j : ℝ)/n) (by simpa [Real.dist_eq, abs_of_nonneg hm.1] using hl)
    rw [Real.dist_eq] at ht
    have ha := (abs_lt.mp ht).2
    refine (sub_le_self _ (by positivity : 0 ≤ (j : ℝ) ^ (2/3 : ℝ))).trans (hbudget.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hsn.le
    linarith [sq_nonneg ((j : ℝ)/n)]
  · have hjd : δ * n ≤ (j : ℝ) := (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp hl
    have hpow := Real.rpow_le_rpow (by positivity) hjd (by norm_num : (0 : ℝ) ≤ 2/3)
    rw [Real.mul_rpow hd.le (by positivity)] at hpow
    rw [← Real.sqrt_eq_rpow] at hn
    have hax : A ((j : ℝ)/n) ≤ A x := hx hm
    have hk : A ((j : ℝ)/n) - ((j : ℝ)/n)^2 ≤ A x := (sub_le_self _ (sq_nonneg _)).trans hax
    nlinarith only [hbudget, hn, hpow, mul_le_mul_of_nonneg_right hk hsn.le,
      mul_pos he hsn]

/-- The failure branch gives an explicit barrier of order minus square root n.
There is no regularity, probability or independence assumption on A. -/
theorem bad_site {s : ℕ} (hs : 3 ≤ s) (hb : ¬ Blocks s (testRadius s) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ j ≤ n, ∀ A : ℝ → ℝ,
      A ((j : ℝ)/n) + c * Real.sqrt n ≤ grid s n A := by
  obtain ⟨b,hb',hh⟩ := signal_lower hs hb
  refine ⟨b/4, by positivity, ?_⟩
  have h₁ := eventually_power 1 (p := 2/3) (q := 1) (show 0 < b/2 by positivity) (by norm_num)
  have h₂ := eventually_power 1 (p := 1/2) (q := 1) (show 0 < b/4 by positivity) (by norm_num)
  filter_upwards [hh,h₁,h₂,eventually_gt_atTop 0] with n hn h1 h2 h0
  obtain ⟨j,hj,hb⟩ := hn
  refine ⟨j,hj,fun A => le_trans ?_ (le_grid s n A hj)⟩
  rw [one_mul, Real.rpow_one] at h1
  rw [one_mul, Real.rpow_one, ← Real.sqrt_eq_rpow] at h2
  have hp : 0 < Real.sqrt n := by positivity
  have hm := ratio_mem hj h0
  have hx : ((j : ℝ)/n)^2 ≤ 1 := by nlinarith [hm.1,hm.2]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hj)
    (by norm_num : (0 : ℝ) ≤ 2/3)
  have ha : 1 + b/4 * Real.sqrt n ≤ height s j / Real.sqrt n := by
    rw [le_div_iff₀ hp, add_mul, one_mul, mul_assoc, ← sq, Real.sq_sqrt (by positivity), height]
    linarith only [hb, hpow, h1, h2]
  rw [score]
  linarith only [ha, hx]

theorem grid_escapes {s : ℕ} (hs : 3 ≤ s) (hb : ¬ Blocks s (testRadius s) 1)
    {A : ℝ → ℝ} (hA : Continuous A) :
    Tendsto (fun n => grid s n A) atTop atTop := by
  obtain ⟨c,hc,hh⟩ := bad_site hs hb
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hA.continuousOn
  apply tendsto_atTop.2
  intro M
  filter_upwards [hh,eventually_sqrt (M - A x) hc,eventually_gt_atTop 0] with n hn hm h0
  obtain ⟨j,hj,ha⟩ := hn
  have hax : A x ≤ A ((j : ℝ)/n) := hx (ratio_mem hj h0)
  linarith only [hm, ha A, hax]

/-- For one continuous path, arbitrarily large centers suffice. The order of
quantifiers is essential. -/
theorem path_iff_RH {A : ℝ → ℝ} (hA : Continuous A) :
    (∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ Tendsto (fun n => grid s n A) atTop (𝓝 (A 0))) ↔
      RiemannHypothesis := by
  rw [← productSq_eq_one_iff_rh, ← Volterra.NymanRange.capacity_eq_product,
    saturation_iff_blocks]
  constructor
  · intro h M
    obtain ⟨s,hm,hs,hp⟩ := h M
    refine ⟨s,hm,hs,1,by decide,?_⟩
    by_contra hb
    obtain ⟨n,hn,hn'⟩ := (((grid_escapes hs hb hA).eventually_gt_atTop (A 0 + 1)).and
      (hp.eventually (gt_mem_nhds (by linarith : A 0 < A 0 + 1)))).exists
    exact (not_lt.mpr hn.le) hn'
  · intro h M
    obtain ⟨s,hm,hs,d,hd,hb⟩ := h M
    exact ⟨s,hm,hs,grid_pinned (signal_upper hs hd hb) hA⟩

section Random

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (A : Ω → ℝ → ℝ)

/-- The probability of remaining below the complete list of prime barriers. -/
def cdf (s n : ℕ) (a : ℝ) : ℝ := μ.real {ω | grid s n (A ω) ≤ a}

private theorem measurable_grid_event (hm : ∀ x, Measurable (fun ω => A ω x))
    (s n : ℕ) (a : ℝ) : MeasurableSet {ω | grid s n (A ω) ≤ a} := by
  simp only [grid_le_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (hm _) measurable_const

private theorem event_limit (E : ℕ → Set Ω) (S : Set Ω)
    (he : ∀ n, MeasurableSet (E n)) (hs : MeasurableSet S)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ E n ↔ ω ∈ S) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real S)) := by
  let f := fun n => (E n).indicator (1 : Ω → ℝ)
  let g := S.indicator (1 : Ω → ℝ)
  have ht : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (measurable_one.indicator (he n) : Measurable (f n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all μ fun ω => by
        by_cases hw : ω ∈ E n <;> simp [f, hw]
    · filter_upwards [h] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      by_cases hω : ω ∈ S <;> simp [f, g, hn, hω]
  have hi (n : ℕ) : (∫ ω, f n ω ∂μ) = μ.real (E n) := integral_indicator_one (he n)
  simpa only [hi, g, integral_indicator_one hs] using ht

/-- Any continuous process, at any continuity point of its origin law. -/
theorem cdf_pinned (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) {a : ℝ} (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ a)
    {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) (hb : Blocks s (testRadius s) d) :
    Tendsto (fun n => cdf μ A s n a) atTop (𝓝 (μ.real {ω | A ω 0 ≤ a})) := by
  refine event_limit μ (fun n => {ω | grid s n (A ω) ≤ a}) _
    (fun n => measurable_grid_event A hm s n a) (measurableSet_le (hm 0) measurable_const) ?_
  filter_upwards [ha,hc] with ω hw hn
  have ht := grid_pinned (signal_upper hs hd hb) hw
  rcases lt_or_gt_of_ne hn with h|h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with n h'
    exact iff_of_true (le_of_lt h') h.le
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with n h'
    exact iff_of_false (not_le.mpr h') (not_le.mpr h)

theorem cdf_escapes (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (a : ℝ)
    {s : ℕ} (hs : 3 ≤ s) (hb : ¬ Blocks s (testRadius s) 1) :
    Tendsto (fun n => cdf μ A s n a) atTop (𝓝 0) := by
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ {ω | grid s n (A ω) ≤ a} ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [ha] with ω hw
    filter_upwards [(grid_escapes hs hb hw).eventually_gt_atTop a] with n hn
    exact iff_of_false (not_le.mpr hn) (notMem_empty _)
  simpa only [measureReal_empty, cdf] using event_limit μ
    (fun n => {ω | grid s n (A ω) ≤ a}) ∅
    (fun n => measurable_grid_event A hm s n a) MeasurableSet.empty hh

/-- Only an atom-free threshold of positive mass is needed. -/
theorem cdf_iff_saturation (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) {a : ℝ} (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ a)
    (hp : 0 < μ.real {ω | A ω 0 ≤ a}) :
    (∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ n in atTop, δ ≤ cdf μ A s n a) ↔
      (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  rw [saturation_iff_blocks]
  constructor
  · intro h M
    obtain ⟨s,hM,hs,δ,hδ,hh⟩ := h M
    refine ⟨s,hM,hs,1,by decide,?_⟩
    by_contra hb
    exact hh ((cdf_escapes μ A hm ha a hs hb).eventually (gt_mem_nhds hδ) |>.mono
      fun _ ht => not_le.mpr ht)
  · intro h M
    obtain ⟨s,hM,hs,d,hd,hb⟩ := h M
    obtain ⟨δ,hδ,hlt⟩ := exists_between hp
    exact ⟨s,hM,hs,δ,hδ,((cdf_pinned μ A hm ha hc hs hd hb).eventually
      (lt_mem_nhds hlt)).frequently.mono fun _ ht => le_of_lt ht⟩

/-- The only tail input for the area-scale test. The bound need only hold
on [0,1] for sufficiently large arguments. -/
def CubicLeft : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ H : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ≥ H,
    μ.real {ω | A ω x ≤ -u} ≤ Real.exp (-(b * u^3))

/-- A single deterministic site pays the whole cubic left-tail cost. -/
theorem cdf_cubic (ht : CubicLeft μ A) {s : ℕ} (hs : 3 ≤ s)
    (hb : ¬ Blocks s (testRadius s) 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
       cdf μ A s n 0 ≤ Real.exp (-(b * (Real.sqrt n)^3)) := by
  obtain ⟨b,hb',H,hH⟩ := ht
  obtain ⟨c,hc,hh⟩ := bad_site hs hb
  refine ⟨b*c^3,by positivity,?_⟩
  filter_upwards [hh,eventually_sqrt H hc,eventually_gt_atTop 0] with n hn h hn0
  obtain ⟨j,hj,ha⟩ := hn
  have hu := hH _ (ratio_mem hj hn0) _ h.le
  rw [mul_pow, ← mul_assoc] at hu
  refine le_trans (measureReal_mono ?_) hu
  intro ω hw
  change grid s n (A ω) ≤ 0 at hw
  change A ω ((j : ℝ) / n) ≤ -(c * Real.sqrt n)
  linarith only [ha (A ω), hw]

/-- A lower bound avoiding log zero. Each center must pass for every exponent. -/
def SmallCost (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
    Real.exp (-(ε * (Real.sqrt n)^3)) < cdf μ A s n 0

theorem smallCost_iff_blocks (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) (ht : CubicLeft μ A)
    {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) :
    SmallCost μ A s ↔ Blocks s (testRadius s) d := by
  constructor
  · intro h
    obtain ⟨hr,hu⟩ := radius hs
    rw [blocks_iff hs hd hr hu, ← blocks_iff hs (by decide : 0 < 1) hr hu]
    by_contra hb
    obtain ⟨b,hb',hh⟩ := cdf_cubic μ A ht hs hb
    exact (h b hb') (hh.mono fun _ hx => not_lt.mpr hx)
  · intro h ε he
    have hn := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hpow := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hn
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(ε * (Real.sqrt n)^3))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hpow.const_mul_atTop he))
    obtain ⟨δ,hδ,hlt⟩ := exists_between hp
    apply Eventually.frequently
    filter_upwards [hlim.eventually (gt_mem_nhds hδ),
      (cdf_pinned μ A hm ha hc hs hd h).eventually (lt_mem_nhds hlt)] with n hn hn'
    exact lt_trans (show Real.exp (-(ε * (Real.sqrt n)^3)) < δ from hn) hn'

theorem smallCost_iff_RH (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) (ht : CubicLeft μ A) :
    (∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ SmallCost μ A s) ↔ RiemannHypothesis := by
  rw [← productSq_eq_one_iff_rh, ← Volterra.NymanRange.capacity_eq_product,
    saturation_iff_blocks]
  constructor
  · intro h M
    obtain ⟨s,hM,hs,hb⟩ := h M
    exact ⟨s,hM,hs,1,by decide,
      (smallCost_iff_blocks μ A hm ha hc hp ht hs (by decide : 0 < 1)).mp hb⟩
  · intro h M
    obtain ⟨s,hM,hs,d,hd,hb⟩ := h M
    exact ⟨s,hM,hs,(smallCost_iff_blocks μ A hm ha hc hp ht hs hd).mpr hb⟩

/-- Deterministic prime barrier height, including the origin. -/
def barrier (s n : ℕ) : ℝ :=
  (Finset.range (n+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j => height s j / Real.sqrt n)

/-- The largest of 1 and the finitely many pole moduli. -/
def ratios (s : ℕ) : Finset ℝ :=
  insert 1 ((poles s (testRadius s)).image (fun z => testRadius s / dist z (s : ℂ)))

private theorem one_mem_ratios (s : ℕ) : (1:ℝ) ∈ ratios s := by simp [ratios]

def growth (s : ℕ) : ℝ := (ratios s).max' ⟨1, one_mem_ratios s⟩

theorem growth_ge_one (s : ℕ) : 1 ≤ growth s := Finset.le_max' _ _ (one_mem_ratios s)

private theorem linear_upper {s : ℕ} (hs : 3 ≤ s) :
    ∃ C : ℝ, ∀ j : ℕ, signal s j ≤ C + j * Real.log (growth s) := by
  obtain ⟨hp,hlt⟩ := radius hs
  obtain ⟨C,hC⟩ := error_bound hs hp hlt
  let R := testRadius s
  let q := growth s
  have hq : 1 ≤ q := growth_ge_one s
  have hqp : 0 < q := by linarith
  let P := poles s R
  let M := |C| + ∑ z ∈ P, (order z : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨Real.log (1 + M), fun j => ?_⟩
  by_cases hj : j = 0
  · simp only [hj, signal, if_true, Nat.cast_zero, zero_mul, add_zero]
    exact Real.log_nonneg (by linarith)
  have hy : 1 ≤ q ^ j := one_le_pow₀ hq
  have hu : deficit s R (j-1) ≤ M * q ^ j := by
    rw [deficit_identity hs]
    unfold M
    rw [add_mul, Finset.sum_mul]
    apply add_le_add
    · exact ((abs_le.mp (hC _)).2.trans (le_abs_self C)).trans
        (le_mul_of_one_le_right (abs_nonneg C) hy)
    · apply Finset.sum_le_sum
      intro z hz
      have hn : ‖wave s R z‖ ≤ q := by
        have hR : 0 < R := hp
        rw [wave, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          ← dist_eq_norm, dist_comm]
        exact Finset.le_max' (ratios s) _ (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image_of_mem (fun z => R / dist z (s : ℂ)) hz)))
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_pow, Nat.sub_add_cancel (by omega : 1 ≤ j)]
      exact pow_le_pow_left₀ (norm_nonneg _) hn _
  have hmax := max_le hu (mul_nonneg hM (pow_nonneg hqp.le j))
  have he : 1 + max (deficit s R (j-1)) 0 ≤ (1 + M) * q ^ j := by
    rw [add_mul, one_mul]
    exact add_le_add hy hmax
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  rw [signal, if_neg hj]
  exact hh

private theorem linear_lower {s : ℕ} (hs : 3 ≤ s) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ j ≤ n,
      (n : ℝ) * Real.log (growth s) - C ≤ signal s j := by
  obtain ⟨hp,hlt⟩ := radius hs
  have hq : growth s ∈ ratios s := Finset.max'_mem _ _
  unfold ratios at hq
  rcases Finset.mem_insert.mp hq with h|h
  · exact ⟨0, Eventually.of_forall fun n => ⟨0, Nat.zero_le _, by simp [h, signal]⟩⟩
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
  have hzero := ((mem_poles _ _ _).mp hz).1
  rcases (growth_ge_one s).eq_or_lt with eq|gt
  · exact ⟨0, Eventually.of_forall fun n => ⟨0, Nat.zero_le _, by simp [← eq, signal]⟩⟩
  have hdist : 0 < dist z (s : ℂ) := by
    apply dist_pos.mpr
    intro heq
    have hh := hzero.2.2
    rw [heq,Complex.natCast_re] at hh
    exact hh.not_ge (by exact_mod_cast (show 1 ≤ s by omega))
  have hin : dist z (s : ℂ) < testRadius s := (one_lt_div hdist).mp (he.symm ▸ gt)
  obtain ⟨C,L,hh⟩ := pole_excursions hs hp hlt hzero hin (by decide : 0 < 1)
  refine ⟨Real.log (2 + 2 * |C|) + L * Real.log (growth s), ?_⟩
  filter_upwards [eventually_gt_atTop L] with n hn
  obtain ⟨j,hj,hu⟩ := hh (n-L) (by omega)
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
  rw [one_mul, he] at hu
  have hlog := log_lower (zero_lt_one.trans gt) hu
  have hnj : (n : ℝ) ≤ j + (L : ℝ) := by exact_mod_cast (show n ≤ j + L by omega)
  refine ⟨j,by omega,?_⟩
  rw [signal, if_neg (show j ≠ 0 by omega)]
  linarith only [hlog, mul_le_mul_of_nonneg_right hnj (Real.log_pos gt).le]


/-- Arbitrarily long consecutive stretches of orders with a small positive
prime deficit. The tolerance is per order, without any additive constant.
Source: The Critical Line, height deficit chapter, prime-only run test. -/
def MomentRuns (s : ℕ) (b : ℝ) : Prop :=
  ∀ L : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ j : ℕ, k ≤ j → j ≤ k + L →
    signal s j ≤ (j : ℝ) * b

theorem runs_of_log_growth_lt {s : ℕ} (hs : 3 ≤ s) {b : ℝ}
    (hb : Real.log (growth s) < b) : MomentRuns s b := by
  obtain ⟨B,hB⟩ := linear_upper hs
  obtain ⟨M,hM⟩ := exists_nat_gt (B / (b - Real.log (growth s)))
  intro L
  refine ⟨M+1,by omega,?_⟩
  intro j hj _
  have h := (div_lt_iff₀ (sub_pos.mpr hb)).mp
    (hM.trans_le (Nat.cast_le.mpr (show M ≤ j by omega)))
  linarith only [h,hB j]

/-- Even a single long run for each requested length bounds the spectral
rate. The bounded distance of a witness from the last order follows from
the two linear estimates, with no uniformity in the center required. -/
theorem log_growth_le_of_runs {s : ℕ} (hs : 3 ≤ s) {b : ℝ} (hb : 0 ≤ b)
    (hr : MomentRuns s b) : Real.log (growth s) ≤ b := by
  by_contra! h
  obtain ⟨B,hB⟩ := linear_upper hs
  obtain ⟨C,hC⟩ := linear_lower hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨M,hM⟩ := exists_nat_gt ((|B|+|C|) / (Real.log (growth s) - b))
  let L := N + M
  obtain ⟨k,_,hk⟩ := hr L
  obtain ⟨j,hj,hlo⟩ := hN (k+L) (by unfold L; omega)
  have hl := (div_lt_iff₀ (sub_pos.mpr h)).mp
    (hM.trans_le (Nat.cast_le.mpr (show M ≤ L by unfold L; omega)))
  push_cast at hlo
  by_cases hjk : k ≤ j
  · have hu := (hk j hjk hj).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hb)
    push_cast at hu
    linarith only [hlo,hu,hl,abs_nonneg B,le_abs_self C,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr h.le)]
  · have hj' : (j : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
    linarith only [hlo,hl,hB j,le_abs_self B,le_abs_self C,
      mul_le_mul_of_nonneg_right hj' (hb.trans h.le),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hb]

#print axioms log_growth_le_of_runs

/-- The exact deterministic speed depends only on the largest pole modulus.
No hypothesis on an Airy model or on the zeros is used here. -/
theorem barrier_rate {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ => barrier s n / Real.sqrt n) atTop
      (𝓝 (Real.log (growth s))) := by
  obtain ⟨B,hB⟩ := linear_upper hs
  obtain ⟨C,hC⟩ := linear_lower hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have u := eventually_power B (p := 0) (q := 1) hε (by norm_num)
  have hε' : 0 < ε/2 := by positivity
  have v := eventually_power C (p := 0) (q := 1) hε' (by norm_num)
  have w := eventually_power 1 (p := 2/3) (q := 1) hε' (by norm_num)
  filter_upwards [hC,u,v,w,eventually_gt_atTop 0] with n hn hu hv hw hn0
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at hu hv hw
  have hp : 0 < Real.sqrt n := by positivity
  obtain ⟨j,hj,hlo⟩ := hn
  have hl : height s j / Real.sqrt n ≤ barrier s n :=
    Finset.le_sup' (fun i => height s i / Real.sqrt n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun i => height s i / Real.sqrt n)
  have hk' : (k : ℝ) ≤ n :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  change barrier s n = height s k / Real.sqrt n at he
  have heq (i : ℕ) : height s i / Real.sqrt n / Real.sqrt n = height s i / n := by
    calc
      _ = height s i / (Real.sqrt n)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hl hp.le)
    rw [heq, lt_div_iff₀ (by positivity : 0 < (n : ℝ)), height]
    have hj' := Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hj)
      (by norm_num : (0 : ℝ) ≤ 2/3)
    linarith only [hlo,hv,hw,hj']
  · rw [he, heq, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : 0 < (n : ℝ)), height]
    have hq := Real.log_nonneg (growth_ge_one s)
    linarith only [hB k, mul_le_mul_of_nonneg_right hk' hq, hu,
      show 0 ≤ (k : ℝ) ^ (2/3 : ℝ) by positivity]

/-- A short extra landscape interval turns a one-point lower bound into a
grid lower bound. The composition input is the reverse triangle inequality
(100) of Dauvergne, Ortmann and Virág, https://arxiv.org/abs/1812.00309.
All error terms are retained. The second-interval costs need no independence. -/
theorem composition_lower (s n : ℕ) (B : Ω → ℕ → ℝ) (Z : Ω → ℝ) (r : ℝ)
    (comp : ∀ ω, ∀ j ≤ n, A ω ((j : ℝ) / n) - ((j : ℝ) / n) ^ 2 + B ω j ≤ Z ω) :
    μ.real {ω | Z ω ≤ -(barrier s n + r)} -
      (∑ j ∈ Finset.range (n+1), μ.real {ω | B ω j ≤ -r}) ≤ cdf μ A s n 0 := by
  let E := {ω | grid s n (A ω) ≤ 0}
  let F := fun j => {ω | B ω j ≤ -r}
  let I := Finset.range (n+1)
  have sub : {ω | Z ω ≤ -(barrier s n + r)} ⊆ E ∪ ⋃ j ∈ I, F j := by
    intro ω hω
    change Z ω ≤ -(barrier s n + r) at hω
    by_cases he : ω ∈ ⋃ j ∈ I, F j
    · exact Or.inr he
    left
    apply (grid_le_iff s n (A ω) 0).mpr
    intro j hj
    have hji : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hh : height s j / Real.sqrt n ≤ barrier s n :=
      Finset.le_sup' (fun i => height s i / Real.sqrt n) hji
    have hf : -r < B ω j := by
      by_contra! h
      exact he (mem_iUnion₂.mpr ⟨j,hji,h⟩)
    linarith only [comp ω j hj, hω, hh, hf]
  apply sub_le_iff_le_add.mpr
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le I F)))

/-- Finite-n estimate for the model CDF F given the three marginal laws.
The Airy inputs are isolated in the composition and marginal hypotheses. -/
theorem cdf_sandwich {s n : ℕ} (hn : 0 < n) (F : ℝ → ℝ) (mono : Monotone F)
    (B : Ω → ℕ → ℝ) (Z : Ω → ℝ) (r τ : ℝ) (hτ : 0 < τ)
    (comp : ∀ ω, ∀ j ≤ n, A ω ((j : ℝ) / n) - ((j : ℝ) / n) ^ 2 + B ω j ≤ Z ω)
    (first : ∀ j ≤ n, ∀ a, μ.real {ω | A ω ((j : ℝ) / n) ≤ a} = F a)
    (last : ∀ j ≤ n, ∀ a, μ.real {ω | B ω j ≤ a} =
      F ((a + ((j : ℝ) / n) ^ 2 / τ) / τ ^ (1/3 : ℝ)))
    (whole : ∀ a, μ.real {ω | Z ω ≤ a} = F (a / (1+τ) ^ (1/3 : ℝ))) :
    F (-(barrier s n + r) / (1+τ) ^ (1/3 : ℝ)) -
      (n+1 : ℝ) * F ((-r + 1 / τ) / τ ^ (1/3 : ℝ)) ≤ cdf μ A s n 0 ∧
    cdf μ A s n 0 ≤ F (1 - barrier s n) := by
  have hx (j : ℕ) (hj : j ≤ n) : ((j : ℝ) / n) ^ 2 ≤ 1 := by
    have h := ratio_mem hj hn
    nlinarith [h.1,h.2]
  constructor
  · have h := composition_lower μ A s n B Z r comp
    rw [whole] at h
    refine le_trans (sub_le_sub_left ?_ _) h
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), F ((-r + 1 / τ) / τ ^ (1/3 : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [last j hji]
        exact mono (div_le_div_of_nonneg_right
          (add_le_add le_rfl (div_le_div_of_nonneg_right (hx j hji) hτ.le)) (by positivity))
      _ = _ := by simp
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => height s j / Real.sqrt n)
    have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← first j hji, barrier, he]
    refine measureReal_mono ?_
    intro ω hω
    have hu := (grid_le_iff s n (A ω) 0).mp hω j hji
    change A ω ((j : ℝ) / n) ≤ 1 - height s j / Real.sqrt n
    linarith only [hx j hji,hu]

/-- A fixed zero in the right half gives a uniform obstruction on the scale
s times the logarithm of the largest pole modulus. -/
theorem scaled_growth_pos {z : ℂ} (hz : IsNontrivialZero z) (hz' : 0 < 2 * z.re - 1) :
    ∀ᶠ s : ℕ in atTop, (2 * z.re - 1) / 4 ≤ (s : ℝ) * Real.log (growth s) := by
  let a := 2 * z.re - 1
  have ha : 0 < a := hz'
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * ‖z‖ ^ 2 / a)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop M] with s hs hMs
  have h3 : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hsp : 0 < (s : ℝ) := by linarith
  have large := (div_lt_iff₀ ha).mp (hM.trans_le (Nat.cast_le.mpr hMs))
  let R := testRadius s
  let d := dist z (s : ℂ)
  have hr : 0 < R := (radius hs).1
  have hd : 0 < d := by
    apply dist_pos.mpr
    intro he
    have h := hz.2.2
    rw [he,Complex.natCast_re] at h
    linarith
  have hR : R ^ 2 = (s : ℝ) ^ 2 - s := Real.sq_sqrt (by nlinarith)
  have hid : R ^ 2 - d ^ 2 = (s : ℝ) * a - ‖z‖ ^ 2 := by
    rw [hR]
    unfold d a
    rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.natCast_re,Complex.natCast_im,sub_zero]
    ring
  have hlt : d < R := by nlinarith only [large,hid,hr,hd,sq_nonneg ‖z‖]
  have hq : R / d ≤ growth s := by
    have hm : z ∈ poles s (testRadius s) := (mem_poles _ _ _).mpr ⟨hz,hlt.le⟩
    exact Finset.le_max' (ratios s) _ (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image_of_mem (fun z => R / dist z (s : ℂ)) hm)))
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (d / R) ^ 2)
  rw [Real.log_pow, Real.log_div hd.ne' hr.ne', div_pow] at hlog
  have hl := Real.log_le_log (by positivity) hq
  rw [Real.log_div hr.ne' hd.ne'] at hl
  have hdiv : d ^ 2 / R ^ 2 ≤ 1 - a / (2 * s) := by
    rw [div_le_iff₀ (by positivity : 0 < R ^ 2), sub_mul, one_mul, div_mul_eq_mul_div,
      le_sub_comm, div_le_iff₀ (by positivity : 0 < 2 * (s : ℝ))]
    rw [hid,hR]
    nlinarith only [mul_le_mul_of_nonneg_left large.le hsp.le,mul_pos ha hsp]
  norm_num at hlog
  have hbound : a / (2 * s) ≤ 2 * Real.log (growth s) := by linarith only [hdiv,hl,hlog]
  have hf := (div_le_iff₀ (by positivity : 0 < 2 * (s : ℝ))).mp hbound
  change a / 4 ≤ _
  linarith only [hf]

/-- The center may now depend on the desired cost tolerance. -/
def ScaledCost : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ᶠ n : ℕ in atTop,
    Real.exp (-((ε / (s : ℝ) ^ 3) * (Real.sqrt n) ^ 3)) < cdf μ A s n 0

/-- No continuity or origin-law assumption in the sufficient direction. -/
theorem rh_of_scaledCost (ht : CubicLeft μ A) (hc : ScaledCost μ A) :
    RiemannHypothesis := by
  obtain ⟨b,hb,H,hH⟩ := ht
  rw [← productSq_eq_one_iff_rh, ← Volterra.NymanRange.capacity_eq_product,
    saturation_iff_blocks]
  intro M
  by_contra h
  have hs₀ : 3 ≤ M+3 := by omega
  have hfail : ¬ Blocks (M+3) (testRadius (M+3)) 1 :=
    fun hh => h ⟨M+3,by omega,hs₀,1,by decide,hh⟩
  obtain ⟨hr,hu⟩ := radius hs₀
  rw [blocks_iff hs₀ (by decide : 0 < 1) hr hu] at hfail
  push Not at hfail
  obtain ⟨z,hz,hin⟩ := hfail
  have hpos := (disk_iff_loss hs₀ hz).mp hin
  have hz' : 0 < 2 * z.re - 1 := by
    by_contra! he
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg he (sq_nonneg ‖z‖)))
      (lt_trans (by positivity) hpos)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (scaled_growth_pos hz hz')
  let a := (2 * z.re - 1) / 16
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨s,hsS,hs,hf⟩ := hc (b * a ^ 3) (by positivity) S
  have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let c := a / s
  have hcp : 0 < c := by unfold c; positivity
  have hcg : 2 * c < Real.log (growth s) := by
    unfold c a
    rw [← mul_div_assoc, div_lt_iff₀ hsp]
    linarith only [hS s hsS,hz']
  have hrate := (barrier_rate hs).eventually (lt_mem_nhds hcg)
  obtain ⟨n,hn,hh,h₁,h₂,h₃⟩ := (hf.and_eventually
    (hrate.and ((eventually_sqrt 1 hcp).and
      ((eventually_sqrt H hcp).and (eventually_gt_atTop 0))))).exists
  change 2 * c < barrier s n / Real.sqrt n at hh
  have hm := (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hh
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n+1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => height s j / Real.sqrt n)
  change barrier s n = height s j / Real.sqrt n at he
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hx := ratio_mem hj' h₃
  have hx' : ((j : ℝ) / n) ^ 2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have hp := hH _ hx _ h₂.le
  have hsub : cdf μ A s n 0 ≤ μ.real {ω | A ω ((j : ℝ) / n) ≤ -(c * Real.sqrt n)} := by
    refine measureReal_mono ?_
    intro ω hw
    have hw' := (grid_le_iff s n (A ω) 0).mp hw j hj'
    change A ω ((j : ℝ) / n) ≤ -(c * Real.sqrt n)
    linarith only [he,hw',hx',hm,h₁]
  have heq : b * (c * Real.sqrt n) ^ 3 = b * a ^ 3 / (s : ℝ) ^ 3 * (Real.sqrt n) ^ 3 := by
    unfold c
    rw [mul_pow,div_pow]
    ring
  rw [heq] at hp
  exact (not_lt.mpr (hsub.trans hp)) hn

theorem scaledCost_iff_RH (hm : ∀ x, Measurable (fun ω => A ω x))
    (ha : ∀ᵐ ω ∂μ, Continuous (A ω)) (hc : ∀ᵐ ω ∂μ, A ω 0 ≠ 0)
    (hp : 0 < μ.real {ω | A ω 0 ≤ 0}) (ht : CubicLeft μ A) :
    ScaledCost μ A ↔ RiemannHypothesis := by
  refine ⟨rh_of_scaledCost μ A ht,?_⟩
  intro h ε he M
  obtain ⟨s,hsM,hs,hs'⟩ := (smallCost_iff_RH μ A hm ha hc hp ht).mpr h M
  have hsp : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨s,hsM,hs,hs' (ε / (s : ℝ) ^ 3) (by positivity)⟩

end Random

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaled_growth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_growth_pos
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.rh_of_scaledCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_scaledCost
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaledCost_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledCost_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.barrier_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms barrier_rate
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.composition_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms composition_lower
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_sandwich
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.path_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms path_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_pinned
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_escapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_escapes
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_iff_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_iff_saturation
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cdf_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_cubic
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.smallCost_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallCost_iff_RH

end RiemannResearch.RH.Burnol.PrimeAiryGrid
