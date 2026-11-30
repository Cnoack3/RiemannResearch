/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualStopLossCharacter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the microscopic stop-loss profile

A finite set of left strikes gives a common height on a compact interval.
The off-line fraction is an explicit input. For the peer-reviewed
specialization it comes from Pratt–Robles–Zaharescu–Zeindler, §8,
doi:10.1007/s40687-019-0199-8. Conrey's §5 shifted moment
(doi:10.1515/crll.1989.399.1) underlies the repository's named fixed-strike
hypothesis. Baluyot, thesis Theorem 1.2.1, gives the separate density input
at each strictly subcritical slope.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Eventual upper bound with the height allowed to depend on the strike. -/
def EventualStrikeBound (G : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, microscopicExcess T v ≤ G v + ε

theorem ConreyStopLossHypothesis.strikeBound (h : ConreyStopLossHypothesis) :
    EventualStrikeBound conreyStopLossProfile :=
  fun v hv _ hε => h v hv _ (lt_add_of_pos_right _ hε)

/-- Left endpoints may be nonuniform. Only their one-sided oscillation enters. -/
theorem eventual_stopLoss_finite_mesh {G : ℝ → ℝ} (hG : EventualStrikeBound G)
    {R Δ ω ε : ℝ} (hε : 0 < ε) (J : Finset ℝ) (hJ : ∀ v ∈ J, 0 ≤ v)
    (hcover : ∀ x ∈ Icc 0 R, ∃ v ∈ J, v ≤ x ∧ x - v ≤ Δ)
    (hosc : ∀ v ∈ J, ∀ x ∈ Icc 0 R, v ≤ x → x - v ≤ Δ → G v ≤ G x + ω) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc 0 R, microscopicExcess T x ≤ G x + (ε + ω) := by
  have hg : ∀ᶠ T : ℝ in atTop, ∀ v ∈ J, microscopicExcess T v ≤ G v + ε :=
    (Filter.eventually_all_finset J).mpr fun v hv => hG v (hJ v hv) ε hε
  filter_upwards [hg] with T hT
  intro x hx
  obtain ⟨v, hv, hvx, hd⟩ := hcover x hx
  linarith only [microscopicExcess_antitone T hvx, hT v hv, hosc v hv x hx hvx hd]

/-- Generate a mesh and take both its error and the finite-strike slack to zero. -/
theorem eventual_stopLoss_compact {G : ℝ → ℝ} (hG : EventualStrikeBound G) {R : ℝ}
    (hmod : ∀ e : ℝ, 0 < e → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ v ∈ Icc 0 R, ∀ x ∈ Icc 0 R, v ≤ x → x - v ≤ Δ → G v ≤ G x + e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc 0 R, microscopicExcess T x ≤ G x + ε := by
  classical
  obtain ⟨Δ, hΔ, hosc⟩ := hmod (ε / 2) (half_pos hε)
  let J := (Finset.range (⌊R / Δ⌋₊ + 1)).image (fun n : ℕ => (n : ℝ) * Δ)
  have hJ (v : ℝ) (hv : v ∈ J) : 0 ≤ v := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hv
    positivity
  have hc (x : ℝ) (hx : x ∈ Icc 0 R) : ∃ v ∈ J, v ≤ x ∧ x - v ≤ Δ := by
    let n := ⌊x / Δ⌋₊
    have hn : n < ⌊R / Δ⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right hx.2 hΔ.le))
    have hf := (Nat.floor_eq_iff (div_nonneg hx.1 hΔ.le)).mp (show ⌊x / Δ⌋₊ = n from rfl)
    refine ⟨(n : ℝ) * Δ, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩,
      (le_div_iff₀ hΔ).mp hf.1, ?_⟩
    linarith only [(div_lt_iff₀ hΔ).mp hf.2]
  simpa only [add_halves] using eventual_stopLoss_finite_mesh hG (half_pos hε) J hJ hc
    (fun v hv x hx hvx hd => hosc v ⟨hJ v hv, hvx.trans hx.2⟩ x hx hvx hd)

theorem conreyProfile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ conreyStopLossProfile t := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h, conreyStopLossProfile, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 4)]
  rw [conreyStopLossProfile, if_neg (ne_of_gt h)]
  have hden : 0 < 1 - Real.exp (-(8 / 7) * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply Real.log_nonneg ((one_le_div hden).mpr ?_)
  have he : Real.exp (-(22 / 7) * t) ≤ Real.exp (-(8 / 7) * t) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The removable singularity at zero cancels in a ratio of geometric sums. -/
theorem continuous_conreyStopLossProfile : Continuous conreyStopLossProfile := by
  let z := fun t : ℝ => Real.exp (-(2 / 7) * t)
  let P := fun (n : ℕ) (q : ℝ) => ∑ i ∈ Finset.range n, q ^ i
  have hP (n : ℕ) : Continuous (fun t => P n (z t)) := by dsimp [P, z]; fun_prop
  have hpos (n : ℕ) (t : ℝ) : 0 < P (n + 1) (z t) := by
    dsimp [P, z]
    rw [Finset.sum_range_succ]
    positivity
  have heq : conreyStopLossProfile = fun t => Real.log (P 11 (z t) / P 4 (z t)) := by
    funext t
    by_cases ht : t = 0
    · subst t
      norm_num [conreyStopLossProfile, P, z]
    rw [conreyStopLossProfile, if_neg ht]
    have hpow (n : ℕ) : z t ^ n = Real.exp ((n : ℝ) * (-(2 / 7) * t)) := by
      dsimp [z]; rw [Real.exp_nat_mul]
    rw [show Real.exp (-(22 / 7) * t) = z t ^ 11 by rw [hpow]; congr 1; push_cast; ring,
        show Real.exp (-(8 / 7) * t) = z t ^ 4 by rw [hpow]; congr 1; push_cast; ring]
    have hz : z t ≠ 1 := by
      intro h
      have hz₀ : -(2 / 7 : ℝ) * t = 0 := Real.exp_injective (by simpa [z] using h)
      exact ht (by linarith)
    have hm (n : ℕ) : 1 - z t ^ n = P n (z t) * (1 - z t) := by
      have h := geom_sum_mul (z t) n
      dsimp [P]
      linarith only [h]
    rw [hm 11, hm 4, mul_div_mul_right _ _ (sub_ne_zero.mpr (Ne.symm hz))]
  rw [heq]
  exact ((hP 11).div (hP 4) (fun t => (hpos 3 t).ne')).log
    (fun t => (div_pos (hpos 10 t) (hpos 3 t)).ne')

theorem eventual_conreyStopLoss_compact (hF : ConreyStopLossHypothesis) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc 0 R, microscopicExcess T x ≤ conreyStopLossProfile x + ε := by
  apply eventual_stopLoss_compact hF.strikeBound _ hε
  intro e he
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      continuous_conreyStopLossProfile.continuousOn) e he
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro v hv x hx hvx hd
  have hdist : dist v x < δ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hvx)]; linarith
  have h' := h v hv x hx hdist
  rw [Real.dist_eq] at h'
  linarith only [(le_abs_self (conreyStopLossProfile v - conreyStopLossProfile x)).trans_lt h']

private def strikeCosts (d t : ℝ) : Set ℝ :=
  (fun r => conreyStopLossProfile r + d * r) '' Ici (max 0 t)

private theorem strikeCosts_nonempty (d t : ℝ) : (strikeCosts d t).Nonempty :=
  ⟨_, max 0 t, mem_Ici.mpr le_rfl, rfl⟩

private theorem strikeCosts_bdd {d : ℝ} (hd : 0 ≤ d) (t : ℝ) : BddBelow (strikeCosts d t) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr₀ := (le_max_left 0 t).trans hr
  exact add_nonneg (conreyProfile_nonneg hr₀) (mul_nonneg hd hr₀)

private theorem strikeCosts_mono {d : ℝ} (hd : 0 ≤ d) :
    Monotone (fun t => sInf (strikeCosts d t)) := by
  intro x y hxy
  apply le_csInf (strikeCosts_nonempty d y)
  rintro _ ⟨r, hr, rfl⟩
  exact csInf_le (strikeCosts_bdd hd x) ⟨r, (max_le_max_left 0 hxy).trans hr, rfl⟩

/-- For nonnegative t this is inf over r ≥ t of F(r) + d(r-t). -/
def fractionStopLossProfile (d t : ℝ) : ℝ := sInf (strikeCosts d t) - d * t

theorem fractionStopLoss_measurable {d : ℝ} (hd : 0 ≤ d) :
    Measurable (fractionStopLossProfile d) :=
  (strikeCosts_mono hd).measurable.sub (measurable_const.mul measurable_id)

theorem fractionStopLoss_bounds {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 ≤ fractionStopLossProfile d t ∧ fractionStopLossProfile d t ≤ conreyStopLossProfile t := by
  constructor
  · apply sub_nonneg.mpr
    apply le_csInf (strikeCosts_nonempty d t)
    rintro _ ⟨r, hr, rfl⟩
    have htr := (le_max_right 0 t).trans hr
    linarith only [conreyProfile_nonneg (ht.trans htr), mul_le_mul_of_nonneg_left htr hd]
  · apply sub_le_iff_le_add.mpr
    exact csInf_le (strikeCosts_bdd hd t) ⟨t, max_le ht le_rfl, rfl⟩

theorem fractionStopLoss_le_strike {d t v : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (htv : t ≤ v) :
    fractionStopLossProfile d t ≤ conreyStopLossProfile v + d * (v - t) := by
  have h := csInf_le (strikeCosts_bdd hd t)
    (show conreyStopLossProfile v + d * v ∈ strikeCosts d t from
      ⟨v, max_le (ht.trans htv) htv, rfl⟩)
  dsimp [fractionStopLossProfile]
  linarith only [h]

theorem fractionStopLoss_strikeBound (hF : ConreyStopLossHypothesis) {d : ℝ}
    (hp : ∀ e : ℝ, 0 < e → ∀ᶠ T : ℝ in atTop, strictTail T 0 / (Ncount 0 T : ℝ) ≤ d + e) :
    EventualStrikeBound (fractionStopLossProfile d) := by
  intro t ht ε hε
  have h : sInf (strikeCosts d t) < sInf (strikeCosts d t) + ε := by linarith
  obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (strikeCosts_nonempty d t) h
  apply microscopicExcess_asymptotic_cap hF ht ((le_max_right 0 t).trans hr) hp
  dsimp [fractionStopLossProfile]
  linarith only [hlt]

theorem eventual_fractionStopLoss_compact {d R ε : ℝ} (hd : 0 ≤ d)
    (hG : EventualStrikeBound (fractionStopLossProfile d)) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc 0 R, microscopicExcess T x ≤ fractionStopLossProfile d x + ε := by
  apply eventual_stopLoss_compact hG _ hε
  intro e he
  refine ⟨e / (d + 1), div_pos he (by linarith), ?_⟩
  intro v _ x _ hvx hδ
  have h := (le_div_iff₀ (by linarith : 0 < d + 1)).mp hδ
  have hm := strikeCosts_mono hd hvx
  dsimp [fractionStopLossProfile]
  nlinarith only [h, hm, hvx]

theorem cosh_mul_le_band {q width : ℝ} (hq : |q| ≤ width) {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh (q * x) ≤ Real.cosh (width * x) := by
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_mul, abs_of_nonneg hx, abs_of_nonneg ((abs_nonneg q).trans hq)] using
    mul_le_mul_of_nonneg_right hq hx

private theorem cosh_mul_le_exp {q width x : ℝ} (hq : |q| ≤ width) (hx : 0 ≤ x) :
    Real.cosh (q * x) ≤ Real.exp (width * x) := by
  have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self q).trans hq) hx)
  have hn := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((neg_le_abs q).trans hq) hx)
  rw [neg_mul] at hn
  rw [Real.cosh_eq]
  linarith

theorem integrableOn_cosh_of_exp {f : ℝ → ℝ} (hf : Measurable f)
    {q width a M R : ℝ} (hR : 0 ≤ R) (hq : |q| ≤ width) (ha : width < a)
    (hdom : ∀ t : ℝ, R ≤ t → 0 ≤ f t ∧ f t ≤ M * Real.exp (-(a * t))) :
    IntegrableOn (fun t => Real.cosh (q * t) * f t) (Ioi R) ∧
      (∫ t in Ioi R, Real.cosh (q * t) * f t) ≤
        M * Real.exp (-((a - width) * R)) / (a - width) := by
  let g := fun t : ℝ => M * Real.exp ((width - a) * t)
  have hi : IntegrableOn g (Ioi R) := (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) R).const_mul M
  have hb (t : ℝ) (ht : t ∈ Ioi R) : Real.cosh (q * t) * f t ≤ g t := by
    obtain ⟨hf₀, h⟩ := hdom t ht.le
    calc
      _ ≤ Real.exp (width * t) * (M * Real.exp (-(a * t))) :=
        mul_le_mul (cosh_mul_le_exp hq (hR.trans ht.le)) h hf₀ (Real.exp_pos _).le
      _ = M * (Real.exp (width * t) * Real.exp (-(a * t))) := by ring
      _ = _ := by rw [← Real.exp_add]; dsimp [g]; congr 2 <;> ring
  have hmeas : Measurable (fun t => Real.cosh (q * t) * f t) := by fun_prop
  have hint : IntegrableOn (fun t => Real.cosh (q * t) * f t) (Ioi R) := by
    apply hi.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (hdom t ht.le).1)]
    exact hb t ht
  refine ⟨hint, (setIntegral_mono_on hint hi measurableSet_Ioi hb).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr ha) R,
      show width - a = -(a - width) by ring, neg_mul, neg_div_neg_eq, mul_div_assoc]

/-- A single M works at every truncation and at all signed frequencies in the band. -/
theorem eventual_stopLoss_tail {width a b : ℝ} (hwidth : 0 ≤ width) (ha : width < a) (hab : a < b)
    (hD : UniformSelbergDensity b) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ R : ℝ, 0 ≤ R → ∀ q : ℝ, |q| ≤ width →
      (∫ t in Ioi R, Real.cosh (q * t) * microscopicExcess T t) ≤
        M * Real.exp (-((a - width) * R)) / (a - width) := by
  obtain ⟨M, hM, hcap⟩ := exists_actual_sizeBiased_cap_of_uniformSelberg (hwidth.trans_lt ha) hab hD
  refine ⟨M, hM,?_⟩
  filter_upwards [hcap, eventually_ge_atTop (1 : ℝ)] with T hT h1
  intro R hR q hq
  exact (integrableOn_cosh_of_exp (f := microscopicExcess T) (by unfold microscopicExcess; fun_prop)
    hR hq ha (fun t ht => ⟨microscopicExcess_nonnegative T t,
      (microscopicExcess_le_tilt h1 (hwidth.trans ha.le) (hR.trans ht)).trans
        (mul_le_mul_of_nonneg_right hT.1 (Real.exp_pos _).le)⟩)).2

/-- Integrated finite-mesh error. The same bound holds for all |q| ≤ width. -/
theorem stopLoss_mesh_head {T R q width η : ℝ} (hR : 0 ≤ R) (hq : |q| ≤ width) (hη : 0 ≤ η)
    {G : ℝ → ℝ} (hG : IntervalIntegrable (fun t => Real.cosh (width * t) * G t) volume 0 R)
    (hcap : ∀ t ∈ Icc 0 R, microscopicExcess T t ≤ G t + η) :
    (∫ t in (0 : ℝ)..R, Real.cosh (q * t) * microscopicExcess T t) ≤
      (∫ t in (0 : ℝ)..R, Real.cosh (width * t) * G t) + R * (Real.cosh (width * R) * η) := by
  have hS : Continuous (fun t => Real.cosh (q * t) * microscopicExcess T t) := by
    unfold microscopicExcess; fun_prop
  have hk : 0 ≤ width := (abs_nonneg q).trans hq
  calc
    _ ≤ ∫ t in (0 : ℝ)..R, Real.cosh (width * t) * G t + Real.cosh (width * R) * η := by
      apply intervalIntegral.integral_mono_on hR (hS.intervalIntegrable _ _) (hG.add (by simp))
      intro t ht
      have hcos : Real.cosh (width * t) ≤ Real.cosh (width * R) := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg (mul_nonneg hk ht.1), abs_of_nonneg (mul_nonneg hk hR)]
        exact mul_le_mul_of_nonneg_left ht.2 hk
      calc
        _ ≤ Real.cosh (width * t) * microscopicExcess T t :=
          mul_le_mul_of_nonneg_right (cosh_mul_le_band hq ht.1) (microscopicExcess_nonnegative T t)
        _ ≤ Real.cosh (width * t) * (G t + η) :=
          mul_le_mul_of_nonneg_left (hcap t ht) (Real.cosh_pos _).le
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcos hη]
    _ = _ := by rw [intervalIntegral.integral_add hG (by simp)]; simp [smul_eq_mul] <;> ring

/-- Finite strikes, a compact integration error and an improper tail, in one bound.
One height works for the entire frequency band. -/
theorem eventual_stopLoss_mesh_truncation {G : ℝ → ℝ} (hG : EventualStrikeBound G)
    {R Δ ω ε width a b : ℝ} (hR : 0 ≤ R) (hω : 0 ≤ ω) (hε : 0 < ε)
    (J : Finset ℝ) (hJ : ∀ v ∈ J, 0 ≤ v)
    (hcover : ∀ x ∈ Icc 0 R, ∃ v ∈ J, v ≤ x ∧ x - v ≤ Δ)
    (hosc : ∀ v ∈ J, ∀ x ∈ Icc 0 R, v ≤ x → x - v ≤ Δ → G v ≤ G x + ω)
    (hint : IntervalIntegrable (fun t => Real.cosh (width * t) * G t) volume 0 R)
    (hw : 0 ≤ width) (ha : width < a) (hab : a < b) (hD : UniformSelbergDensity b) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, |q| ≤ width →
      (∫ t in Ioi (0 : ℝ), Real.cosh (q * t) * microscopicExcess T t) ≤
        (∫ t in (0 : ℝ)..R, Real.cosh (width * t) * G t) +
        R * (Real.cosh (width * R) * (ε + ω)) +
        M * Real.exp (-((a - width) * R)) / (a - width) := by
  obtain ⟨M, hM, hcap⟩ := exists_actual_sizeBiased_cap_of_uniformSelberg (hw.trans_lt ha) hab hD
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventual_stopLoss_finite_mesh hG hε J hJ hcover hosc, hcap,
    eventually_ge_atTop (1 : ℝ)] with T hhead hT h1
  intro q hq
  have htail := integrableOn_cosh_of_exp (f := microscopicExcess T)
    (by unfold microscopicExcess; fun_prop) hR hq ha (M := M)
    (fun t ht => ⟨microscopicExcess_nonnegative T t,
      (microscopicExcess_le_tilt h1 (hw.trans ha.le) (hR.trans ht)).trans
        (mul_le_mul_of_nonneg_right hT.1 (Real.exp_pos _).le)⟩)
  have hS : Continuous (fun t => Real.cosh (q * t) * microscopicExcess T t) := by
    unfold microscopicExcess; fun_prop
  have hu : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
    ext t
    constructor
    · intro ht; rcases le_or_gt t R with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · exact fun h => h.elim (fun hh => hh.1) (fun hh => hR.trans_lt hh)
  have hj := stopLoss_mesh_head hR hq (add_nonneg hε.le hω) hint hhead
  rw [intervalIntegral.integral_of_le hR] at hj
  have hdis : Disjoint (Ioc (0 : ℝ) R) (Ioi R) :=
    Set.disjoint_left.mpr (fun _ ht h => (not_lt_of_ge ht.2) h)
  rw [hu, setIntegral_union hdis measurableSet_Ioi
    (hS.integrableOn_Icc.mono_set Ioc_subset_Icc_self) htail.1]
  exact add_le_add hj htail.2

end RiemannResearch.Analysis.ActualZeroOrdinate
