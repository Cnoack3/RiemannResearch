/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSlopeTwoFiniteLargeValues
import RiemannResearch.Analysis.AnalyticDirichletPolynomial
import RiemannResearch.Analysis.ComplexLittlewoodZeros
import RiemannResearch.Analysis.ActualZeroDensityLogExcess
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-!
# The quartic inverse detector on a regular zero-counting rectangle

The finite inverse is restored to full length before evaluating the signed
Littlewood boundary. The active zeta orders, the extra multiplier orders there,
and the orders of the other detector zeros give an exact weighted decomposition.
The contour estimate left as input concerns four signed boundary integrals.
The detector and the choice of rectangle are from `RH/DyadicInverseDetectorEndpoint.md`, (4).
-/

noncomputable section
open Complex Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.InghamInverse
open AnalyticDirichletPolynomial

/-- M times the full inverse prefix at the same height. -/
def fullInverseMultiplier (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ)
    (hm : ∀ S, m S 1 = 1) (S : ℝ) (s : ℂ) : ℂ :=
  dirichletPolynomial (D S) (m S) s 0 * dirichletPolynomial ⌊S⌋₊ (detectorInverse (m S) (hm S)) s 0

theorem fullInverseMultiplier_analyticAt (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ)
    (hm : ∀ S, m S 1 = 1) (S : ℝ) (s : ℂ) :
    AnalyticAt ℂ (fullInverseMultiplier D m hm S) s :=
  ((differentiable_dirichletPolynomial _ _ _).mul
    (differentiable_dirichletPolynomial _ _ _)).analyticAt s

/-- The signed analytic detector built from zeta times its multiplier. -/
def quarticInverseDetector (P : ℂ → ℂ) (s : ℂ) : ℂ := 1 - (riemannZeta s * P s - 1) ^ 4

/-- On the retained physical amplitudes, the normalized fourth power is
bounded by twice the logarithmic cost used in the finite test. -/
theorem truncated_quartic_power_le_twice_log {x : ℝ} (hx : x ∈ Icc 0 1) :
    x ^ 4 ≤ 2 * Real.log (1 + x ^ 4) := by
  have hp : 0 < 1 + x ^ 4 := by positivity
  have ht : x ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 4
  have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlo
  have he : x ^ 4 / (1 + x ^ 4) = 1 - (1 + x ^ 4)⁻¹ := by
    field_simp [ne_of_gt hp]
    ring
  have hhalf : x ^ 4 / 2 ≤ x ^ 4 / (1 + x ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) hp (by linarith only [ht])
  rw [he] at hhalf
  linarith only [hhalf, hlo]

/-- The shifted head is paid in degree two, the truncated middle in degree four,
and the remaining large values in degree one. -/
theorem quarticDetector_log_le_three_parts (a b c : ℂ) :
    Real.log ‖1 - (a + b + c) ^ 4‖ ≤ 8 * ‖a‖ ^ 2 + 16 * ‖b‖ ^ 4 + 4 * ‖c‖ := by
  have hquad (x : ℝ) : Real.log (1 + x ^ 4) ≤ 2 * x ^ 2 := calc
    _ ≤ Real.log ((1 + x ^ 2) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith only [sq_nonneg x])
    _ = 2 * Real.log (1 + x ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]
  have hgood : Real.log (1 + ‖a + b‖ ^ 4) ≤ 8 * ‖a‖ ^ 2 + 16 * ‖b‖ ^ 4 := by
    by_cases h : ‖b‖ ≤ ‖a‖
    · have hn := (norm_add_le a b).trans (show ‖a‖ + ‖b‖ ≤ 2 * ‖a‖ by linarith)
      nlinarith only [hquad ‖a + b‖, pow_le_pow_left₀ (norm_nonneg _) hn 2,
        pow_nonneg (norm_nonneg b) 4]
    · have hn := (norm_add_le a b).trans (show ‖a‖ + ‖b‖ ≤ 2 * ‖b‖ by linarith)
      nlinarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖a + b‖ ^ 4),
        pow_le_pow_left₀ (norm_nonneg _) hn 4, sq_nonneg ‖a‖]
  have hn : ‖(1 : ℂ) - (a + b + c) ^ 4‖ ≤ 1 + ‖a + b + c‖ ^ 4 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(a + b + c) ^ 4‖ := norm_sub_le _ _
      _ = _ := by simp only [pow_succ, pow_zero, norm_mul, norm_one]
  by_cases hzero : 1 - (a + b + c) ^ 4 = 0
  · rw [hzero, norm_zero, Real.log_zero]
    positivity
  · exact (Real.log_le_log (norm_pos_iff.mpr hzero) hn).trans
      ((quartic_log_add_le (a + b) c).trans (add_le_add hgood le_rfl))

/-- Four signed sides estimated from the three Perron components on the left
edge, the lower bound on the right logarithm, and the two argument caps. -/
theorem quarticInverseDetector_signed_boundary_le {P : ℂ → ℂ} {v l r : ℝ} (hlr : l ≤ r)
    {a b c : ℝ → ℂ} {bottom top : ℝ → ℝ} {E₂ E₄ E₁ R U B : ℝ}
    (hsplit : ∀ t ∈ Icc l r, riemannZeta ((v : ℂ) + (t : ℂ) * I) *
      P ((v : ℂ) + (t : ℂ) * I) - 1 = a t + b t + c t)
    (hlog : IntervalIntegrable (fun t : ℝ =>
      Real.log ‖quarticInverseDetector P ((v : ℂ) + (t : ℂ) * I)‖) MeasureTheory.volume l r)
    (ha : IntervalIntegrable (fun t => ‖a t‖ ^ 2) MeasureTheory.volume l r)
    (hb : IntervalIntegrable (fun t => ‖b t‖ ^ 4) MeasureTheory.volume l r)
    (hc : IntervalIntegrable (fun t => ‖c t‖) MeasureTheory.volume l r)
    (h₂ : (∫ t in l..r, ‖a t‖ ^ 2) ≤ E₂) (h₄ : (∫ t in l..r, ‖b t‖ ^ 4) ≤ E₄)
    (h₁ : (∫ t in l..r, ‖c t‖) ≤ E₁)
    (hR : R ≤ ∫ t in l..r, Real.log ‖quarticInverseDetector P ((4 : ℂ) + (t : ℂ) * I)‖)
    (hU : (∫ x in v..4, top x) ≤ U) (hB : B ≤ ∫ x in v..4, bottom x) :
    logRectangleBoundary (quarticInverseDetector P) bottom top v 4 l r ≤
      (8 * E₂ + 16 * E₄ + 4 * E₁) - R + U - B := by
  apply Complex.logRectangleBoundary_le _ hR hU hB
  have hi := (ha.const_mul (8 : ℝ)).add (hb.const_mul (16 : ℝ))
  calc
    _ ≤ ∫ t in l..r, (8 * ‖a t‖ ^ 2 + 16 * ‖b t‖ ^ 4 + 4 * ‖c t‖) := by
      apply intervalIntegral.integral_mono_on hlr hlog (hi.add (hc.const_mul (4 : ℝ)))
      intro t ht
      unfold quarticInverseDetector
      rw [hsplit t ht]
      exact quarticDetector_log_le_three_parts (a t) (b t) (c t)
    _ = 8 * (∫ t in l..r, ‖a t‖ ^ 2) + 16 * (∫ t in l..r, ‖b t‖ ^ 4) +
          4 * (∫ t in l..r, ‖c t‖) := by
      rw [intervalIntegral.integral_add hi (hc.const_mul (4 : ℝ)),
        intervalIntegral.integral_add (ha.const_mul (8 : ℝ)) (hb.const_mul (16 : ℝ))]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := by linarith only [h₂, h₄, h₁]

/-- At a zeta zero the residual unit equals four, so the detector retains
the multiplicity of zeta plus the multiplicity of the full multiplier. -/
theorem quarticInverseDetector_order {P : ℂ → ℂ} {ρ : ℂ}
    (hζ : AnalyticAt ℂ riemannZeta ρ) (hP : AnalyticAt ℂ P ρ) (hzero : riemannZeta ρ = 0) :
    analyticOrderAt (quarticInverseDetector P) ρ =
      analyticOrderAt riemannZeta ρ + analyticOrderAt P ρ := by
  let A := riemannZeta * P
  let U : ℂ → ℂ := fun s => (2 - A s) * (1 + (A s - 1) ^ 2)
  have ha : AnalyticAt ℂ A ρ := hζ.mul hP
  have hu : AnalyticAt ℂ U ρ := by dsimp only [U]; fun_prop
  have he : quarticInverseDetector P = U * A := by
    funext s
    change 1 - (riemannZeta s * P s - 1) ^ 4 =
      ((2 - riemannZeta s * P s) * (1 + (riemannZeta s * P s - 1) ^ 2)) * (riemannZeta s * P s)
    ring
  have hu0 : analyticOrderAt U ρ = 0 := hu.analyticOrderAt_eq_zero.mpr (by
    change (2 - riemannZeta ρ * P ρ) * (1 + (riemannZeta ρ * P ρ - 1) ^ 2) ≠ 0
    rw [hzero]
    norm_num)
  rw [he, analyticOrderAt_mul hu ha, hu0, zero_add, analyticOrderAt_mul hζ hP]

end RiemannResearch.Analysis.InghamInverse

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open InghamInverse

/-- Exact partition of detector mass on any finite set covering the active zeta
zeros. The last sum counts all remaining detector orders with their original weights. -/
theorem quartic_detector_weight_exact {P : ℂ → ℂ} {S v : ℝ} {Z : Finset ℂ}
    (hcover : activeLogExcessWindow S (2 * S) v ⊆ Z)
    (hP : ∀ ρ ∈ activeLogExcessWindow S (2 * S) v, AnalyticAt ℂ P ρ)
    (hfin : ∀ ρ ∈ activeLogExcessWindow S (2 * S) v,
      analyticOrderAt (quarticInverseDetector P) ρ ≠ ⊤) :
    (∑ ρ ∈ Z, (analyticOrderNatAt (quarticInverseDetector P) ρ : ℝ) * (ρ.re - v)) =
      rightLogExcessWindow S (2 * S) v +
      (∑ ρ ∈ activeLogExcessWindow S (2 * S) v,
        (analyticOrderNatAt P ρ : ℝ) * (ρ.re - v)) +
      ∑ ρ ∈ Z \ activeLogExcessWindow S (2 * S) v,
        (analyticOrderNatAt (quarticInverseDetector P) ρ : ℝ) * (ρ.re - v) := by
  classical
  let active := activeLogExcessWindow S (2 * S) v
  let wt (F : ℂ → ℂ) (ρ : ℂ) : ℝ := (analyticOrderNatAt F ρ : ℝ) * (ρ.re - v)
  have hadd : ∀ ρ ∈ active, wt (quarticInverseDetector P) ρ = wt riemannZeta ρ + wt P ρ := by
    intro ρ hρ
    obtain ⟨hcut, _, _⟩ := Finset.mem_filter.mp hρ
    have hz := mem_cutoff.mp hcut
    have hne : ρ ≠ 1 := by
      intro he
      have him := hz.2.1
      simp [he] at him
    have he := quarticInverseDetector_order (analyticAt_riemannZeta hne) (hP ρ hρ) hz.1.1
    have hζfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      intro h
      exact hfin ρ hρ (by rw [he, h, top_add])
    have hpfin : analyticOrderAt P ρ ≠ ⊤ := by
      intro h
      exact hfin ρ hρ (by rw [he, h, add_top])
    have hn : analyticOrderNatAt (quarticInverseDetector P) ρ =
        analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt P ρ := by
      change (analyticOrderAt _ _).toNat = (analyticOrderAt _ _).toNat + (analyticOrderAt _ _).toNat
      rw [he, ENat.toNat_add hζfin hpfin]
    simp only [wt, hn, Nat.cast_add, add_mul]
  change (∑ ρ ∈ Z, wt _ ρ) = _ + (∑ ρ ∈ active, wt P ρ) + ∑ ρ ∈ Z \ active, wt _ ρ
  calc
    _ = (∑ ρ ∈ active, wt (quarticInverseDetector P) ρ) +
        ∑ ρ ∈ Z \ active, wt (quarticInverseDetector P) ρ := by
      rw [add_comm, Finset.sum_sdiff hcover]
    _ = _ := by
      rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, rightLogExcessWindow_eq_sum_active]

/-- A four-sided bound stated purely on the signed Littlewood boundary, with
regular positive-height caps and the logarithms normalized at the right edge. -/
def QuarticInverseBoundaryBound (P : ℂ → ℂ) (S v budget : ℝ) : Prop :=
  ∃ l r : ℝ, 0 < l ∧ l ≤ S ∧ 2 * S ≤ r ∧
    (∀ s ∈ RectangleBorder ((v : ℂ) + (l : ℂ) * I) ((4 : ℂ) + (r : ℂ) * I),
      quarticInverseDetector P s ≠ 0) ∧
    (∀ t ∈ Icc l r, quarticInverseDetector P ((4 : ℂ) + (t : ℂ) * I) ∈ slitPlane) ∧
    ∀ B U : ℝ → ℂ, Continuous B → Continuous U →
      (∀ x ∈ Icc v 4, exp (B x) = quarticInverseDetector P ((x : ℂ) + (l : ℂ) * I)) →
      (∀ x ∈ Icc v 4, exp (U x) = quarticInverseDetector P ((x : ℂ) + (r : ℂ) * I)) →
      B 4 = log (quarticInverseDetector P ((4 : ℂ) + (l : ℂ) * I)) →
      U 4 = log (quarticInverseDetector P ((4 : ℂ) + (r : ℂ) * I)) →
      logRectangleBoundary (quarticInverseDetector P) (fun x => (B x).im)
        (fun x => (U x).im) v 4 l r ≤ 2 * Real.pi * budget

/-- The analytic boundary estimate controls the actual weighted zeta count.
Both additional sums in the exact partition are nonnegative on the rectangle. -/
theorem rightLogExcessWindow_le_of_quartic_boundary {P : ℂ → ℂ}
    (hP : ∀ s : ℂ, AnalyticAt ℂ P s) {S v budget : ℝ} (hv : v ≤ 4)
    (h : QuarticInverseBoundaryBound P S v budget) :
    rightLogExcessWindow S (2 * S) v ≤ budget := by
  classical
  obtain ⟨l, r, hl, hlS, hSr, hborder, hright, hbound⟩ := h
  let z := (v : ℂ) + (l : ℂ) * I
  let w := (4 : ℂ) + (r : ℂ) * I
  let G := quarticInverseDetector P
  have hlr : l ≤ r := by linarith only [hl, hlS, hSr]
  have hre : z.re ≤ w.re := by simpa [z, w] using hv
  have him : z.im ≤ w.im := by simpa [z, w] using hlr
  have hpos : ∀ s ∈ Rectangle z w, 0 < s.im := by
    intro s hs
    have hmem := hs.2
    rw [uIcc_of_le him] at hmem
    exact lt_of_lt_of_le (by simpa [z] using hl) hmem.1
  have hG : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.im} := by
    intro s hs
    have hpos' : 0 < s.im := hs
    have hne : s ≠ 1 := by
      intro he
      exact (ne_of_gt hpos') (by simp [he])
    change AnalyticAt ℂ (fun x : ℂ => 1 - (riemannZeta x * P x - 1) ^ 4) s
    have hprod := (analyticAt_riemannZeta hne).mul (hP s)
    exact analyticAt_const.sub ((hprod.sub analyticAt_const).pow 4)
  obtain ⟨Z, B, U, hZ, hBc, hUc, hBe, hUe, hboundary, hBb, hUb⟩ :=
    Complex.exists_logRectangleBoundary_eq_weighted_zeros hv hlr
      (fun s hs => hG s (hpos s hs)) hborder
  have hzBorder : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))
  have hzpos : 0 < z.im := by simpa [z] using hl
  have hGz : analyticOrderAt G z ≠ ⊤ := by
    have he := (hG z hzpos).analyticOrderAt_eq_zero.mpr (hborder z hzBorder)
    simp [he]
  let active := activeLogExcessWindow S (2 * S) v
  have hcover : active ⊆ Z := by
    intro ρ hρ
    obtain ⟨hc, hs, hβ⟩ := Finset.mem_filter.mp hρ
    have hh := mem_cutoff.mp hc
    apply (hZ ρ).mpr
    constructor
    · change ρ.re ∈ uIcc z.re w.re ∧ ρ.im ∈ uIcc z.im w.im
      rw [uIcc_of_le hre, uIcc_of_le him]
      simpa [z, w] using And.intro (And.intro hβ.le (show ρ.re ≤ 4 by linarith only [hh.1.2.2]))
        (And.intro (hlS.trans hs.le) (hh.2.2.trans hSr))
    · norm_num [G, quarticInverseDetector, hh.1.1]
  have hfin (ρ : ℂ) (hρ : ρ ∈ active) : analyticOrderAt G ρ ≠ ⊤ :=
    hG.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      hzpos (hpos ρ ((hZ ρ).mp (hcover hρ)).1) hGz
  have hwt := quartic_detector_weight_exact hcover (fun ρ _ => hP ρ) hfin
  have hres0 : 0 ≤ ∑ ρ ∈ active, (analyticOrderNatAt P ρ : ℝ) * (ρ.re - v) := by
    apply Finset.sum_nonneg
    intro ρ hρ
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Finset.mem_filter.mp hρ).2.2.le)
  have hextra0 : 0 ≤ ∑ ρ ∈ Z \ active, (analyticOrderNatAt G ρ : ℝ) * (ρ.re - v) := by
    apply Finset.sum_nonneg
    intro ρ hρ
    have hr := ((hZ ρ).mp (Finset.mem_sdiff.mp hρ).1).1.1
    change ρ.re ∈ uIcc z.re w.re at hr
    rw [uIcc_of_le hre] at hr
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by simpa [z] using hr.1))
  have hb := hbound B U hBc hUc hBe hUe hBb (hUb hright)
  rw [hboundary, hwt] at hb
  have hsum := (le_of_mul_le_mul_left hb (by positivity : 0 < 2 * Real.pi))
  linarith only [hsum, hres0, hextra0]

/-- The remaining contour provider can be stated entirely on the boundary of
the actual full-inverse detector, before any zero count is estimated. -/
theorem middleQuarticContourComparison_of_boundary {b : ℝ} (hb1 : b < 1)
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
      2 < (σ - 1 / 2) * Real.log S →
      ∃ v ∈ Icc (1 / 2 : ℝ) σ, (σ - v) * Real.log S ∈ Icc (1 / 2 : ℝ) 1 ∧
        let V := S ^ (v - 1 / 2)
        QuarticInverseBoundaryBound (fullInverseMultiplier D m hm S) S v
          (C * (S / V ^ 2 + middleQuarticCost S (criticalInverseMiddle D m hm S) V + Real.log S))) :
    MiddleQuarticContourComparison b (criticalInverseMiddle D m hm) := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with S hS
  intro σ hσ hn
  obtain ⟨v, hv, hgap, hbound⟩ := hS σ hσ hn
  exact ⟨v, hv, hgap, rightLogExcessWindow_le_of_quartic_boundary
    (fullInverseMultiplier_analyticAt D m hm S) (by linarith only [hv.2, hσ.2, hb1]) hbound⟩

end RiemannResearch.Analysis.ActualZeroOrdinate
