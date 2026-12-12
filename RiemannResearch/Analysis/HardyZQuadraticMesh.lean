import RiemannResearch.Analysis.HardyZGridEnergy
import RiemannResearch.Analysis.HardyZTripleVariation

/-!
# Quadratic dependence on the mesh for the third-derivative certificate

Only cells with positive residual are charged. They each contain a zero.
Three such cells pay for their own curvature from the variation between
them. Two cells at the boundary can charge the initial curvature.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

variable {a b B h T : ℝ}

def Weight.thirdSq (W : Weight) (u : ℝ) := ‖W.z u‖ ^ 2

theorem Weight.cont_thirdSq (W : Weight) : Continuous W.thirdSq :=
  W.continuous.norm.pow 2

def Weight.loss (W : Weight) (B h a b : ℝ) :=
  W.slopeMass B b - W.slopeMass B a - B ^ 2 * W.hit a b -
    h ^ 3 / 2 * ∫ u in a..b, W.thirdSq u

theorem Weight.zero_of_loss (W : Weight) (hab : a < b) (hh : 0 ≤ h)
    (hl : 0 < W.loss B h a b) : ∃ r ∈ Ioc a b, W.F r = 0 := by
  have hk : 0 ≤ ∫ u in a..b, W.thirdSq u :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hm : W.slopeMass B a < W.slopeMass B b := by
    unfold loss at hl
    linarith only [hl, mul_nonneg (sq_nonneg B) (W.hit_nonneg a b),
      mul_nonneg (show 0 ≤ h ^ 3 / 2 by positivity) hk]
  have hx : ¬ oddRows b ⊆ oddRows a := by
    intro hs
    apply hm.ne
    unfold slopeMass
    rw [Finset.Subset.antisymm (oddRows_mono hab.le) hs]
  obtain ⟨ρ, hb, ha⟩ := Finset.not_subset.mp hx
  obtain ⟨hz, hc⟩ := Finset.mem_filter.mp hb
  obtain ⟨hz, h₀, ht⟩ := mem_cutoff.mp hz
  have hs : sline ρ.im = ρ := Complex.ext ((sline_re _).trans hc.1.symm) (sline_im _)
  refine ⟨ρ.im, ⟨lt_of_not_ge fun hle =>
    ha (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, h₀, hle⟩, hc⟩), ht⟩, ?_⟩
  simp only [F, hs, hz.1, zero_mul]

theorem Weight.loss_le (W : Weight) (B : ℝ) (hab : a < b) (hh : b - a ≤ h)
    {C : ℝ} (hc : ∀ t ∈ Icc a b, ‖W.w t‖ ^ 2 ≤ C) :
    W.loss B h a b ≤ 2 * h ^ 2 * C := by
  have hc₀ := (sq_nonneg _).trans (hc a (left_mem_Icc.mpr hab.le))
  have hh₀ := (sub_nonneg.mpr hab.le).trans hh
  have he := W.slope_step B hab hh
  have hg : Continuous (fun u => (W.errorDensity h u) ^ 2) := (W.cont_error h).pow 2
  have hi : Continuous (fun u => h ^ 2 / 2 * W.thirdSq u) := continuous_const.mul W.cont_thirdSq
  have hm : (∫ u in a..b, (W.errorDensity h u) ^ 2) ≤
      ∫ u in a..b, 2 * C + h ^ 2 / 2 * W.thirdSq u := by
    apply intervalIntegral.integral_mono_on hab.le (hg.intervalIntegrable _ _)
      ((continuous_const.add hi).intervalIntegrable _ _)
    intro t ht
    change (‖W.w t‖ + h / 2 * ‖W.z t‖) ^ 2 ≤ 2 * C + h ^ 2 / 2 * ‖W.z t‖ ^ 2
    linarith only [hc t ht, sq_nonneg (‖W.w t‖ - h / 2 * ‖W.z t‖)]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a b)
    (hi.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hm
  unfold loss
  linarith only [he, mul_le_mul_of_nonneg_left hm hh₀,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hh₀ hc₀)]

theorem Grid.ordered (G : Grid T) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.n) :
    G.t i ≤ G.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (G.step j (by omega)).le

def Grid.variationAt (G : Grid T) (W : Weight) (i : ℕ) :=
  ∫ t in G.t 0..G.t i, variationDensity W.w W.z t

theorem Grid.variation_sub (G : Grid T) (W : Weight) (i j : ℕ) :
    G.variationAt W j - G.variationAt W i =
      ∫ u in G.t i..G.t j, variationDensity W.w W.z u := by
  have hc := variation_cont W.cont_w W.continuous
  unfold variationAt
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

theorem Grid.loss_sum (G : Grid T) (W : Weight) (B h : ℝ) :
    (∑ i ∈ Finset.range G.n, W.loss B h (G.t i) (G.t (i + 1))) =
      W.slopeMass B (G.t G.n) - W.slopeMass B (G.t 0) - B ^ 2 * G.hits W -
        h ^ 3 / 2 * ∫ u in G.t 0..G.t G.n, W.thirdSq u := by
  have he (n : ℕ) : (∑ i ∈ Finset.range n, ∫ u in G.t i..G.t (i + 1), W.thirdSq u) =
      ∫ u in G.t 0..G.t n, W.thirdSq u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
        (W.cont_thirdSq.intervalIntegrable _ _) (W.cont_thirdSq.intervalIntegrable _ _)]
  unfold Weight.loss hits
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => W.slopeMass B (G.t i)), ← Finset.mul_sum,
    ← Finset.mul_sum, he]

/-- Quadratic mesh error for an arbitrary good grid. All constants
are explicit. The boundary curvature is charged just twice. -/
theorem Grid.quadratic_mesh (G : Grid T) (W : Weight) (B : ℝ) (hh : 0 ≤ h)
    (hm : ∀ i < G.n, G.t (i + 1) - G.t i ≤ h) :
    W.slopeMass B (G.t G.n) - W.slopeMass B (G.t 0) ≤
      B ^ 2 * G.hits W + h ^ 2 * (4 * ‖W.w (G.t 0)‖ ^ 2 +
        6 * G.variationAt W G.n) + h ^ 3 / 2 * ∫ t in G.t 0..G.t G.n, W.thirdSq t := by
  let u (i : ℕ) := W.loss B h (G.t i) (G.t (i + 1))
  let V (i : ℕ) := 2 * h ^ 2 * G.variationAt W i
  let A := 2 * h ^ 2 * ‖W.w (G.t 0)‖ ^ 2
  have hv (i : ℕ) (hi : i ≤ G.n) : 0 ≤ V i := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (G.ordered (Nat.zero_le i) hi)
      (fun t _ => by unfold variationDensity; positivity)
  have hb (i : ℕ) (hi : i < G.n) (m : ℕ) (hn : m ≤ G.n) (him : i < m) :
      u i ≤ A + V m := by
    unfold A V
    rw [← mul_add]
    refine W.loss_le B (G.step i hi) (hm i hi) fun t ht => ?_
    exact curvature_from_left W.dw W.continuous
      ⟨(G.ordered (Nat.zero_le i) hi.le).trans ht.1, ht.2.trans (G.ordered him hn)⟩
  have ht (i j k m : ℕ) (hij : i < j) (hjk : j < k) (hkm : k < m) (hn : m ≤ G.n)
      (hi : 0 < u i) (hj : 0 < u j) (hk : 0 < u k) :
      u i + u j + u k ≤ 3 * (V m - V i) := by
    obtain ⟨x, hx, ex⟩ := W.zero_of_loss (G.step i (by omega)) hh hi
    obtain ⟨y, hy, ey⟩ := W.zero_of_loss (G.step j (by omega)) hh hj
    obtain ⟨z, hz, ez⟩ := W.zero_of_loss (G.step k (by omega)) hh hk
    have hxy := (hx.2.trans (G.ordered hij (by omega))).trans_lt hy.1
    have hyz := (hy.2.trans (G.ordered hjk (by omega))).trans_lt hz.1
    have hzm := hz.2.trans (G.ordered hkm hn)
    have he (p : ℕ) (hl : i ≤ p) (hr : p < m) : u p ≤ V m - V i := by
      unfold V
      rw [← mul_sub, G.variation_sub]
      refine W.loss_le B (G.step p (by omega)) (hm p (by omega)) fun t ht => ?_
      exact curvature_three W.df W.dv W.dw W.continuous
        ⟨(G.ordered hl (by omega)).trans ht.1, ht.2.trans (G.ordered hr hn)⟩
        hx.1.le hxy hyz hzm ex ey ez
    linarith only [he i le_rfl (by omega), he j hij.le (by omega), he k (by omega) hkm]
  have he := pack_three u V G.n (A := A) (by unfold A; positivity) hv hb ht
  unfold u A V at he
  rw [G.loss_sum] at he
  linarith only [he]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.loss_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.loss_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.loss_sum

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.quadratic_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.quadratic_mesh

end RiemannResearch.Analysis.CriticalSignDetector
