import RiemannResearch.RH.ParetoTransportRate
import RiemannResearch.Analysis.OrdinateLagEquidistribution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Full Pareto angular costs in a centered window
The site weights form the exact cells of the continuous Pareto tail. Comparing
the increasing square logarithm on each cell gives a full moment at most 2.
The phase Lipschitz estimate then holds uniformly on an unfolded window, and
the reflected mark differs from the constant unit mark by radial plus angular
quadratic cost. These results apply to the actual zeros without a point-process
or horizontal-density hypothesis. -/

noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

private def secondLogPrimitive (x : ℝ) : ℝ :=
  ((Real.log x)^2 + 2*Real.log x + 2) / x

private theorem secondLogPrimitive_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt secondLogPrimitive (-((Real.log x)^2) / x^2) x := by
  have h := Real.hasDerivAt_log hx
  have hp := ((h.pow 2).add (h.const_mul 2)).add_const 2
  convert hp.div (hasDerivAt_id x) hx using 1 <;>
    first | rfl | (dsimp [secondLogPrimitive]; field_simp [hx]; ring)

private theorem secondLog_cell_le (i : ℕ) :
    paretoWeight i * (Real.log ((i : ℝ) + 1))^2 ≤
      secondLogPrimitive ((i : ℝ)+1) - secondLogPrimitive (((i : ℝ)+1)+1) := by
  let a : ℝ := (i : ℝ) + 1
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  let g (x : ℝ) := secondLogPrimitive x - (Real.log a)^2 / x
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt g
      (((Real.log a)^2 - (Real.log x)^2) / x^2) x := by
    have hx' : x ≠ 0 := by linarith
    have h := (secondLogPrimitive_deriv hx').sub
      ((hasDerivAt_const x ((Real.log a)^2)).div (hasDerivAt_id x) hx')
    convert h using 1 <;> first | rfl | (dsimp [g]; field_simp [hx']; ring)
  have hg : AntitoneOn g (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : a ≤ x := interior_subset hx
      rw [(hd x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact sub_nonpos.mpr (pow_le_pow_left₀ (Real.log_nonneg ha)
        (Real.log_le_log (zero_lt_one.trans_le ha) hx') 2)
  have hstep := hg (le_refl a) (show a ≤ a+1 by linarith) (show a ≤ a+1 by linarith)
  change secondLogPrimitive (a+1) - (Real.log a)^2 / (a+1) ≤
    secondLogPrimitive a - (Real.log a)^2 / a at hstep
  have hw : paretoWeight i = 1/a - 1/(a+1) := by
    rw [paretoWeight_eq_inv_sub]
    dsimp [a]
    ring
  change paretoWeight i * (Real.log a)^2 ≤ secondLogPrimitive a - secondLogPrimitive (a+1)
  rw [hw]
  calc
    _ = (Real.log a)^2/a - (Real.log a)^2/(a+1) := by ring
    _ ≤ _ := by linarith only [hstep]

/-- The finite sums of the second logarithmic moment are bounded by 2!. -/
theorem secondLog_head_le (K : ℕ) :
    (∑ i ∈ Finset.range K, paretoWeight i * (Real.log ((i+1 : ℕ) : ℝ))^2) ≤ 2 := by
  have hs (k : ℕ) : (∑ i ∈ Finset.range k, paretoWeight i * (Real.log ((i : ℝ)+1))^2) ≤
      secondLogPrimitive 1 - secondLogPrimitive ((k : ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, secondLog_cell_le k]
  have hp : 0 ≤ secondLogPrimitive ((K : ℝ)+1) := by
    have hL : 0 ≤ Real.log ((K : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) K])
    unfold secondLogPrimitive
    positivity
  have he : secondLogPrimitive 1 = 2 := by norm_num [secondLogPrimitive]
  have hh := hs K
  rw [he] at hh
  simpa only [Nat.cast_add, Nat.cast_one] using (hh.trans (sub_le_self _ hp))

/-- The sharp continuous upper envelope for the second logarithmic Pareto moment. -/
def logMomentTwo : ℝ := ∑' n : ℕ, paretoWeight n * Real.log ((n : ℝ)+1)^2

theorem logMomentTwo_summable :
    Summable (fun n : ℕ => paretoWeight n * Real.log ((n : ℝ)+1)^2) := by
  apply summable_of_sum_range_le (c := (2 : ℝ))
  · exact fun n => mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)
  · intro K
    simpa only [Nat.cast_add, Nat.cast_one] using secondLog_head_le K

theorem logMomentTwo_le : logMomentTwo ≤ 2 := by
  apply le_of_tendsto logMomentTwo_summable.hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall (fun K => by
    simpa only [Nat.cast_add, Nat.cast_one] using secondLog_head_le K)

/-- The centered projected row uses the phase difference between a point and the center. -/
def centeredPhase (x : ℝ) (n : ℕ) : ℂ := ZeroOrdinate.phase (Real.log ((n : ℝ)+1)) x

theorem centeredPhase_norm (x : ℝ) (n : ℕ) : ‖centeredPhase x n‖ = 1 :=
  ZeroOrdinate.phase_norm _ _

theorem centeredPhase_eq_mul_center_conj (γ U : ℝ) (n : ℕ) :
    centeredPhase (γ-U) n = centeredPhase γ n * star (centeredPhase U n) := by
  have h (x y : ℝ) : ZeroOrdinate.phase x y = ZeroOrdinate.phase y x := by
    unfold ZeroOrdinate.phase
    rw [mul_comm x y]
  unfold centeredPhase
  rw [h _ (γ-U), ZeroOrdinate.phase_sub, h γ _, h U _]

/-- Full-coordinate squared distance of the centered projected row from the constant unit mark. -/
def angularSite (x : ℝ) (n : ℕ) : ℝ :=
  paretoWeight n * ‖centeredPhase x n - 1‖^2

def angularCost (x : ℝ) : ℝ := ∑' n : ℕ, angularSite x n

private theorem angularSite_le (x : ℝ) (n : ℕ) :
    angularSite x n ≤ x^2 * (paretoWeight n * Real.log ((n : ℝ)+1)^2) := by
  let u := Real.log ((n : ℝ)+1)
  have h : ‖centeredPhase x n - 1‖ ≤ |u| * |x| := by
    simpa only [OrdinateLagEquidistribution.lagPhase_eq_zeroOrdinatePhase, sub_zero,
      ZeroOrdinate.phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      centeredPhase, u] using OrdinateLagPhase.phase_norm_sub_le u x 0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  calc
    angularSite x n ≤ paretoWeight n * (u^2 * x^2) :=
      mul_le_mul_of_nonneg_left hsq (paretoWeight_pos n).le
    _ = _ := by dsimp [u]; ring

theorem angularSite_summable (x : ℝ) : Summable (angularSite x) :=
  (logMomentTwo_summable.mul_left (x^2)).of_nonneg_of_le
    (fun n => mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)) (angularSite_le x)

theorem angularCost_le_logMomentTwo (x : ℝ) : angularCost x ≤ x^2 * logMomentTwo := by
  have h := (angularSite_summable x).tsum_le_tsum (angularSite_le x)
    (logMomentTwo_summable.mul_left (x^2))
  simpa only [angularCost, logMomentTwo, tsum_mul_left] using h

theorem angularCost_le_two (x : ℝ) : angularCost x ≤ 2 * x^2 :=
  (angularCost_le_logMomentTwo x).trans (by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left logMomentTwo_le (sq_nonneg x))

theorem angularCost_le_in_unfolded_window {D R γ U : ℝ} (hD : 0 < D)
    (hwin : |D * (γ - U)| ≤ R) : angularCost (γ-U) ≤ 2*(R/D)^2 := by
  rw [abs_mul, abs_of_pos hD, mul_comm D] at hwin
  have h := (le_div_iff₀ hD).mpr hwin
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  exact (angularCost_le_two _).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

private theorem radialSite_root_summable (T : ℝ) (i : Copies T) :
    Summable (fun n : ℕ => paretoWeight n * (rootAmplitude i.1.1 n - 1)^2) := by
  let f (n : ℕ) := paretoWeight n * (rootAmplitude i.1.1 n - 1)^2
  have hf (n : ℕ) : 0 ≤ f n := mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)
  have hfin : ∑' n, ENNReal.ofReal (f n) ≠ ⊤ := by
    change radialCost (rootAmplitude i.1.1) ≠ ⊤
    rw [actual_root_radialCost_eq T i]
    exact ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (hf _), f] using ENNReal.summable_toReal hfin

/-- Real radial sum in the full physical indexing, including the zero first-site term. -/
private theorem radialSite_root_tsum (T : ℝ) (i : Copies T) :
    (∑' n : ℕ, paretoWeight n * (rootAmplitude i.1.1 n - 1)^2) =
      ReflectedPareto.radialCost (copyDisplacement T i) := by
  have h := actual_root_radialCost_eq T i
  unfold radialCost at h
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)) (radialSite_root_summable T i)] at h
  apply_fun ENNReal.toReal at h
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun n =>
    mul_nonneg (paretoWeight_pos n).le (sq_nonneg _))),
    ENNReal.toReal_ofReal (ReflectedPareto.radialCost_nonneg _)] using h

/-- Full reflected row distance to the constant mark after removing its window-center phase. -/
def centeredRootSite (T : ℝ) (i : Copies T) (U : ℝ) (n : ℕ) : ℝ :=
  paretoWeight n * ‖(rootAmplitude i.1.1 n : ℂ) * centeredPhase (copyOrdinate T i - U) n - 1‖^2

def centeredRootCost (T : ℝ) (i : Copies T) (U : ℝ) : ℝ := ∑' n : ℕ, centeredRootSite T i U n

private theorem unit_chord_split (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(a : ℂ) * z - 1‖^2 ≤ 2*(a-1)^2 + 2*‖z-1‖^2 := by
  have he : (a : ℂ) * z - 1 = ((a-1 : ℝ) : ℂ) * z + (z-1) := by
    push_cast
    ring
  have h := norm_add_le (((a-1 : ℝ) : ℂ) * z) (z-1)
  rw [← he, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (|a-1| - ‖z-1‖), sq_abs (a-1)]

private theorem centeredRootSite_le (T : ℝ) (i : Copies T) (U : ℝ) (n : ℕ) :
    centeredRootSite T i U n ≤ 2*(paretoWeight n * (rootAmplitude i.1.1 n - 1)^2) +
      2*angularSite (copyOrdinate T i - U) n := by
  unfold centeredRootSite angularSite
  have chord := unit_chord_split (rootAmplitude i.1.1 n)
    (centeredPhase (copyOrdinate T i - U) n) (centeredPhase_norm (copyOrdinate T i - U) n)
  have h := mul_le_mul_of_nonneg_left chord (paretoWeight_pos n).le
  linarith only [h]

theorem centeredRootSite_summable (T : ℝ) (i : Copies T) (U : ℝ) :
    Summable (centeredRootSite T i U) :=
  (((radialSite_root_summable T i).mul_left 2).add
    ((angularSite_summable _).mul_left 2)).of_nonneg_of_le
    (fun n => mul_nonneg (paretoWeight_pos n).le (sq_nonneg _)) (centeredRootSite_le T i U)

/-- Joint estimate for an actual reflected row, with no RH, GUE or density hypothesis. -/
theorem centeredRootCost_le (T : ℝ) (i : Copies T) (U : ℝ) :
    centeredRootCost T i U ≤ 2 * ReflectedPareto.radialCost (copyDisplacement T i) +
      2 * angularCost (copyOrdinate T i - U) := by
  let f (n : ℕ) := paretoWeight n * (rootAmplitude i.1.1 n - 1)^2
  let g (n : ℕ) := angularSite (copyOrdinate T i-U) n
  have hr : Summable (fun n => 2 * f n) := (radialSite_root_summable T i).mul_left 2
  have ha : Summable (fun n => 2 * g n) := (angularSite_summable (copyOrdinate T i-U)).mul_left 2
  have h := (centeredRootSite_summable T i U).tsum_le_tsum (centeredRootSite_le T i U) (hr.add ha)
  change centeredRootCost T i U ≤ ∑' n, (2 * f n + 2 * g n) at h
  rw [hr.tsum_add ha, tsum_mul_left, tsum_mul_left] at h
  simpa only [f, g, radialSite_root_tsum T i, angularCost] using h

theorem centeredRootCost_le_in_unfolded_window {D R T U : ℝ} (i : Copies T)
    (hD : 0 < D) (hwin : |D * (copyOrdinate T i - U)| ≤ R) :
    centeredRootCost T i U ≤ 2*ReflectedPareto.radialCost (copyDisplacement T i) +
      4*(R/D)^2 := by
  have h := centeredRootCost_le T i U
  have ha := angularCost_le_in_unfolded_window hD hwin
  linarith only [h, ha]

end RiemannResearch.RH.Pareto.ReflectedTransport
