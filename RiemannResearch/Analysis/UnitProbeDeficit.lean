import RiemannResearch.Analysis.SineFourthCumulative
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.XiOverlapKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unit-probe symbol and the second sine trace deficit

Source: user-provided Fredholm argument, 30 December 2026.
The second trace is written as its two-variable sine integral. No
process existence, correlation or zeta hypothesis enters this calculation.
-/
noncomputable section
open MeasureTheory Filter
namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap

def profile (s : Finset Center) (x : ℝ) : ℝ :=
  ∑ q ∈ s, (1 / Real.pi) * K 1 (loc q - x)

def symbol (s : Finset Center) (x : ℝ) : ℝ := 1 - Real.exp (-profile s x)

def cap (s : Finset Center) : ℝ := 1 - Real.exp (-(s.card : ℝ) / Real.pi)

theorem profile_basis (s : Finset Center) (x : ℝ) :
    profile s x = ∑ q ∈ s, (basis q).test x := by
  rfl

theorem profile_cont (s : Finset Center) : Continuous (profile s) := by
  unfold profile
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((K_cont one_pos).comp (continuous_const.sub continuous_id))

theorem profile_bounds (s : Finset Center) (x : ℝ) :
    0 ≤ profile s x ∧ profile s x ≤ (s.card : ℝ) / Real.pi := by
  constructor
  · exact Finset.sum_nonneg fun q _ =>
      mul_nonneg (by positivity) (K_pos one_pos (loc q - x)).le
  · calc
      _ ≤ ∑ _q ∈ s, (1 / Real.pi) := by
        apply Finset.sum_le_sum
        intro q _
        apply mul_le_of_le_one_right (by positivity)
        unfold K
        exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (loc q - x)])
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

private theorem translate_mass (q : Center) :
    (∫ x : ℝ, K 1 (loc q - x)) = Real.pi := by
  rw [integral_sub_left_eq_self, K_mass one_pos]

private theorem translate_int (q : Center) : Integrable (fun x => K 1 (loc q - x)) := by
  by_contra hn
  exact Real.pi_ne_zero ((translate_mass q).symm.trans (integral_undef hn))

theorem profile_int (s : Finset Center) : Integrable (profile s) :=
  integrable_finsetSum _ fun q _ => (translate_int q).const_mul _

theorem profile_mass (s : Finset Center) : (∫ x, profile s x) = s.card := by
  unfold profile
  rw [integral_finsetSum _ (fun q _ => (translate_int q).const_mul (1 / Real.pi))]
  simp_rw [integral_const_mul, translate_mass, one_div, inv_mul_cancel₀ Real.pi_ne_zero]
  simp

theorem cap_nonneg (s : Finset Center) : 0 ≤ cap s := by
  unfold cap
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) Real.pi_pos.le))

theorem cap_lt_one (s : Finset Center) : cap s < 1 :=
  sub_lt_self _ (Real.exp_pos _)

theorem symbol_cont (s : Finset Center) : Continuous (symbol s) :=
  continuous_const.sub (profile_cont s).neg.rexp

theorem symbol_nonneg (s : Finset Center) (x : ℝ) : 0 ≤ symbol s x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (profile_bounds s x).1))

theorem symbol_le (s : Finset Center) (x : ℝ) : symbol s x ≤ cap s := by
  unfold symbol cap
  rw [neg_div]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (profile_bounds s x).2)) _

theorem symbol_int (s : Finset Center) : Integrable (symbol s) := by
  refine (profile_int s).mono' (symbol_cont s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (symbol_nonneg s x)]
  unfold symbol
  linarith [Real.add_one_le_exp (-profile s x)]

theorem symbol_power_int (s : Finset Center) (n : ℕ) :
    Integrable (fun x => symbol s x ^ (n+1)) := by
  refine (symbol_int s).mono' ((symbol_cont s).pow _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (symbol_nonneg s x) _)]
  exact pow_le_of_le_one (symbol_nonneg s x)
    ((symbol_le s x).trans (cap_lt_one s).le) (Nat.succ_ne_zero _)

theorem symbol_drop {s : Finset Center} (hs : s.Nonempty) :
    symbol s (-(1/2)) < symbol s 0 := by
  unfold symbol
  apply sub_lt_sub_left
  apply Real.exp_lt_exp.mpr
  apply neg_lt_neg
  unfold profile
  refine Finset.sum_lt_sum_of_nonempty hs ?_
  intro q _
  have hp : 0 < loc q := by unfold loc; exact_mod_cast q.property.1
  apply mul_lt_mul_of_pos_left _ (by positivity)
  unfold K
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

def sineSquare (u : ℝ) : ℝ := Real.sinc (Real.pi * u)^2

private theorem sineSquare_mass : (∫ x, sineSquare x) = 1 :=
  GaussianGapTests.full_sincSq_pi

private theorem sineSquare_int : Integrable sineSquare := by
  by_contra hn
  exact one_ne_zero (sineSquare_mass.symm.trans (integral_undef hn))

private theorem sineSquare_cont : Continuous sineSquare :=
  (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2

private def leftRow (s : Finset Center) (p : ℝ × ℝ) :=
  symbol s p.1 ^ 2 * sineSquare (p.1 - p.2)

private theorem row_int (s : Finset Center) :
    Integrable (leftRow s) (volume.prod volume) := by
  have hc : Continuous (leftRow s) :=
    (((symbol_cont s).comp continuous_fst).pow 2).mul
      (sineSquare_cont.comp (continuous_fst.sub continuous_snd))
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun x => (sineSquare_int.comp_sub_left x).const_mul (symbol s x ^ 2)
  · refine (symbol_power_int s 1).congr (ae_of_all _ fun x => ?_)
    change symbol s x ^ (1+1) = ∫ y, ‖leftRow s (x,y)‖
    have h : ∀ y, 0 ≤ leftRow s (x,y) := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    simp_rw [fun y => Real.norm_of_nonneg (h y)]
    unfold leftRow
    simp only [integral_const_mul,integral_sub_left_eq_self,sineSquare_mass,mul_one]

private theorem row_mass (s : Finset Center) :
    (∫ p, leftRow s p ∂volume.prod volume) = ∫ x, symbol s x ^ 2 := by
  rw [integral_prod _ (row_int s)]
  simp only [leftRow,integral_const_mul,integral_sub_left_eq_self,sineSquare_mass,mul_one]

private def crossRow (s : Finset Center) (p : ℝ × ℝ) :=
  symbol s p.1 * symbol s p.2 * sineSquare (p.1 - p.2)

private def gapRow (s : Finset Center) (p : ℝ × ℝ) :=
  (symbol s p.1 - symbol s p.2)^2 * sineSquare (p.1 - p.2)

def sineTraceTwo (s : Finset Center) : ℝ := ∫ p, crossRow s p ∂volume.prod volume

def deficitTwo (s : Finset Center) : ℝ := (∫ x, symbol s x ^ 2) - sineTraceTwo s

private theorem swap_row (s : Finset Center) (p : ℝ × ℝ) :
    leftRow s p.swap = symbol s p.2 ^ 2 * sineSquare (p.1 - p.2) := by
  simp only [leftRow, Prod.fst_swap, Prod.snd_swap, sineSquare]
  rw [show Real.pi * (p.2 - p.1) = -(Real.pi * (p.1 - p.2)) by ring,Real.sinc_neg]

private theorem cross_int (s : Finset Center) :
    Integrable (crossRow s) (volume.prod volume) := by
  have hc : Continuous (crossRow s) :=
    (((symbol_cont s).comp continuous_fst).mul ((symbol_cont s).comp continuous_snd)).mul
      (sineSquare_cont.comp (continuous_fst.sub continuous_snd))
  refine ((row_int s).add (row_int s).swap).mono' hc.aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  change ‖crossRow s p‖ ≤ leftRow s p + leftRow s p.swap
  have hp : 0 ≤ crossRow s p :=
    mul_nonneg (mul_nonneg (symbol_nonneg s p.1) (symbol_nonneg s p.2)) (sq_nonneg _)
  rw [Real.norm_of_nonneg hp, swap_row, crossRow, leftRow, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_nonneg (symbol s p.1 - symbol s p.2), sq_nonneg (symbol s p.1),
    sq_nonneg (symbol s p.2)]

private theorem gap_split (s : Finset Center) (p : ℝ × ℝ) :
    gapRow s p = leftRow s p + leftRow s p.swap - 2 * crossRow s p := by
  rw [swap_row, gapRow, leftRow, crossRow]
  ring

private theorem gap_int (s : Finset Center) :
    Integrable (gapRow s) (volume.prod volume) := by
  exact (((row_int s).add (row_int s).swap).sub
    ((cross_int s).const_mul 2)).congr (ae_of_all _ fun p => (gap_split s p).symm)

theorem deficit_identity (s : Finset Center) :
    deficitTwo s = (1/2) * ∫ p : ℝ × ℝ, (symbol s p.1 - symbol s p.2)^2 *
      Real.sinc (Real.pi * (p.1 - p.2))^2 ∂volume.prod volume := by
  change deficitTwo s = (1/2) * ∫ p, gapRow s p ∂volume.prod volume
  simp_rw [gap_split]
  have hswap : Integrable (fun p : ℝ × ℝ => leftRow s p.swap) (volume.prod volume) :=
    (row_int s).swap
  have hadd : Integrable (fun p : ℝ × ℝ => leftRow s p + leftRow s p.swap)
      (volume.prod volume) := (row_int s).add hswap
  rw [integral_sub hadd ((cross_int s).const_mul 2),
    integral_add (row_int s) hswap,integral_prod_swap,
    integral_const_mul,row_mass,deficitTwo,sineTraceTwo]
  ring

theorem deficit_strict {s : Finset Center} (hs : s.Nonempty) : 0 < deficitTwo s := by
  rw [deficit_identity]
  refine mul_pos (by norm_num) ?_
  change 0 < ∫ p, gapRow s p ∂volume.prod volume
  apply (integral_pos_iff_support_of_nonneg (fun p =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gap_int s)).mpr
  have hc : Continuous (gapRow s) :=
    ((((symbol_cont s).comp continuous_fst).sub
      ((symbol_cont s).comp continuous_snd)).pow 2).mul
      (sineSquare_cont.comp (continuous_fst.sub continuous_snd))
  have ho : IsOpen (Function.support (gapRow s)) :=
    isClosed_singleton.isOpen_compl.preimage hc
  rw [← Measure.volume_eq_prod]
  apply ho.measure_pos volume
  refine ⟨(0,-(1/2)),?_⟩
  change (symbol s 0 - symbol s (-(1/2)))^2 *
    Real.sinc (Real.pi * (0 - -(1/2)))^2 ≠ 0
  rw [show Real.pi * (0 - -(1/2)) = Real.pi/2 by ring,
    Real.sinc_of_ne_zero (by positivity),Real.sin_pi_div_two]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (symbol_drop hs).ne'))
    (by positivity)

end RiemannResearch.Analysis.UnitProbe
