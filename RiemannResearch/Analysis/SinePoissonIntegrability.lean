import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson integrability for the ordinary sine process

Use integer translations of the unit count to integrate a summable
majorant. In particular the real-valued sums in the Laplace tests
converge almost surely for the repository's ordinary sine realization.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Analysis.PoissonWindow
open RiemannResearch.Probability.OrderedPalm XiOverlap

def sineCloud : Cloud Config ℤ where
  x := pos
  mass _ := 1
  one_le _ := le_rfl
  measurable := measurable_pos

private def cell (n : ℤ) (x : Config) :=
  ∑' i : ℤ, (Ioc (n:ℝ) (n+1)).indicator (fun _ => (1:ℝ≥0∞)) (pos x i)

private theorem cell_measurable (n : ℤ) : Measurable (cell n) :=
  Measurable.tsum fun i =>
    (measurable_const.indicator measurableSet_Ioc).comp (measurable_pos i)

private theorem cell_zero (x : Config) : cell 0 x = count x := by
  classical
  have hm (i : ℤ) : pos x i ∈ Ioc 0 1 ↔ i ∈ Finset.Ioc (0:ℤ) (count x) := by
    rw [Finset.mem_Ioc]
    constructor
    · intro h
      constructor
      · exact lt_of_not_ge fun hi => (not_lt_of_ge
          ((x.property.1.monotone hi).trans x.property.2.1)) h.1
      · exact le_of_not_gt fun hi => (not_lt_of_ge h.2)
          ((count_spec x).2.trans_le (x.property.1.monotone (by omega)))
    · intro h
      exact ⟨x.property.2.2.1.trans_le (x.property.1.monotone (by omega)),
        (x.property.1.monotone h.2).trans (count_spec x).1⟩
  unfold cell
  simp only [Int.cast_zero,zero_add]
  rw [tsum_eq_sum (s := Finset.Ioc (0:ℤ) (count x))
    (fun i hi => indicator_of_notMem (mt (hm i).mp hi) _)]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
    (fun i hi => indicator_of_mem ((hm i).mpr hi) _)]
  simp

private theorem cell_shift (n : ℤ) (x : Config) : cell n (advance x) = cell (n+1) x := by
  unfold cell
  rw [← (Equiv.addLeft (count x : ℤ)).tsum_eq
    (fun i => (Ioc ((n+1:ℤ):ℝ) (((n+1:ℤ):ℝ)+1)).indicator (fun _ => (1:ℝ≥0∞)) (pos x i))]
  apply tsum_congr
  intro i
  have hm : pos (advance x) i ∈ Ioc (n:ℝ) (n+1) ↔
      pos x ((count x : ℤ)+i) ∈ Ioc ((n+1:ℤ):ℝ) (((n+1:ℤ):ℝ)+1) := by
    change pos x ((count x : ℤ)+i) - 1 ∈ Ioc (n:ℝ) (n+1) ↔ _
    push_cast
    simp only [mem_Ioc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he : (Equiv.addLeft (count x : ℤ)) i = (count x : ℤ) + i := rfl
  simp only [indicator_apply,hm,he]

private theorem cell_mean {P : Measure Config} (hm : MeasurePreserving advance P P)
    (hc : (∫⁻ x, (count x : ℝ≥0∞) ∂P) = 1) (n : ℤ) :
    (∫⁻ x, cell n x ∂P) = 1 := by
  have h (k : ℤ) : (∫⁻ x, cell (k+1) x ∂P) = ∫⁻ x, cell k x ∂P := by
    simp_rw [← cell_shift]
    exact hm.lintegral_comp (cell_measurable k)
  induction n using Int.induction_on with
  | zero => simpa only [cell_zero] using hc
  | succ i ih => exact (h _).trans ih
  | pred i ih => exact (h _).symm.trans (by simpa using ih)

private theorem kernel_majorant (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ n : ℤ, ∀ y ∈ Ioc (n:ℝ) (n+1), K a (c-y) ≤ g n := by
  let D := 2 + (4*c^2+1) / a^2
  refine ⟨fun n => a*D * (1/((n:ℝ)+1/2)^2), ?_, ?_⟩
  · have h := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
    have he (x : ℝ) : |x| ^ (2:ℝ) = x^2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]
    simp_rw [he] at h
    exact h.mul_left _
  intro n y hy
  have hn : (n:ℝ)+1/2 ≠ 0 := by
    rcases le_or_gt 0 n with h|h
    · have h' : 0 ≤ (n:ℝ) := by exact_mod_cast h
      linarith
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
  have h₁ : ((n:ℝ)+1/2-y)^2 ≤ 1/4 := by nlinarith [hy.1,hy.2]
  have h₂ : 4*c^2 + 1 ≤ (4*c^2+1) / a^2 * (a^2+(c-y)^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a^2)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have h₃ : ((n:ℝ)+1/2)^2 ≤ D * (a^2+(c-y)^2) := by
    unfold D
    nlinarith [sq_nonneg (((n:ℝ)+1/2-y)-c),
      sq_nonneg ((c-y) + ((n:ℝ)+1/2-y) + c), sq_nonneg a]
  change K a (c-y) ≤ a*D * (1/((n:ℝ)+1/2)^2)
  rw [K, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₃ ha.le

theorem sine_finite {P : Measure Config} [IsProbabilityMeasure P] (hp : SineVoidLaw P)
    (hc : (∫⁻ x, (count x : ℝ≥0∞) ∂P) = 1) : sineCloud.finite P := by
  intro p
  induction p with
  | add p q ih jh =>
    filter_upwards [ih,jh] with x h₁ h₂
    simpa only [Probe.test,mul_add] using h₁.add h₂
  | atom c a w ha _ =>
    obtain ⟨g,hg,hbound⟩ := kernel_majorant c ha
    let G (n : ℤ) (x : Config) := ENNReal.ofReal (g n) * cell n x
    have hm (n : ℤ) : Measurable (G n) := measurable_const.mul (cell_measurable n)
    have hfin : (∫⁻ x, ∑' n, G n x ∂P) ≠ ∞ := by
      rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
      have he (n : ℤ) : (∫⁻ x, G n x ∂P) = ENNReal.ofReal (g n) := by
        rw [show G n = fun x => ENNReal.ofReal (g n) * cell n x from rfl,
          lintegral_const_mul _ (cell_measurable n),
          cell_mean hp.ergodic.toMeasurePreserving hc, mul_one]
      simp_rw [he]
      exact hg.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with x hx
    have hs : (∑' i, ENNReal.ofReal (K a (c-pos x i))) ≤ ∑' n, G n x := by
      simp only [G,cell,← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      apply ENNReal.tsum_le_tsum
      intro i
      let n := ⌈pos x i⌉ - 1
      have hi : pos x i ∈ Ioc (n:ℝ) (n+1) := by
        unfold n
        push_cast
        constructor <;> linarith [Int.ceil_lt_add_one (pos x i), Int.le_ceil (pos x i)]
      apply le_trans _ (ENNReal.le_tsum n)
      rw [indicator_of_mem hi,mul_one]
      exact ENNReal.ofReal_le_ofReal (hbound _ _ hi)
    have h := ENNReal.summable_toReal (hs.trans_lt hx).ne
    simp only [ENNReal.toReal_ofReal (K_pos ha _).le] at h
    simpa only [sineCloud,Probe.test,one_mul] using h.mul_left w

end RiemannResearch.Analysis.PoissonWindow
