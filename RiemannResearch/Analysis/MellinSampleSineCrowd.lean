import RiemannResearch.Analysis.MellinSampleSineCells
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.DistinctProbeProducts
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Superexponential crowd tails from unit-cell moments

The tangent inequality for exp combines cells without independence.
Each contribution is bounded by a summable weight times a cell count.
-/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace RiemannResearch.Analysis.MellinSampleTails
open RiemannResearch.Probability.OrderedPalm

def weighted (g : ℤ → ℝ) (z : Config) := ∑' n, ENNReal.ofReal (g n) * cell n z
def tilted (g : ℤ → ℝ) (s : ℝ) (z : Config) :=
  ∑' n, ENNReal.ofReal (g n) * ENNReal.ofReal (exp (s * hits n z))

theorem tilted_measurable (g : ℤ → ℝ) (s : ℝ) : Measurable (tilted g s) :=
  Measurable.tsum fun n => measurable_const.mul
    (measurable_const.mul (hits_measurable n)).exp.ennreal_ofReal

theorem weighted_finite {g : ℤ → ℝ} (hg : Summable g) :
    ∀ᵐ z ∂sineMeasure, weighted g z ≠ ∞ := by
  have hm (n : ℤ) : Measurable (fun z => ENNReal.ofReal (g n) * cell n z) :=
    measurable_const.mul (cell_measurable n)
  have hfin : (∫⁻ x, weighted g x ∂sineMeasure) ≠ ∞ := by
    unfold weighted
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    simp_rw [lintegral_const_mul _ (cell_measurable _),
      cell_mean ordinarySine_spec.1.ergodic.toMeasurePreserving ordinarySine_spec.2, mul_one]
    exact hg.tsum_ofReal_ne_top
  exact (ae_lt_top (Measurable.tsum hm) hfin).mono (fun _ h => h.ne)

theorem tilted_integral {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ n, 0 ≤ g n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      (∫⁻ z, tilted g s z ∂sineMeasure) ≤
        ENNReal.ofReal ((∑' i, g i) * (A * exp (exp s))) := by
  obtain ⟨A,hA,h⟩ := hits_mgf
  refine ⟨A,hA,?_⟩
  intro s hs
  have hm (n : ℤ) : Measurable (fun z => ENNReal.ofReal (exp (s*hits n z))) :=
    (measurable_const.mul (hits_measurable n)).exp.ennreal_ofReal
  have hm' (n : ℤ) : Measurable (fun z => ENNReal.ofReal (g n) *
      ENNReal.ofReal (exp (s*hits n z))) := measurable_const.mul (hm n)
  unfold tilted
  rw [lintegral_tsum (fun n => (hm' n).aemeasurable),
    ENNReal.ofReal_mul (tsum_nonneg hg'), ENNReal.ofReal_tsum_of_nonneg hg' hg,
    ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [lintegral_const_mul _ (hm n)]
  exact mul_le_mul_of_nonneg_left (h s hs n) (by positivity)

theorem weighted_event {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ n, 0 ≤ g n)
    (hw : 0 < ∑' i, g i) {s K : ℝ} (hs : 0 < s) (z : Config)
    (hf : ∀ n, cell n z ≠ ∞) (hx : weighted g z ≠ ∞)
    (hK₀ : 0 ≤ K) (hK : ENNReal.ofReal K ≤ weighted g z) :
    ENNReal.ofReal ((∑' i, g i) * exp (s*K/(∑' i, g i))) ≤ tilted g s z := by
  by_cases hy : tilted g s z = ∞
  · rw [hy]; exact le_top
  unfold weighted at hx hK
  unfold tilted at hy ⊢
  have ha := ENNReal.summable_toReal hx
  have hy' := ENNReal.summable_toReal hy
  have hk := ENNReal.toReal_mono hx hK
  rw [ENNReal.toReal_ofReal hK₀, ENNReal.tsum_toReal_eq
    (f := fun n => ENNReal.ofReal (g n) * cell n z)
    (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf n))] at hk
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg' _),
    ENNReal.toReal_ofReal (exp_pos _).le] at ha hy' hk
  apply (ENNReal.ofReal_le_ofReal (tangent_sum hg hg' ha hs hk hw hy')).trans
  unfold hits at hy' ⊢
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hg' i) (exp_pos _).le) hy']
  simp only [ENNReal.ofReal_mul (hg' _), le_refl]

theorem weighted_tail {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ n, 0 ≤ g n)
    (hw : 0 < ∑' i, g i) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
      sineMeasure.real {z | ENNReal.ofReal K ≤ weighted g z} ≤ C * exp (-a*(K*log K)) := by
  obtain ⟨A,hA,h⟩ := tilted_integral hg hg'
  let W := ∑' i, g i
  have hW : 0 < W := hw
  refine ⟨(A+1)*exp (1 + 2*W^2/W),1/(4*W),by positivity,by positivity,?_⟩
  intro K hK
  let s := log K / 2
  have hs : 0 < s := half_pos (log_pos (by linarith))
  let E := {z | ENNReal.ofReal K ≤ weighted g z}
  let L := W*exp (s*K/W)
  have he : E ≤ᵐ[sineMeasure] {z | ENNReal.ofReal L ≤ tilted g s z} := by
    filter_upwards [cell_finite, weighted_finite hg] with z hf hx hz
    exact weighted_event hg hg' hw hs z hf hx (by linarith) hz
  have hb := (mul_le_mul_of_nonneg_left (measure_mono_ae he)
      (show 0 ≤ ENNReal.ofReal L from zero_le)).trans ((mul_meas_ge_le_lintegral
      (tilted_measurable g s) _).trans (h s hs))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hL : 0 < L := by unfold L; positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofReal (mul_nonneg hw.le (mul_nonneg hA (exp_pos _).le))] at hu
  have hu' : sineMeasure.real E ≤ A * exp (exp s - s*K/W) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
    apply le_of_mul_le_mul_left _ hW
    change L * sineMeasure.real E ≤ W * (A * exp (exp s)) at hu
    exact (le_of_eq (by unfold L; ring : W * (sineMeasure.real E * exp (s*K/W)) =
      L * sineMeasure.real E)).trans hu
  have hv := chernoff_exponent (A := W) hW.le hW hK
  rw [div_self hW.ne', show log K / (2*W) * W = s by unfold s; field_simp,
    show log K / (2*W) * K = s*K/W by unfold s; field_simp] at hv
  refine hu'.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)


theorem ordinary_crowd (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    {g : ℤ → ℝ} (hg : Summable g) (hg' : ∀ n, 0 ≤ g n)
    (hw : 0 < ∑' i, g i) (hm : ∀ n : ℤ, ∀ t ∈ Ioc (n:ℝ) (n+1), f t ≤ g n) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
      sineMeasure.real {z | K < ∑' i, f (pos z i)} ≤ C * exp (-a*(K*log K)) := by
  obtain ⟨C,a,hC,ha,h⟩ := weighted_tail hg hg' hw
  refine ⟨C,a,hC,ha,?_⟩
  intro K hK
  apply le_trans _ (h K hK)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change K < ∑' i, f (pos z i) at hz
  have hs : Summable (fun i => f (pos z i)) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at hz
    linarith
  apply (ENNReal.ofReal_le_ofReal hz.le).trans
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => hf _) hs]
  simp only [weighted,cell,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro i
  let n := ⌈pos z i⌉ - 1
  have hi : pos z i ∈ Ioc (n:ℝ) (n+1) := by
    unfold n
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (pos z i), Int.le_ceil (pos z i)]
  apply le_trans _ (ENNReal.le_tsum n)
  rw [indicator_of_mem hi,mul_one]
  exact ENNReal.ofReal_le_ofReal (hm _ _ hi)

open UnitProbe

/-- Uniform over the translates in a fixed finite set of centers. -/
theorem ordinary_poisson_crowd (s : Finset Center) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
      sineMeasure.real {z | K < ∑' i, ∑ q ∈ s,
        1 / (π * (1 + (pos z i - loc q)^2))} ≤ C * exp (-a*(K*log K)) := by
  let u (n : ℤ) := 1 / ((n:ℝ)+1/2)^2
  let g (n : ℤ) := (((s.card:ℝ)+1)*6)*u n
  have hu : Summable u := by
    have h := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
    have he (x : ℝ) : |x| ^ (2:ℝ) = x^2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]
    simp_rw [he] at h
    exact h
  have hg : Summable g := hu.mul_left _
  have hg' (n : ℤ) : 0 ≤ g n := by unfold g u; positivity
  have hw : 0 < ∑' n, g n :=
    lt_of_lt_of_le (show 0 < g 0 by norm_num [g,u]; positivity) (hg.le_tsum 0 (fun n _ => hg' n))
  let f (t : ℝ) := ∑ q ∈ s, 1 / (π * (1 + (t - loc q)^2))
  refine ordinary_crowd f (fun t => Finset.sum_nonneg (fun _ _ => by positivity)) hg hg' hw ?_
  intro n t ht
  have hn : (n:ℝ)+1/2 ≠ 0 := by
    rcases le_or_gt 0 n with h|h
    · have h' : 0 ≤ (n:ℝ) := by exact_mod_cast h
      linarith
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
  have hb (q : Center) : 1 / (π * (1+(t-loc q)^2)) ≤ 6*u n := by
    have hl : 0 < loc q := by unfold loc; exact_mod_cast q.property.1
    have hh : loc q < 1 := by unfold loc; exact_mod_cast q.property.2
    have hm : |((n:ℝ)+1/2) - (t-loc q)| ≤ 3/2 := abs_le.mpr
      ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
    have hp := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at hp
    unfold u
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)+1/2-2*(t-loc q)), Real.pi_gt_three,
      mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg (t-loc q))]
  apply (Finset.sum_le_sum (s := s) (fun q _ => hb q)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold g
  linarith [show 0 ≤ u n by unfold u; positivity]

end RiemannResearch.Analysis.MellinSampleTails
