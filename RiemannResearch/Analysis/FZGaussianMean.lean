import RiemannResearch.Analysis.FZContinuousMoment
import RiemannResearch.Analysis.FZCriticalTwists
import Mathlib.Tactic

/-!
# A uniform Gaussian integral bound at every prescribed frequency
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def criticalDensity (α S : ℝ) (X : ℕ) (x : ℝ) :=
  Real.exp (-(x / (α * S)) ^ 2) * ‖taperProduct X (x / α)‖ ^ 2

theorem density_nonneg (α S : ℝ) (X : ℕ) (x : ℝ) : 0 ≤ criticalDensity α S X x := by
  unfold criticalDensity
  positivity

def shellWeight (n : ℕ) : ℝ := ((n : ℝ)+1)^3 * Real.exp (-(n : ℝ))

theorem shellWeight_summable : Summable shellWeight := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 3 (by norm_num : (0 : ℝ) < 1)).mul_right
    (Real.exp 1)
  have hi : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_right_cancel h
  refine (h.comp_injective hi).congr ?_
  intro n
  simp only [Function.comp_apply, shellWeight, Nat.cast_add, Nat.cast_one, neg_mul, one_mul,
    mul_assoc, ← Real.exp_add]
  ring_nf

/-- Nested symmetric windows allow one to keep the exact height exponent. -/
def shellTerm (α S : ℝ) (X n : ℕ) : ℝ → ℝ :=
  (Ioc (-(α * (((n : ℝ) + 1)*S))) (α * (((n : ℝ) + 1)*S))).indicator
    (fun x => Real.exp (-(n : ℝ)) * ‖taperProduct X (x / α)‖^2)

theorem shell_nonneg (α S : ℝ) (X n : ℕ) (x : ℝ) : 0 ≤ shellTerm α S X n x :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem density_le_shells {α S : ℝ} (ha : 0 < α) (hs : 0 < S) (X : ℕ) (x : ℝ) :
    criticalDensity α S X x ≤ ∑' n, shellTerm α S X n x := by
  let y := |x| / (α*S)
  let k := ⌊y⌋₊
  have hy : 0 ≤ y := by unfold y; positivity
  have hk : (k : ℝ) ≤ y := Nat.floor_le hy
  have hm : |x| < α * (((k : ℝ) + 1)*S) := by
    have h := (div_lt_iff₀ (show 0 < α*S by positivity)).mp (Nat.lt_floor_add_one y)
    unfold k
    linarith
  have he : (k : ℝ) ≤ (x/(α*S))^2 := by
    rw [← sq_abs, abs_div, abs_of_pos (by positivity : 0 < α*S)]
    change (k : ℝ) ≤ y^2
    by_cases h : k = 0
    · simp [h, sq_nonneg]
    have hh : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    nlinarith
  have hsum : Summable (fun n => shellTerm α S X n x) := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1)).mul_right
      (‖taperProduct X (x/α)‖^2)
    refine Summable.of_nonneg_of_le (fun n => shell_nonneg _ _ _ _ _) ?_ h
    intro n
    simp only [pow_zero, one_mul, neg_mul, shellTerm, indicator]
    split <;> first | exact le_rfl | positivity
  refine le_trans ?_ (hsum.le_tsum k fun n _ => shell_nonneg _ _ _ _ _)
  have hh : x ∈ Ioc (-(α * (((k : ℝ)+1)*S))) (α * (((k : ℝ)+1)*S)) :=
    ⟨(abs_lt.mp hm).1, (abs_lt.mp hm).2.le⟩
  rw [shellTerm, indicator_of_mem hh, criticalDensity]
  gcongr


theorem shell_integrable (α S : ℝ) (X n : ℕ) : Integrable (shellTerm α S X n) := by
  have h : Continuous (fun x : ℝ => Real.exp (-(n : ℝ)) * ‖taperProduct X (x/α)‖ ^ 2) :=
    continuous_const.mul (((critical_product_continuous X).comp
      (continuous_id.div_const α)).norm.pow 2)
  exact (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

theorem shell_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {α S : ℝ} {X : ℕ}, 0 < α → 2 ≤ S → 1 < X → (X : ℝ)^2 ≤ S →
      ∀ n : ℕ, (∫ x, shellTerm α S X n x) ≤
        C * α * S * (1 + Real.log S)^2 * (1 + Real.log X)^2 * shellWeight n := by
  obtain ⟨C,hc,hC⟩ := taper_mean_interval
  refine ⟨C, hc, ?_⟩
  intro α S X ha hs hx hX n
  let q := (n : ℝ) + 1
  have hq : 1 ≤ q := by unfold q; simp
  have hq' : 0 < q := by linarith
  have hs' : 0 < S := by linarith
  have hh := le_mul_of_one_le_left hs'.le hq
  have hl := Real.log_nonneg (by linarith : 1 ≤ S)
  have hlog : 1 + Real.log (q*S) ≤ q * (1 + Real.log S) := by
    rw [Real.log_mul hq'.ne' hs'.ne']
    nlinarith [Real.log_le_sub_one_of_pos hq']
  change (∫ x, (Ioc (-(α*(q*S))) (α*(q*S))).indicator
    (fun x => Real.exp (-(n : ℝ)) * ‖taperProduct X (x / α)‖^2) x) ≤ _
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self (by positivity : 0 ≤ α*(q*S))), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => ‖taperProduct X t‖^2) ha.ne',
    neg_div, mul_div_cancel_left₀ _ ha.ne', smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hC (hs.trans hh) hx (hX.trans hh)) ha.le)
    (Real.exp_nonneg _)).trans ?_
  calc
    _ ≤ Real.exp (-(n : ℝ)) * (α * (C * (q * S) * (q * (1 + Real.log S)) ^ 2 *
        (1 + Real.log X)^2)) := by
      have : 0 ≤ Real.log (q*S) := Real.log_nonneg (by linarith)
      gcongr
    _ = _ := by unfold shellWeight q; ring


theorem integrable_shell_sum {α S : ℝ} {X : ℕ}
    (h : Summable fun n => ∫ x, ‖shellTerm α S X n x‖) :
    Integrable (fun x => ∑' n, shellTerm α S X n x) := by
  by_contra hbad
  have hsum := hasSum_integral_of_summable_integral_norm (shell_integrable α S X) h
  rw [integral_undef hbad] at hsum
  have hpos : ∀ n, 0 ≤ ∫ x, shellTerm α S X n x :=
    fun n => integral_nonneg (shell_nonneg _ _ _ _)
  have hz (n : ℕ) : ∀ᵐ x, shellTerm α S X n x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (shell_nonneg _ _ _ _) (shell_integrable α S X n)).mp
    exact le_antisymm ((hsum.summable.le_tsum n fun i _ => hpos i).trans hsum.tsum_eq.le) (hpos n)
  apply hbad
  apply (integrable_zero _ _ _).congr
  filter_upwards [ae_all_iff.mpr hz] with x hx
  simp [hx]

theorem gaussian_taper_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α S : ℝ} {X : ℕ}, 0 < α → 2 ≤ S → 1 < X → (X : ℝ)^2 ≤ S →
      Integrable (criticalDensity α S X) ∧
      (∫ x, criticalDensity α S X x) ≤
        C * α * S * (1 + Real.log S)^2 * (1 + Real.log X)^2 := by
  obtain ⟨C,hc,hC⟩ := shell_moment
  have hp : 0 ≤ ∑' n, shellWeight n := tsum_nonneg fun n => by unfold shellWeight; positivity
  refine ⟨C * ∑' n, shellWeight n, mul_nonneg hc.le hp, ?_⟩
  intro α S X ha hs hx hX
  let A := C * α * S * (1 + Real.log S)^2 * (1 + Real.log X)^2
  have hs' : 0 < S := by linarith
  have he := shellWeight_summable.mul_left A
  have hn : Summable fun n => ∫ x, ‖shellTerm α S X n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) ?_ he
    intro n
    simp only [Real.norm_of_nonneg (shell_nonneg α S X n _)]
    exact hC ha hs hx hX n
  have hi := integrable_shell_sum hn
  have ht := hasSum_integral_of_summable_integral_norm (shell_integrable α S X) hn
  have hf : Continuous (criticalDensity α S X) := by
    exact (Real.continuous_exp.comp (by fun_prop :
      Continuous fun x : ℝ => -(x / (α * S)) ^ 2)).mul
      (((critical_product_continuous X).comp (continuous_id.div_const α)).norm.pow 2)
  have hle : criticalDensity α S X ≤ᵐ[volume] (fun x => ∑' n, shellTerm α S X n x) :=
    Eventually.of_forall (density_le_shells ha hs' X)
  have hi' := hi.mono' hf.aestronglyMeasurable (by
    simp only [Real.norm_of_nonneg (density_nonneg α S X _)]
    exact hle)
  refine ⟨hi', (integral_mono_ae hi' hi hle).trans ?_⟩
  rw [← ht.tsum_eq]
  refine (ht.summable.tsum_le_tsum (hC ha hs hx hX) he).trans_eq ?_
  rw [tsum_mul_left]
  ring

theorem criticalTwist_le_mass (α S : ℝ) (X : ℕ) (n : ℤ) :
    ‖criticalTwist α S X n‖ ≤ ∫ x, criticalDensity α S X x := by
  rw [criticalTwist_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have he (x : ℝ) : ‖Complex.exp (↑(-2 * π * x * n) * Complex.I) *
      (↑(criticalDensity α S X x) : ℂ)‖ = criticalDensity α S X x := by
    rw [norm_mul, Complex.norm_exp]
    simp [Real.norm_of_nonneg (density_nonneg α S X x)]
  exact integral_congr_ae (Eventually.of_forall he)

#print axioms gaussian_taper_mean


end RiemannResearch.Analysis.FZInterval
