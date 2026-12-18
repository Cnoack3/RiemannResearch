import RiemannResearch.Analysis.HaarFMZGaussian
import RiemannResearch.Analysis.HaarFMZActualEnergy
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform half limit for the actual Gaussian Haar shortfalls

Source: Haar–FMZ shortfalls and dyadic prime weights, RH edition, pp. 2–3.
We refine the proofs of trace_small_of_RH and reading_close_of_energy
in GaussianPrimePowerTest and HaarFMZGaussian. The target is the shortfall
from the prime-square correction, distinct from the dyadic B(M) estimate.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HaarFMZEnergy
open ActualZeroOrdinate GaussianPrimePowerTest MontgomeryFormFactor

theorem trace_small_uniform (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → |trace k m| ≤ ε := by
  have hline :=
    (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mpr h
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)^2 / 4) atTop atTop from
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0 : ℝ) < 4))).const_mul 4
  simp only [Function.comp_def, mul_zero, pow_one] at hs
  filter_upwards [short_count, hs.eventually_lt_const hε] with k hn hk
  intro m hm
  let b := Real.exp (-((k:ℝ)^2 / 4))
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ha (c : Copies (2*(k:ℝ))) : |(heatAtom k c.1.1 ^ m).re| ≤ b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    have hz := c.1.2
    have hi := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
    have hu : ‖heatAtom k c.1.1‖ ≤ b := by
      rw [heatAtom_norm, hline _ _ hz]
      unfold b
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ c.1.1.im^2 by nlinarith)
        (sq_nonneg (k:ℝ))]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hu.trans hb))).trans hu
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies]
  have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  unfold b
  linarith only [mul_le_mul_of_nonneg_right hnr (Real.exp_pos (-((k:ℝ)^2 / 4))).le, hk, hε]

theorem reading_transfer {ε : ℝ} (hε : 0 ≤ ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {Y : ℝ}
    (hu : |energy (height Y) (limitY k m) (bell k m) -
      ∑ p ∈ primes (limitY k m), bell k m p * Real.log p| ≤ ε) :
    |reading Y k m - primeReading k m| ≤ ε := by
  have ha : 1 ≤ varianceScale k m := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
    exact one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hk')
  have hs : 1 ≤ Real.sqrt (Real.pi * varianceScale k m) := by
    apply Real.one_le_sqrt.mpr
    exact (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) ha)
  have hd : 1 ≤ Real.exp (center k m/2+varianceScale k m/16) := by
    apply Real.one_le_exp_iff.mpr
    unfold center varianceScale
    positivity
  let G := ∑ p ∈ primes (limitY k m), bell k m p * Real.log p
  have hdef : primeReading k m =
      (Real.exp (center k m + varianceScale k m/4) - G /
        Real.sqrt (Real.pi * varianceScale k m)) /
        Real.exp (center k m/2+varianceScale k m/16) := by
    simp only [primeReading,G,primes,bell,center,varianceScale,limitY]
    simp only [mul_comm (Real.log _)]
  rw [hdef]
  simp only [reading]
  rw [← sub_div,sub_sub_sub_cancel_left,← sub_div,abs_div,abs_div,
    abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
  refine (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr ?_
  refine le_trans ?_ (le_mul_of_one_le_right hε hd)
  refine (div_le_iff₀ (zero_lt_one.trans_le hs)).mpr ?_
  exact hu.trans (le_mul_of_one_le_right hε hs)

theorem reading_transfer_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ Y : ℝ, limitY k m ≤ Y →
    |reading Y k m - primeReading k m| ≤ ε := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp energy_uniform
  filter_upwards [eventually_gt_atTop (0 : ℕ),limitY_large.eventually_ge_atTop B,
    limitY_large.eventually_ge_atTop (3 * weightCap / ε),
    limitY_large.eventually_ge_atTop 1] with k hk h1 h2 h3 m hm Y hY
  have hf := (limitY_mono k (show 1 ≤ m from hm)).trans hY
  have hy : 1 ≤ Y := h3.trans hf
  have hu : |energy (height Y) (limitY k m) (bell k m) -
      ∑ p ∈ primes (limitY k m), bell k m p * Real.log p| ≤ ε := by
    have hi := hB Y (h1.trans hf) (limitY k m) (h3.trans (limitY_mono k hm)) hY
      (bell k m) (fun p _ => bell_mem k m p)
    refine hi.trans ((div_le_iff₀ (by positivity : 0 < Y ^ 2)).mpr ?_)
    have hb := (div_le_iff₀ hε).mp (h2.trans hf)
    have hy2 := le_self_pow₀ hy (by decide : 2 ≠ 0)
    linarith [mul_le_mul_of_nonneg_left hy2 hε.le]
  exact reading_transfer hε.le hk hm hu

theorem reading_half (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ Y : ℝ, limitY k m ≤ Y →
      |reading Y k m - 1 / 2| ≤ ε := by
  have h := (by positivity : 0 < ε / 4)
  filter_upwards [trace_small_uniform rh h, centered_primeReading_uniform h,
    reading_transfer_uniform h] with k ht hp he m hm Y hy
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp (ht m hm)
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hp m hm)
  obtain ⟨he₁, he₂⟩ := abs_le.mp (he m hm Y hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The observation height may vary with the order and with the scale.
There is no bound on the length of the block of positive orders. -/
theorem block_half (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ I : Finset ℕ, ∀ Y : ℕ → ℝ,
      (∀ m ∈ I, 0 < m ∧ limitY k m ≤ Y m) →
      |(∑ m ∈ I, max (reading (Y m) k m) 0) - I.card * (1 / 2 : ℝ)| ≤ I.card * ε := by
  filter_upwards [reading_half rh hε] with k h I Y hI
  have hc (z : ℝ) : (I.card : ℝ) * z = ∑ _m ∈ I, z := by simp
  rw [hc, hc ε, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro m hm
  obtain ⟨h1, h2⟩ := hI m hm
  obtain ⟨hl, hu⟩ := abs_le.mp (h m h1 (Y m) h2)
  rw [abs_le]
  constructor
  · linarith [le_max_left (reading (Y m) k m) 0]
  · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

theorem deficit_half_uniform (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ Y : ℝ, limitY k k ≤ Y →
      |totalDeficit k Y - (k:ℝ) / 2| ≤ (k:ℝ) * ε := by
  filter_upwards [block_half rh hε] with k hb Y hY
  have he := hb (Finset.Icc 1 k) (fun _ => Y) fun m hm =>
    ⟨(Finset.mem_Icc.mp hm).1, (limitY_mono k (Finset.mem_Icc.mp hm).2).trans hY⟩
  simpa only [totalDeficit, Nat.card_Icc, Nat.add_sub_cancel, mul_one_div] using he

theorem deficit_average (rh : RiemannHypothesis) (Y : ℕ → ℝ)
    (hy : ∀ᶠ k in atTop, limitY k k ≤ Y k) :
    Tendsto (fun k : ℕ => totalDeficit k (Y k) / (k:ℝ)) atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hy, eventually_gt_atTop 0, deficit_half_uniform rh (half_pos hε)]
    with k hY hk he
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [Real.dist_eq, show totalDeficit k (Y k) / (k:ℝ) - 1/2 =
    (totalDeficit k (Y k) - (k:ℝ) / 2) / (k:ℝ) by field_simp, abs_div, abs_of_pos hp,
    div_lt_iff₀ hp]
  linarith [he (Y k) hY, mul_pos hε hp]

/-- info: 'RiemannResearch.Analysis.HaarFMZEnergy.reading_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reading_half

/-- info: 'RiemannResearch.Analysis.HaarFMZEnergy.block_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_half

/-- info: 'RiemannResearch.Analysis.HaarFMZEnergy.deficit_half_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deficit_half_uniform

/-- info: 'RiemannResearch.Analysis.HaarFMZEnergy.deficit_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deficit_average

end RiemannResearch.Analysis.HaarFMZEnergy
