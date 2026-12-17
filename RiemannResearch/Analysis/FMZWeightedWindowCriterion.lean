import RiemannResearch.Analysis.FMZFractionalLocalization
import RiemannResearch.Analysis.FMZFractionalSobolev
import RiemannResearch.Analysis.FMZUniformMultiplier
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.PrimeTorusFourierDecay
import RiemannResearch.Analysis.FourierWeightedDuality
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# All-test criterion with nonradial Fourier weights

Generalization of §5 of the user-provided FMZ Sobolev endpoint note.
For necessity, apply uniform boundedness directly to the signed residual
rows of the weighted space. Sufficiency uses the fractional localization.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZQuantitativeEndpoint

variable {d : ℕ}

private theorem weighted_window_tail {ι : Type*} (v w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (hi : Summable fun k => (w k)⁻¹) {a : ι → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2 * w k) {C : ℝ}
    (hC : ∀ᶠ X : ℝ in atTop, X ^ 2 * nearZeroMass v (fun k => (w k)⁻¹) X ≤ C) :
    Tendsto (fun X : ℝ => X * nearZeroMass v (fun k => ‖a k‖) X) atTop (𝓝 0) := by
  classical
  let E := fun k => ‖a k‖ ^ 2 * w k
  have hn k : 0 ≤ E k := mul_nonneg (sq_nonneg _) (hw k).le
  have ht := (tendsto_nearZeroMass v E ha hn).sqrt.mul_const (Real.sqrt C)
  rw [Real.sqrt_zero, zero_mul] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    exact mul_nonneg hX (tsum_nonneg fun k => by split_ifs <;> positivity)
  filter_upwards [eventually_ge_atTop (0:ℝ),hC] with X hX hCX
  let P := fun k => 0 < |v k| ∧ |v k| ≤ Real.exp (-X)
  let f := fun k => if P k then ‖a k‖ else 0
  let q := fun k => if P k then X else 0
  have he k : (f k) ^ 2 * w k = if P k then E k else 0 := by
    dsimp [f,E]; split <;> simp
  have hg k : (q k) ^ 2 / w k = X ^ 2 * (if P k then (w k)⁻¹ else 0) := by
    dsimp [q]; split <;> simp [div_eq_mul_inv]
  have h₁ : Summable (fun k => (f k) ^ 2 * w k) := by
    apply ha.of_norm_bounded
    intro k
    rw [he]
    change _ ≤ E k
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg (hn k), hn]
  have h₂ : Summable (fun k => (q k) ^ 2 / w k) := by
    apply (hi.mul_left (X ^ 2)).of_norm_bounded
    intro k
    rw [hg]
    have hp := hw k
    split <;> simp [Real.norm_eq_abs, abs_of_pos hp, mul_nonneg (sq_nonneg _) (inv_pos.mpr hp).le]
  have h₃ k : f k * q k = X * (if P k then ‖a k‖ else 0) := by
    dsimp [f,q]; split <;> simp [mul_comm]
  have h := weighted_tsum_bound f q w hw (fun k => by rw [h₃]; split <;> positivity) h₁ h₂
  simp_rw [h₃, he, hg, tsum_mul_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCX) (Real.sqrt_nonneg _))

/-- Uniform boundedness for the actual signed rows. The necessity direction
requires only a summable inverse weight, with no growth or spacing condition. -/
theorem weighted_window_necessary {ι : Type*} (v w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (hi : Summable fun k => (w k)⁻¹)
    (hall : ∀ a : ι → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) →
      Tendsto (fun T => signedError T v a) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, X ^ 2 * nearZeroMass v (fun k => (w k)⁻¹) X ≤ C := by
  classical
  let H := lp (fun _ : ι => ℂ) 2
  let z := fun (X : ℝ) k => star (signedMode (Real.exp X) (v k)) / (Real.sqrt (w k) : ℂ)
  have hz (X k) : ‖z X k‖ ^ 2 = ‖signedMode (Real.exp X) (v k)‖ ^ 2 / w k := by
    dsimp only [z]
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hw k).le]
  have hs X := summable_signed_dual (Real.exp_pos X) v w hw hi
  let row (X : ℝ) : H := ⟨z X, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    have h : Summable fun k => ‖z X k‖ ^ (2:ℕ) := (hs X).congr fun k => (hz X k).symm
    simpa using h⟩
  let A := fun X => innerSL ℂ (row X)
  have hnorm (X) : ‖A X‖ ^ 2 = ∑' k, ‖signedMode (Real.exp X) (v k)‖ ^ 2 / w k := by
    dsimp only [A]
    rw [innerSL_apply_norm]
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (row X)
    have h' : ‖row X‖ ^ 2 = ∑' k, ‖z X k‖ ^ (2 : ℕ) := by simpa [row] using h
    simpa only [hz] using h'
  have he (x : H) : Tendsto (fun X => A X x) atTop (𝓝 0) := by
    let a := fun k => x k / (Real.sqrt (w k) : ℂ)
    have ha : Summable fun k => ‖a k‖ ^ 2 * w k := by
      have h : Summable fun k => ‖x k‖ ^ (2 : ℕ) := by
        simpa using (lp.memℓp x).summable (by norm_num)
      refine h.congr fun k => ?_
      dsimp only [a]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (hw k).le, div_mul_cancel₀ _ (hw k).ne']
    have hsum : Summable fun k => ‖a k‖ := by
      simpa using summable_norm_mul_of_weighted_energy a (fun _ => 1) w hw ha
        (by simpa [one_div] using hi)
    apply ((hall a ha).comp Real.tendsto_exp_atTop).congr'
    filter_upwards with X
    change signedError (Real.exp X) v a = innerSL ℂ (row X) x
    rw [signedError_eq_tsum (Real.exp_pos X) v a hsum, innerSL_apply_apply, lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    change a k * signedMode (Real.exp X) (v k) = inner ℂ (z X k) (x k)
    rw [RCLike.inner_apply]
    change a k * signedMode (Real.exp X) (v k) = x k * star (z X k)
    dsimp only [a,z]
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
    ring
  obtain ⟨c,hc,hlo⟩ := OrbitGram.signed_window_lower
  by_contra hbad
  have hex (n : ℕ) : ∃ X : ℝ, (n:ℝ) ≤ X ∧
      (n:ℝ) < X ^ 2 * nearZeroMass v (fun k => (w k)⁻¹) X := by
    by_contra! hn
    exact hbad ⟨n,eventually_atTop.2 ⟨n,hn⟩⟩
  choose X hx hbig using hex
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have hu : ∃ B : ℝ, ∀ n, ‖A (X n)‖ ≤ B := by
    apply banach_steinhaus
    intro x
    obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto _ ((he x).comp hXt).norm).bddAbove
    exact ⟨B, fun n => hB (Set.mem_range_self n)⟩
  obtain ⟨B,hB⟩ := hu
  have hn : ∀ᶠ n : ℕ in atTop, B ^ 2 / c ^ 2 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n,hm,hlarge⟩ := ((hXt.eventually hlo).and hn).exists
  have hX : 0 ≤ X n := (Nat.cast_nonneg n).trans (hx n)
  have hbound : c ^ 2 * ((X n) ^ 2 * nearZeroMass v (fun k => (w k)⁻¹) (X n)) ≤ ‖A (X n)‖ ^ 2 := by
    rw [hnorm, ← mul_assoc, nearZeroMass, ← tsum_mul_left]
    apply Real.tsum_le_of_sum_le
    · intro k
      change 0 ≤ c ^ 2 * (X n) ^ 2 *
        (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X n) then (w k)⁻¹ else 0)
      apply mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      split_ifs
      · exact (inv_pos.mpr (hw k)).le
      · exact le_rfl
    · intro t
      refine (Finset.sum_le_sum fun k _ => ?_).trans ((hs (X n)).sum_le_tsum t
        (fun k _ => div_nonneg (sq_nonneg _) (hw k).le))
      rw [div_eq_mul_inv]
      split_ifs with hk
      · rw [← mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc.le hX)
          (hm _ hk.1 hk.2) 2) (inv_nonneg.mpr (hw k).le)
      · rw [mul_zero]
        exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hw k).le)
  have hu' := hbound.trans (pow_le_pow_left₀ (norm_nonneg _) (hB n) 2)
  exact (not_lt_of_ge hu') (by
    rw [mul_comm (c ^ 2)]
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mp (hlarge.trans (hbig n)))

/-- A single arithmetic characterization for every test of finite weighted
energy. The weight may grow differently on every lattice ray. -/
theorem all_weighted_FMZ_iff (α : Fin d → ℝ) (w : Mode d → ℝ)
    {s : ℝ} (hs : 3 / 4 < s)
    (hw : ∀ k, (1 + ‖k‖) ^ ((d : ℝ) + 2 * s) ≤ w k) :
    (∀ a : Mode d → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) →
      Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
        (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, X ^ 2 *
      nearZeroMass (angularFrequency α) (fun k => (w k)⁻¹) X ≤ C := by
  have hp k : 0 < w k := lt_of_lt_of_le (show 0 < (1 + ‖k‖) ^ ((d : ℝ) + 2 * s) by positivity) (hw k)
  have hi : Summable fun k => (w k)⁻¹ := by
    have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
      (ι := Fin d) (-((d : ℝ) + 2 * s)) (by simp only [Fintype.card_fin]; linarith)
    apply Summable.of_nonneg_of_le (fun k => (inv_pos.mpr (hp k)).le) _ h
    intro k
    rw [Real.rpow_neg (by positivity)]
    exact (inv_le_inv₀ (hp k) (by positivity)).mpr (hw k)
  constructor
  · intro h
    exact weighted_window_necessary _ _ hp hi
      (fun a ha => tendsto_sub_nhds_zero_iff.mpr (h a ha))
  · rintro ⟨C,hC⟩ a ha
    apply fractional_FMZ_of_small_mass α hs a _ (weighted_window_tail _ _ hp hi ha hC)
    exact Summable.of_nonneg_of_le (fun k => by unfold sobolevDensity; positivity)
      (fun k => mul_le_mul_of_nonneg_left (hw k) (sq_nonneg _)) ha

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.all_weighted_FMZ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_weighted_FMZ_iff

end RiemannResearch.Analysis.GeneralFrequencyFMZ
