import RiemannResearch.Analysis.FMZFractionalSobolev
import RiemannResearch.Analysis.FMZRealCriticalEndpoint
import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# Localization of the signed FMZ discrepancy at small frequencies

Source: §5 of the user-provided endpoint note for the punctured mass
condition. Here the order can be strictly lower. We keep the signed sum
on the punctured interval, allowing cancellation there. The complementary
error vanishes even for moving tests dominated by a single Fourier profile.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint

variable {d : ℕ}

theorem summable_of_sobolev {s : ℝ} (hs : 0 < s) {a : Mode d → ℂ}
    (ha : Summable (sobolevDensity s a)) : Summable fun k => ‖a k‖ := by
  simpa using summable_sobolev_moment hs ha

private theorem dominated_density {s : ℝ} {a b : Mode d → ℂ}
    (ha : Summable (sobolevDensity s a)) (hb : ∀ k, ‖b k‖ ≤ ‖a k‖) :
    Summable (sobolevDensity s b) ∧
    (∑' k, sobolevDensity s b k) ≤ ∑' k, sobolevDensity s a k := by
  have h (k) : sobolevDensity s b k ≤ sobolevDensity s a k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k) _) (by positivity)
  have h' := Summable.of_nonneg_of_le
    (fun k => show 0 ≤ sobolevDensity s b k by unfold sobolevDensity; positivity) h ha
  exact ⟨h', h'.tsum_le_tsum h ha⟩

private theorem dominated_clip (v : Mode d → ℝ) {a : Mode d → ℂ}
    (ha : Summable fun k => ‖a k‖) (b : ℝ → Mode d → ℂ)
    (hb : ∀ T k, ‖b T k‖ ≤ ‖a k‖) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T => clippedMass (b T) v c T) atTop (𝓝 0) := by
  have hf (k) : Tendsto (fun T : ℝ => ‖signedMode T (v k)‖) atTop (𝓝 0) := by
    simpa [signedMode] using ((ordinateMode_limit (v k)).sub_const (mainMode (v k))).norm
  have h (k) : Tendsto (fun T => ‖b T k‖ * min ‖signedMode T (v k)‖ c) atTop (𝓝 0) := by
    apply squeeze_zero (fun T => mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) hc))
      (fun T => mul_le_mul (hb T k) (min_le_left _ _) (le_min (norm_nonneg _) hc) (norm_nonneg _))
    simpa using (hf k).const_mul ‖a k‖
  have ht : Tendsto (fun T => clippedMass (b T) v c T) atTop (𝓝 (∑' _ : Mode d, (0:ℝ))) := by
    unfold clippedMass
    apply tendsto_tsum_of_dominated_convergence (ha.mul_right c) h
    filter_upwards with T k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) hc))]
    exact mul_le_mul (hb T k) (min_le_right _ _) (le_min (norm_nonneg _) hc) (norm_nonneg _)
  simpa using ht

/-- No small-divisor condition on the vector. Only the active coefficients
in the punctured window are required to vanish. -/
theorem fractional_off_window (α : Fin d → ℝ) {s : ℝ} (hs : 5 / 6 < s)
    {a : Mode d → ℂ} (ha : Summable (sobolevDensity s a))
    (b : ℝ → Mode d → ℂ) (hb : ∀ T k, ‖b T k‖ ≤ ‖a k‖)
    (hz : ∀ T k, 0 < |angularFrequency α k| →
      |angularFrequency α k| ≤ Real.exp (-(Real.log T / 4)) → b T k = 0) :
    Tendsto (fun T => signedError T (angularFrequency α) (b T)) atTop (𝓝 0) := by
  classical
  by_cases hα : ∃ i, α i ≠ 0
  · obtain ⟨i,hi⟩ := hα
    obtain ⟨q,hq,h⟩ := exists_between (lt_min hs (by norm_num : (5:ℝ)/6 < 1))
    obtain ⟨hqs,hq'⟩ := lt_min_iff.mp h
    let v := angularHom α
    let f := fun T => lowModes T (b T)
    have hfa (T k) : ‖f T k‖ ≤ ‖a k‖ := (lowModes_le T (b T) k).trans (hb T k)
    have hs' := summable_of_sobolev (show 0 < s by linarith) ha
    have hd T := dominated_density ha (hb T)
    have he : Tendsto (fun T => signedError T v (f T)) atTop (𝓝 0) := by
      refine moving_real_FMZ_limit ((2 * Real.pi) * ∑ j, |α j|) |(2 * Real.pi) * α i|
        (by positivity) (abs_pos.mpr (mul_ne_zero (by positivity) hi))
        (fun _ => α) (fun _ => i) f (Eventually.of_forall fun _ => le_rfl)
        (Eventually.of_forall fun _ => le_rfl) ?_ ?_ ?_ ?_
      · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL
        exact (lowModes_energy hqs.le hq'.le hL (hd T).1).1
      · exact fun _ hc => dominated_clip v hs' f hfa hc
      · apply tendsto_const_nhds.congr'
        filter_upwards with T
        have hz' : nearZeroMass v (fun k => ‖f T k‖) (Real.log T / 4) = 0 := by
          unfold nearZeroMass
          trans ∑' _ : Mode d, (0:ℝ)
          · apply tsum_congr
            intro k
            split_ifs with hk
            · simp [f, lowModes, hz T k hk.1 hk.2]
            · rfl
          · simp
        change 0 = Real.log T * nearZeroMass v (fun k => ‖f T k‖) _
        rw [hz', mul_zero]
      · have hr := (fractionalRate_zero hq).const_mul (Real.sqrt (∑' k, sobolevDensity s a k))
        rw [mul_zero] at hr
        apply squeeze_zero' _ _ hr
        · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hL
          unfold energyNorm criticalSignedRate
          positivity
        · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL
          have hL0 : 0 < Real.log T := by linarith
          exact (lowModes_rate hqs.le hq'.le hL (hd T).1).trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hd T).2)
              (by unfold fractionalRate; positivity))
    obtain ⟨C,hC,hcut⟩ := eventually_lowModes_error (d:=d) (q:=q) (by linarith)
    have hm := summable_sobolev_moment hqs ha
    have ht : Tendsto (fun T => signedError T v (b T) - signedError T v (f T)) atTop (𝓝 0) := by
      have hlim := ((fractionalRate_zero hq).const_mul C).mul_const (∑' k, ‖a k‖ * (1 + ‖k‖)^q)
      rw [mul_zero, zero_mul] at hlim
      apply squeeze_zero_norm' _ hlim
      filter_upwards [hcut, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hL
      have hm' := summable_sobolev_moment hqs (hd T).1
      exact (hT v _ hm').trans (mul_le_mul_of_nonneg_left
        (hm'.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hb T k) (by positivity)) hm)
        (by unfold fractionalRate; positivity))
    change Tendsto (fun T => signedError T v (b T)) atTop (𝓝 0)
    simpa only [sub_add_cancel, zero_add] using ht.add he
  · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using hα
    have hv (k : Mode d) : angularFrequency α k = 0 := by simp [angularFrequency, hzero]
    simp [signedError, hv, centeredOrbitTest, mainMode, orient, ActualZeroOrdinate.sum]

/-- The only residual that needs to be retained. The cutoff excludes all
exact relations and includes the outer boundary. -/
def smallSignedSum (T : ℝ) (v : Mode d → ℝ) (a : Mode d → ℂ) : ℂ :=
  ∑' k, if 0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4))
    then a k * signedMode T (v k) else 0

/-- Exact signed decomposition, followed by convergence of the complement.
Both the phases and the support of the tested coefficients can move. -/
theorem fractional_localization (α : Fin d → ℝ) {s : ℝ} (hs : 5 / 6 < s)
    {a : Mode d → ℂ} (ha : Summable (sobolevDensity s a))
    (b : ℝ → Mode d → ℂ) (hb : ∀ T k, ‖b T k‖ ≤ ‖a k‖) :
    Tendsto (fun T => signedError T (angularFrequency α) (b T) -
      smallSignedSum T (angularFrequency α) (b T)) atTop (𝓝 0) := by
  let v := angularFrequency α
  let f := fun T k => if 0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4)) then 0 else b T k
  have hf T k : ‖f T k‖ ≤ ‖a k‖ := by unfold f; split <;> simp [hb T k]
  have hz T k (h : 0 < |v k|) (h' : |v k| ≤ Real.exp (-(Real.log T / 4))) :
      f T k = 0 := if_pos (show 0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4)) from ⟨h,h'⟩)
  apply (fractional_off_window α hs ha f hf hz).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hs' : 0 < s := by linarith
  have hfb := summable_of_sobolev hs' (dominated_density ha (hf T)).1
  have hbb := summable_of_sobolev hs' (dominated_density ha (hb T)).1
  have hm := summable_signed_residual v (b T) hbb hT
  have h₁ : Summable (fun k => b T k * signedMode T (v k)) := by
    apply hm.of_norm_bounded
    intro k
    rw [norm_mul]
  have h₂ : Summable (fun k => if 0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4)) then b T k * signedMode T (v k) else 0) := by
    apply hm.of_norm_bounded
    intro k
    split <;> simp [norm_mul, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  rw [signedError_eq_tsum hT _ _ hfb, signedError_eq_tsum hT _ _ hbb]
  change _ = (∑' k, b T k * signedMode T (v k)) -
    ∑' k, if 0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4)) then b T k * signedMode T (v k) else 0
  rw [← h₁.tsum_sub h₂]
  apply tsum_congr
  intro k
  change f T k * signedMode T (v k) = _
  unfold f
  split <;> simp

/-- An individual signed test may cancel on the small-frequency interval.
No absolute mass condition is imposed in either direction. -/
theorem fractional_FMZ_iff_small_signed_sum (α : Fin d → ℝ) {s : ℝ} (hs : 5 / 6 < s)
    (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
      (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) ↔
    Tendsto (fun T => smallSignedSum T (angularFrequency α) a) atTop (𝓝 0) := by
  have h := fractional_localization α hs ha (fun _ => a) (fun _ _ => le_rfl)
  rw [← tendsto_sub_nhds_zero_iff]
  change Tendsto (fun T => signedError T (angularFrequency α) a) atTop (𝓝 0) ↔ _
  constructor
  · intro he
    simpa only [sub_sub_cancel, sub_zero] using he.sub h
  · intro he
    simpa only [sub_add_cancel, zero_add] using h.add he

/-- Absolute small-frequency mass suffices at the lower Sobolev order. -/
theorem fractional_FMZ_of_small_mass (α : Fin d → ℝ) {s : ℝ} (hs : 5 / 6 < s)
    (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a))
    (hm : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α)
      (fun k => ‖a k‖) X) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
      (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  apply (fractional_FMZ_iff_small_signed_sum α hs a ha).mpr
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  let c := 1 / (Real.pi * Real.exp 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have h := (hm.comp (Real.tendsto_log_atTop.atTop_div_const
    (by norm_num : (0:ℝ) < 4))).const_mul (4 * (N+c))
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL
  let v := angularFrequency α
  let X := Real.log T / 4
  have hs' := summable_of_sobolev (show 0 < s by linarith) ha
  have ht : Summable (fun k => if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then ‖a k‖ else 0) := by
    apply hs'.of_norm_bounded
    intro k
    split <;> simp
  change _ ≤ 4 * (N+c) * (X * nearZeroMass v (fun k => ‖a k‖) X)
  rw [← mul_assoc]
  unfold smallSignedSum nearZeroMass
  apply tsum_of_norm_bounded (ht.hasSum.mul_left _)
  intro k
  change ‖if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then a k * signedMode T (v k) else 0‖ ≤ _
  split_ifs
  · rw [norm_mul, mul_comm ‖a k‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hu := (norm_signedMode_le_raw T (v k)).trans
      (add_le_add (hcount T (v k) hT) (le_refl c))
    unfold X
    nlinarith only [hu, mul_nonneg hc (sub_nonneg.mpr hL)]
  · simp

end RiemannResearch.Analysis.GeneralFrequencyFMZ
