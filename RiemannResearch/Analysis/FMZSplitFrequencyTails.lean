import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FourierWeakTail

/-!
# Two frequency tails for the unconditional signed FMZ law

For an absolutely summable family of real frequencies, separate the mass
near zero from the tail at infinity. The high-frequency bound uses the
unconditional horizontal comparison and the real Landau contour. It does
not depend on the arithmetic height of a presentation of a frequency.
The limiting coefficient is the signed Ford–Meng–Zaharescu coefficient
at each frequency (arXiv:1511.06814).
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZQuantitativeEndpoint

/-- A pointwise bound for the actual signed mode. The last term is capped
at the scale of the total number of occurrences divided by height. -/
theorem eventually_signedMode_split_frequency :
    ∃ b A K : ℝ, 0 ≤ b ∧ 0 ≤ A ∧ 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      let L := Real.log T
      let J := L / (16 * Real.log L)
      ‖signedMode T u‖ ≤ min ‖signedMode T u‖ b +
        (if 0 < |u| ∧ |u| ≤ Real.exp (-(L / 4)) then A * L else 0) +
        K * horizontalLogRate T * (min |u| J)^2 := by
  classical
  obtain ⟨C, D, hC, hD, hband⟩ := eventually_real_raw_window
  obtain ⟨N, hN, hcount⟩ := exists_normalized_ordinate_bound
  let c := 1 / (Real.pi * Real.exp 1)
  let b := C + c
  let A := N + c
  let K := max D (256*A)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 ≤ b := add_nonneg hC hc
  have hA : 0 ≤ A := add_nonneg hN.le hc
  have hK : 0 ≤ K := hD.le.trans (le_max_left _ _)
  refine ⟨b, A, K, hb, hA, hK, ?_⟩
  filter_upwards [hband, eventually_ge_atTop (9 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hs hT hlog hL1 u
  let L := Real.log T
  let J := L / (16 * Real.log L)
  change 1 ≤ Real.log L at hlog
  change 1 ≤ L at hL1
  change ‖signedMode T u‖ ≤ min ‖signedMode T u‖ b +
    (if 0 < |u| ∧ |u| ≤ Real.exp (-(L/4)) then A*L else 0) +
    K * horizontalLogRate T * (min |u| J)^2
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hlogpos := zero_lt_one.trans_le hlog
  have hrate : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) hL.le
  have hcap := mul_nonneg (mul_nonneg hK hrate) (sq_nonneg (min |u| J))
  have hclip := le_min (norm_nonneg (signedMode T u)) hb
  have htriv : ‖signedMode T u‖ ≤ A * L := by
    have hh := (norm_signedMode_le_raw T u).trans
      (add_le_add (hcount T u hT) (le_refl c))
    change ‖signedMode T u‖ ≤ N*L+c at hh
    dsimp only [A]
    nlinarith only [hh, mul_nonneg hc (sub_nonneg.mpr hL1)]
  by_cases hnear : 0 < |u| ∧ |u| ≤ Real.exp (-(L/4))
  · rw [if_pos hnear]
    linarith only [htriv, hcap, hclip]
  rw [if_neg hnear, add_zero]
  by_cases hz : u = 0
  · subst u
    have he : signedMode T 0 = 0 := by simp [signedMode, ordinateMode, mainMode, orient]
    rw [he, norm_zero, min_eq_left hb, zero_add]
    exact hcap
  by_cases hlow : |u| ≤ J
  · rw [min_eq_left hlow, sq_abs]
    have hj : J ≤ L/8 := by
      apply div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith only [hlog])
    have hj' : J = horizontalTailDecay T / 2 := by
      dsimp only [J,L,horizontalTailDecay]; ring
    have away : Real.exp (-(Real.log T)/4) ≤ |u| := by
      rw [neg_div]
      exact le_of_not_ge (fun h => hnear ⟨abs_pos.mpr hz, h⟩)
    have hh := (norm_signedMode_le_raw T u).trans
      (add_le_add (hs u away (hlow.trans hj) (hlow.trans_eq hj')) (le_refl c))
    rcases le_total ‖signedMode T u‖ b with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK hrate) (sq_nonneg u))
    · rw [min_eq_right h]
      have hd := mul_le_mul_of_nonneg_right (show D ≤ K from le_max_left _ _)
        (mul_nonneg hrate (sq_nonneg u))
      dsimp only [b]
      linarith only [hh, hd]
  · rw [min_eq_right (le_of_not_ge hlow)]
    have he : horizontalLogRate T * J^2 = L/256 := by
      change (Real.log L)^2/L * (L/(16*Real.log L))^2 = L/256
      field_simp <;> norm_num
    have hle := mul_le_mul_of_nonneg_right (show 256*A ≤ K from le_max_right _ _) hL.le
    rw [mul_assoc, he]
    linarith only [htriv, hclip, hle]

/-- Signed order-height convergence for arbitrary real frequencies. The two
hypotheses concern only the Fourier test. Zero-frequency atoms are centered
exactly, and no lattice rank or common prime support is required. -/
theorem actual_FMZ_of_two_frequency_tails {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable fun i => ‖a i‖)
    (hnear : Tendsto (fun x : ℝ => x * nearZeroMass u (fun i => ‖a i‖) x) atTop (𝓝 0))
    (hfar : Tendsto (fun x : ℝ => x * Real.log (2*x) *
      modeTail a (fun i => |u i|) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a u ρ.im) / (T:ℂ))
      atTop (𝓝 (∑' i, a i * mainMode (u i))) := by
  classical
  obtain ⟨b,A,K,hb,hA,hK,hm⟩ := eventually_signedMode_split_frequency
  let v := fun i => |u i|
  have hv (i) : 0 ≤ v i := abs_nonneg _
  have hcap := (capped_second_log_tail_tendsto a v ha hv hfar).comp Real.tendsto_log_atTop
  have hsmall := (hnear.comp (Real.tendsto_log_atTop.atTop_div_const
    (by norm_num : (0:ℝ)<4))).const_mul (4*A)
  have hn : Tendsto (fun T : ℝ => (A * Real.log T) *
      nearZeroMass u (fun i => ‖a i‖) (Real.log T/4)) atTop (𝓝 0) := by
    rw [mul_zero] at hsmall
    apply hsmall.congr'
    exact Eventually.of_forall fun T => by dsimp; ring
  have ht := ((clippedMass_tendsto_zero a u ha hb).add hn).add (hcap.const_mul K)
  simp only [add_zero,mul_zero] at ht
  have hbmain : Summable fun i => a i * mainMode (u i) := by
    apply (ha.mul_right (1 / (Real.pi * Real.exp 1))).of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mainMode_le _) (norm_nonneg _)
  have he : Tendsto (fun T : ℝ => ∑' i, a i * signedMode T (u i)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [hm, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT hlog hL
    let L := Real.log T
    let J := L / (16 * Real.log L)
    let H := A * L
    let X := L / 4
    let E := K * horizontalLogRate T
    have hJ : 0 ≤ J := div_nonneg hL.le (mul_nonneg (by norm_num) hlog.le)
    have hE : 0 ≤ E := mul_nonneg hK (div_nonneg (sq_nonneg _) hL.le)
    obtain ⟨hq,heq⟩ := centralEnvelope_mass u a ha (H:=H) hb X T
    have hs := capped_second_summable ha hv hJ
    have hsum := hq.hasSum.add (hs.hasSum.mul_left E)
    have bound (i : ι) : ‖a i * signedMode T (u i)‖ ≤
        ‖a i‖ * centralEnvelope u b H X T i + E * (‖a i‖ * (min (v i) J)^2) := by
      rw [norm_mul]
      calc
        _ ≤ ‖a i‖ * (centralEnvelope u b H X T i + E * (min (v i) J)^2) :=
          mul_le_mul_of_nonneg_left (hT (u i)) (norm_nonneg _)
        _ = _ := by ring
    have h := tsum_of_norm_bounded hsum bound
    rw [heq] at h
    exact h.trans_eq (by dsimp only [Function.comp_def, E, horizontalLogRate, L]; ring)
  have hz := he.add (tendsto_const_nhds (x:=∑' i, a i * mainMode (u i)))
  simp only [zero_add] at hz
  apply hz.congr'
  filter_upwards [eventually_ge_atTop (9:ℝ)] with T hT
  rw [centeredOrbitTest_exchange _ _ ha]
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  have hser : Summable fun i => a i * signedMode T (u i) := by
    apply (ha.mul_right (N * Real.log T + 1 / (Real.pi * Real.exp 1))).of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_signedMode_le_raw _ _).trans
      (add_le_add (hcount T (u i) hT) (le_refl _))) (norm_nonneg _)
  rw [← hser.tsum_add hbmain]
  apply tsum_congr
  intro i
  simp [signedMode, ← mul_add]

/-- In a bounded frequency band the upper tail vanishes eventually. Only
the mass at small nonzero frequencies needs a quantitative condition. -/
theorem actual_FMZ_bounded_frequencies {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) {B : ℝ}
    (hband : ∀ i, a i ≠ 0 → |u i| ≤ B)
    (hnear : Tendsto (fun x : ℝ => x * nearZeroMass u (fun i => ‖a i‖) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a u ρ.im) / (T:ℂ))
      atTop (𝓝 (∑' i, a i * mainMode (u i))) := by
  apply actual_FMZ_of_two_frequency_tails a u ha hnear
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop B] with x hx
  have he : modeTail a (fun i => |u i|) x = 0 := by
    unfold modeTail
    trans ∑' _ : ι, (0 : ℝ)
    · apply tsum_congr
      intro i
      by_cases hi : a i = 0
      · simp [hi]
      · simp [not_lt_of_ge ((hband i hi).trans hx)]
    · simp
  simp [he]

/-- Absolute summability alone suffices on any fixed compact frequency
annulus, allowing an additional exactly centered zero mode. -/
theorem actual_FMZ_compact_frequency_annulus {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) {δ B : ℝ} (hδ : 0 < δ)
    (hband : ∀ i, a i ≠ 0 → u i ≠ 0 → δ ≤ |u i| ∧ |u i| ≤ B) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a u ρ.im) / (T:ℂ))
      atTop (𝓝 (∑' i, a i * mainMode (u i))) := by
  apply actual_FMZ_bounded_frequencies a u ha (B:=max 0 B)
  · intro i hi
    by_cases h : u i = 0
    · simpa [h] using (le_max_left (0:ℝ) B)
    · exact ((hband i hi h).2).trans (le_max_right _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (-Real.log δ)] with x hx
  have he : Real.exp (-x) < δ := by
    calc
      _ < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  have hz : nearZeroMass u (fun i => ‖a i‖) x = 0 := by
    unfold nearZeroMass
    trans ∑' _ : ι, (0 : ℝ)
    · apply tsum_congr
      intro i
      by_cases hi : a i = 0
      · simp [hi]
      · split_ifs with h
        · exact False.elim ((he.trans_le (hband i hi (abs_pos.mp h.1)).1).not_ge h.2)
        · rfl
    · simp
  simp [hz]

end RiemannResearch.Analysis.GeneralFrequencyFMZ
