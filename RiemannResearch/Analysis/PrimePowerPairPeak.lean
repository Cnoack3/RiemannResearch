import RiemannResearch.Analysis.PrimePowerLandauContour
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.FRZResonanceSaturation
import RiemannResearch.Analysis.MontgomeryHorizontalBessel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The two-sided prime-power peak for ordered pairs of zero occurrences

Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, Lemma 1 and (3.8), https://ford126.web.illinois.edu/wwwpapers/fz.pdf.
The compact-band contour bound is proved in `PrimePowerLandauContour`. The sharp
rate takes the published compact-interval specialization of (3.8) explicitly.
The unconditional Lean variant uses the repository's logarithmic horizontal rate.
Both estimates are uniform up to a fixed physical distance from the resonance.
-/

noncomputable section
open Complex Filter Zeta23
open scoped Topology ArithmeticFunction

namespace RiemannResearch.Analysis.ZeroOrdinate

/-- The full complex window, including its phase on either side of zero. -/
theorem resonanceWindow_eq_exp_sinc (s : ℝ) :
    resonanceWindow s = Complex.exp (((s / 2 : ℝ) : ℂ) * I) * (Real.sinc (s / 2) : ℂ) := by
  by_cases hs : s = 0
  · simp [hs]
  have hv : s / 2 ≠ 0 := div_ne_zero hs (by norm_num)
  let z : ℂ := (s : ℂ) / 2
  have hsz : (s : ℂ) = 2 * z := by dsimp [z]; ring
  have hzn : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hs) (by norm_num)
  rw [resonanceWindow_nonzero s hs, Real.sinc_of_ne_zero hv]
  simp only [Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_ofNat]
  change (cexp ((s : ℂ) * I) - 1) / ((s : ℂ) * I) = cexp (z * I) * (Complex.sin z / z)
  rw [hsz, Complex.sin, show 2 * z * I = z * I + z * I by ring, Complex.exp_add,
    neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero, Complex.I_ne_zero, hzn]
  ring_nf
  simp [Complex.I_sq]

end RiemannResearch.Analysis.ZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- A width strictly inside the two nearest-prime-power boundaries. One may take
`d` to be the minimum of `q-1` and half the nearest distinct prime-power distance. -/
def PrimePowerPeakBand (q : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∃ d : ℝ, 0 < d ∧ d ≤ (q : ℝ) - 1 ∧
    (∀ k : ℕ, IsPrimePow k → k ≠ q → 2 * d ≤ |(k : ℝ) - q|) ∧
    c < min (Real.log ((q : ℝ) / (q - d))) (Real.log (((q : ℝ) + d) / q))

private theorem PrimePowerPeakBand.gap {q : ℕ} {c : ℝ} (h : PrimePowerPeakBand q c) :
    0 < Real.log q - c ∧ ∃ g : ℝ, 0 < g ∧
      ∀ u ∈ Set.Icc (Real.log q - c) (Real.log q + c), ∀ k : ℕ, k ≠ q →
        mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k| := by
  obtain ⟨_, d, hd, hdq, hdist, hc⟩ := h
  have hq : (0 : ℝ) < q := by linarith
  have hlow : 0 < (q : ℝ) - d := by linarith
  have hhigh : 0 < (q : ℝ) + d := by linarith
  rw [Real.log_div hq.ne' hlow.ne', Real.log_div hhigh.ne' hq.ne', lt_min_iff] at hc
  have hlo := Real.log_nonneg (show 1 ≤ (q : ℝ) - d by linarith)
  refine ⟨by linarith [hc.1], min (Real.log q - c - Real.log (q - d))
    (Real.log (q + d) - (Real.log q + c)), lt_min (by linarith [hc.1]) (by linarith [hc.2]), ?_⟩
  intro u hu k hk hM
  have hΛ : (Λ k : ℝ) ≠ 0 := fun hz => hM (by simp [mangoldtSquareCoeff, hz])
  have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  have hkpos : (0 : ℝ) < k := by
    have hk0 : k ≠ 0 := by rintro rfl; simp at hΛ
    exact_mod_cast Nat.pos_of_ne_zero hk0
  have hdist' := hdist k hpp hk
  rcases le_total (k : ℝ) q with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist'
    have hlog := Real.log_le_log hkpos (show (k : ℝ) ≤ q - d by linarith)
    exact (min_le_left _ _).trans ((by linarith [hu.1] : Real.log q - c - Real.log (q - d) ≤
      u - Real.log k).trans (le_abs_self _))
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist'
    have hlog := Real.log_le_log hhigh (show (q : ℝ) + d ≤ k by linarith)
    exact (min_le_right _ _).trans ((by linarith [hu.2] : Real.log (q + d) - (Real.log q + c) ≤
      -(u - Real.log k)).trans (neg_le_abs _))

private theorem peak_shift_mem {q : ℕ} {c T s : ℝ} (hT : 0 < T) (hs : |s| ≤ c * T) :
    Real.log q + s / T ∈ Set.Icc (Real.log q - c) (Real.log q + c) := by
  have h := abs_le.mp ((by rwa [abs_div, abs_of_pos hT, div_le_iff₀ hT] : |s / T| ≤ c))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The signed frozen one-point main term. -/
def primePowerPeakMode (q : ℕ) (s : ℝ) : ℂ :=
  -(rationalLandauMain q 1 : ℂ) * resonanceWindow s

private theorem normalized_primePowerKernel (q : ℕ) (s T : ℝ) (hT : 0 < T) :
    primePowerLandauKernel q 0 T (Real.log q + s / T) / (T : ℂ) =
      -(Real.exp (3 * (s / T) / 2) : ℂ) * primePowerPeakMode q s := by
  have hq : rationalLandauMain q 1 =
      Real.exp (3 * Real.log q / 2) / (2 * Real.pi) * mangoldtSquareCoeff q := by
    simp [rationalLandauMain]
  rw [primePowerPeakMode, hq, primePowerLandauKernel, add_sub_cancel_left,
    show 3 * (Real.log q + s / T) / 2 = 3 * (s / T) / 2 + 3 * Real.log q / 2 by ring,
    Real.exp_add, ← normalized_kernel_inverse_height_gap T s hT.ne']
  push_cast
  ring

/-- Freezing the coefficient costs only inverse height, even for offsets of order T. -/
private theorem primePowerKernel_freeze (q : ℕ) {c T s : ℝ} (hT : 0 < T) (hs : |s| ≤ c * T) :
    ‖primePowerLandauKernel q 0 T (Real.log q + s / T) / (T : ℂ) + primePowerPeakMode q s‖ ≤
      (3 * Real.exp (3 * c / 2) * rationalLandauMain q 1) / T := by
  let v := 3 * (s / T) / 2
  have hv : |v| = 3 * |s| / (2 * T) := by
    dsimp [v]
    rw [abs_div, abs_mul, abs_div, abs_of_pos hT]
    norm_num
    ring
  have hvc : |v| ≤ 3 * c / 2 := by
    rw [hv, div_le_iff₀ (by positivity : 0 < 2 * T)]
    nlinarith only [hs]
  have hwin : |s| * ‖resonanceWindow s‖ ≤ 2 := by
    by_cases hz : s = 0
    · simp [hz]
    exact (le_div_iff₀' (abs_pos.mpr hz)).mp
      ((norm_resonanceWindow_le_min s hz).trans (min_le_right _ _))
  have hmain := rationalLandauMain_nonneg q 1
  rw [normalized_primePowerKernel q s T hT]
  change ‖-(Real.exp v : ℂ) * primePowerPeakMode q s + primePowerPeakMode q s‖ ≤ _
  rw [show - (Real.exp v : ℂ) * primePowerPeakMode q s + primePowerPeakMode q s =
    -((Real.exp v - 1 : ℝ) : ℂ) * primePowerPeakMode q s by push_cast; ring,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, primePowerPeakMode,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmain]
  have he := (MontgomeryHorizontalBessel.abs_exp_sub_one_le v).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvc) (abs_nonneg _))
  calc
    _ ≤ (|v| * Real.exp (3 * c / 2)) * (rationalLandauMain q 1 * ‖resonanceWindow s‖) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (3 * Real.exp (3 * c / 2) * rationalLandauMain q 1) / (2 * T) *
        (|s| * ‖resonanceWindow s‖) := by
      rw [hv]; ring
    _ ≤ _ := by
      calc
        _ ≤ (3 * Real.exp (3 * c / 2) * rationalLandauMain q 1) / (2 * T) * 2 := by gcongr
        _ = _ := by ring

/-- The centered complex-zero sum on the whole band, with its contour rate. -/
theorem eventually_landau_primePowerPeak {q : ℕ} {c : ℝ} (hc : PrimePowerPeakBand q c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, |s| ≤ c * T →
      ‖landauSum T (Real.log q + s / T) / (T : ℂ) - primePowerPeakMode q s‖ ≤
        C * (Real.log (T + 3) ^ 2 / T) := by
  obtain ⟨ha, g, hg, hsep⟩ := hc.gap
  obtain ⟨K, hK, hbound⟩ := exists_uniform_primePower_landau_bound q ha hg hsep
  let D := 3 * Real.exp (3 * c / 2) * rationalLandauMain q 1
  have hD : 0 ≤ D := by dsimp [D]; exact mul_nonneg (by positivity) (rationalLandauMain_nonneg q 1)
  refine ⟨K + D, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (9 : ℝ)] with T hT
  intro s hs
  have hTp : 0 < T := by linarith
  set u := Real.log q + s / T
  have hu := peak_shift_mem (q := q) hTp hs
  have hcont := hbound T u hT hu.1 hu.2
  have hlog : 1 ≤ Real.log (T + 3) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hDsq := le_mul_of_one_le_right hD (show 1 ≤ Real.log (T + 3) ^ 2 by nlinarith only [hlog])
  have hnorm : ‖(landauSum T u + primePowerLandauKernel q 0 T u) / (T : ℂ)‖ ≤
      K * Real.log (T + 3) ^ 2 / T := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp]
    exact div_le_div_of_nonneg_right hcont hTp.le
  calc
    _ = ‖(landauSum T u + primePowerLandauKernel q 0 T u) / (T : ℂ) -
          (primePowerLandauKernel q 0 T u / (T : ℂ) + primePowerPeakMode q s)‖ := by
            congr 1; ring
    _ ≤ K * Real.log (T + 3) ^ 2 / T + D / T :=
      (norm_sub_le _ _).trans (add_le_add hnorm (primePowerKernel_freeze q hTp hs))
    _ ≤ _ := by
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [hDsq]) hTp.le

/-- Compact-interval magnitude of the normalized ordinate/centered-zero difference.
At rate `1/log T` this is the estimate published in Ford--Zaharescu (3.8). -/
def CompactOrdinateTransfer (a b : ℝ) (r : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ u ∈ Set.Icc a b,
    ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤ B * r T

/-- The published (3.8), in physical log frequency, on its stated moving range.
The height threshold for the compact conclusion is independent of the frequency. -/
theorem compactOrdinateTransfer_of_fordZaharescu38 {a b : ℝ} (ha : 0 < a)
    (h38 : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      0 < 50 * (Real.log (Real.log T) / Real.log T) * u →
      50 * (Real.log (Real.log T) / Real.log T) * u < 1 →
      ‖ordinateSum T u - landauSum T u‖ ≤ K * (T * u ^ 2 / Real.log T)) :
    CompactOrdinateTransfer a b (fun T => 1 / Real.log T) := by
  obtain ⟨K, hK, h⟩ := h38
  have hz : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop)
  have hband := (hz.const_mul 50).mul_const b
  simp only [mul_zero, zero_mul] at hband
  refine ⟨K * (b ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [h, hband.eventually_lt_const zero_lt_one, eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with T hT hupper ht hll
  intro u hu
  have hpos := ha.trans_le hu.1
  have hl := Real.log_pos ht
  have ht0 : 0 < T := by linarith
  change 0 < Real.log (Real.log T) at hll
  have hd : 0 < 50 * (Real.log (Real.log T) / Real.log T) := by positivity
  have hsmall := (mul_le_mul_of_nonneg_left hu.2 hd.le).trans_lt hupper
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  calc
    _ ≤ K * (T * u ^ 2 / Real.log T) / T :=
      div_le_div_of_nonneg_right (hT u (mul_pos hd hpos) hsmall) ht0.le
    _ = K * u ^ 2 * (1 / Real.log T) := by field_simp
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_left₀ hpos.le hu.2 2).trans (by linarith)

private theorem compactTransfer_of_energy {a b : ℝ} (ha : 0 ≤ a) {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 ≤ r T)
    (h : Asymptotics.IsBigO atTop (fun T : ℝ => horizontalEnergy T / T) r) :
    CompactOrdinateTransfer a b r := by
  obtain ⟨K, hK⟩ := h.bound
  let W := b ^ 2 * Real.exp (b / 2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨W * (|K| + 1) + 1, by positivity, ?_⟩
  filter_upwards [hK, hr, eventually_gt_atTop (0 : ℝ)] with T hK hr hT
  intro u hu
  have hu0 := ha.trans hu.1
  have hE := div_nonneg (horizontalEnergy_nonneg T) hT.le
  change ‖horizontalEnergy T / T‖ ≤ K * ‖r T‖ at hK
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hE, abs_of_nonneg hr] at hK
  have hK' := hK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hr)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  calc
    _ ≤ (u ^ 2 * Real.exp (|u| / 2) * horizontalEnergy T) / T :=
      div_le_div_of_nonneg_right (ordinate_landau_error T u) hT.le
    _ = u ^ 2 * Real.exp (u / 2) * (horizontalEnergy T / T) := by rw [abs_of_nonneg hu0]; ring
    _ ≤ W * (|K| * r T) := by
      apply mul_le_mul _ hK' hE hW
      dsimp [W]; gcongr <;> exact hu.2
    _ ≤ _ := by nlinarith only [mul_nonneg hW hr, hr]

/-- A checked route to the compact form of (3.8) from any positive uniform
Selberg exponent. The density theorem is an explicit input to this version. -/
theorem compactOrdinateTransfer_of_uniformSelberg {a b v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hD : UniformSelbergDensity v) : CompactOrdinateTransfer a b (fun T => 1 / Real.log T) :=
  compactTransfer_of_energy ha
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hT => (one_div_pos.mpr (Real.log_pos hT)).le)
    (horizontalEnergy_div_height_isBigO_inv_log v hv hD)

private theorem eventually_peak_height_budget :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      0 < T ∧ 0 < Real.log T ∧ Real.log (T + 3) ^ 2 / T ≤ 1 / Real.log T ∧
      (Ncount 0 T : ℝ) / T ^ 2 ≤ D * (1 / Real.log T) ^ 2 := by
  obtain ⟨D, hD, hcount⟩ := exists_count_le_height_log
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (9 : ℝ),
    (shifted_log_pow_div_self_tendsto_zero 3).eventually_lt_const zero_lt_one] with T hT h3
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hle := Real.log_le_log ht (show T ≤ T + 3 by linarith)
  change Real.log (T + 3) ^ 3 / T < 1 at h3
  have h3' : Real.log (T + 3) ^ 3 ≤ T := by linarith [(div_lt_iff₀ ht).mp h3]
  have hL3 : Real.log T ^ 3 ≤ T := (pow_le_pow_left₀ hl.le hle 3).trans h3'
  refine ⟨ht, hl, ?_, ?_⟩
  · rw [div_le_div_iff₀ ht hl, one_mul]
    calc
      _ ≤ Real.log (T + 3) ^ 2 * Real.log (T + 3) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ ≤ T := by nlinarith only [h3']
  · calc
      _ ≤ D * T * Real.log T / T ^ 2 := div_le_div_of_nonneg_right (hcount T hT) (sq_nonneg _)
      _ = D * (Real.log T / T) := by field_simp
      _ ≤ D * (1 / Real.log T) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        rw [div_pow, one_pow, div_le_div_iff₀ ht (sq_pos_of_pos hl)]
        nlinarith only [hL3]

/-- The signed one-point profile inherits every compact transfer rate at least inverse log. -/
theorem eventually_ordinate_primePowerPeak_of_transfer {q : ℕ} {c : ℝ}
    (hc : PrimePowerPeakBand q c) {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 1 / Real.log T ≤ r T)
    (hF : CompactOrdinateTransfer (Real.log q - c) (Real.log q + c) r) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, |s| ≤ c * T →
      ‖ordinateSum T (Real.log q + s / T) / (T : ℂ) - primePowerPeakMode q s‖ ≤ E * r T := by
  obtain ⟨B, hB, ht⟩ := hF
  obtain ⟨A, hA, hC⟩ := eventually_landau_primePowerPeak hc
  obtain ⟨_, _, hb⟩ := eventually_peak_height_budget
  refine ⟨B + A, add_pos hB hA, ?_⟩
  filter_upwards [ht, hC, hb, hr] with T ht hC hb hr
  intro s hs
  let u := Real.log q + s / T
  have hh := ht u (peak_shift_mem hb.1 hs)
  have hh' := (hC s hs).trans (mul_le_mul_of_nonneg_left (hb.2.2.1.trans hr) hA.le)
  rw [add_mul]
  refine (le_of_eq (a := _) (b := ‖(ordinateSum T u - landauSum T u) / (T : ℂ) +
    (landauSum T u / (T : ℂ) - primePowerPeakMode q s)‖) (by congr 1; ring)).trans
      ((norm_add_le _ _).trans (add_le_add hh hh'))

private theorem peak_mode_norm (q : ℕ) (s : ℝ) :
    ‖primePowerPeakMode q s‖ = rationalLandauMain q 1 * |Real.sinc (s / 2)| := by
  simp [primePowerPeakMode, resonanceWindow_eq_exp_sinc, Complex.norm_exp,
    abs_of_nonneg (rationalLandauMain_nonneg q 1)]

/-- Exact normalization at any positive integral prime power. -/
theorem primePowerPeakMode_mul_star {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (s : ℝ) :
    primePowerPeakMode (p ^ b) s * star (primePowerPeakMode (p ^ b) s) =
      (((Real.log p) ^ 2 * Real.sinc (s / 2) ^ 2 / (4 * Real.pi ^ 2 * (p ^ b : ℕ)) : ℝ) : ℂ) := by
  have hq : 1 < p ^ b := Nat.one_lt_pow hb hp.one_lt
  have hM := rationalLandauMain_eq_vonMangoldt_div_sqrt (n := p ^ b) (m := 1) (by decide) hq
  simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one,
    ArithmeticFunction.vonMangoldt_apply_pow hb,
    ArithmeticFunction.vonMangoldt_apply_prime hp] at hM
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, ← Complex.sq_norm, peak_mode_norm, hM]
  congr 1
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p ^ b))
  rw [mul_pow, div_pow, mul_pow, sq_abs, hsq]
  ring

private theorem eventually_pair_peak_of_transfer {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    {c : ℝ} (hc : PrimePowerPeakBand (p ^ b) c) {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 1 / Real.log T ≤ r T)
    (hF : CompactOrdinateTransfer (Real.log (p ^ b : ℕ) - c) (Real.log (p ^ b : ℕ) + c) r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, |s| ≤ c * T →
      ‖distinctCopyDifferenceMode T (Real.log (p ^ b : ℕ) + s / T) / (T : ℂ) ^ 2 -
        (((Real.log p) ^ 2 * Real.sinc (s / 2) ^ 2 / (4 * Real.pi ^ 2 * (p ^ b : ℕ)) : ℝ) : ℂ)‖ ≤
        C * (|Real.sinc (s / 2)| * r T + (r T) ^ 2) := by
  let q := p ^ b
  let M := rationalLandauMain q 1
  have hM : 0 ≤ M := rationalLandauMain_nonneg q 1
  obtain ⟨E, hE, hmode⟩ := eventually_ordinate_primePowerPeak_of_transfer hc hr hF
  obtain ⟨D, hD, hbudget⟩ := eventually_peak_height_budget
  let C := 2 * E * M + E ^ 2 + D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmode, hbudget, hr] with T he ht hr
  intro s hs
  have hr0 := (one_div_pos.mpr ht.2.1).le.trans hr
  let u := Real.log q + s / T
  let z := primePowerPeakMode q s
  have hpair := distinctCopyDifferenceMode_error_bound T u ht.1 z
  rw [← primePowerPeakMode_mul_star hp hb s]
  have hab := he s hs
  have hdiag := ht.2.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (one_div_pos.mpr ht.2.1).le hr 2) hD.le)
  refine hpair.trans ((add_le_add (mul_le_mul hab (add_le_add (le_refl (2 * ‖z‖)) hab)
    (by positivity) (by positivity)) hdiag).trans ?_)
  rw [show ‖z‖ = M * |Real.sinc (s / 2)| from peak_mode_norm q s]
  have h1 : 2 * E * M ≤ C := by dsimp [C]; nlinarith only [sq_nonneg E, hD]
  have h2 : E ^ 2 + D ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hE.le hM]
  calc
    _ = (2 * E * M) * (|Real.sinc (s / 2)| * r T) + (E ^ 2 + D) * (r T) ^ 2 := by ring
    _ ≤ _ := by rw [mul_add]; gcongr

/-- Full two-sided sharp pair estimate from the compact form of FZ (3.8).
A single constant and height threshold cover all offsets in the band. -/
theorem eventually_primePowerPairPeak {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    {c : ℝ} (hc : PrimePowerPeakBand (p ^ b) c)
    (hFZ : CompactOrdinateTransfer (Real.log (p ^ b : ℕ) - c) (Real.log (p ^ b : ℕ) + c)
      (fun T => 1 / Real.log T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, |s| ≤ c * T →
      ‖distinctCopyDifferenceMode T (Real.log (p ^ b : ℕ) + s / T) / (T : ℂ) ^ 2 -
        (((Real.log p) ^ 2 * Real.sinc (s / 2) ^ 2 / (4 * Real.pi ^ 2 * (p ^ b : ℕ)) : ℝ) : ℂ)‖ ≤
        C * (|Real.sinc (s / 2)| / Real.log T + 1 / (Real.log T) ^ 2) := by
  simpa only [one_div, ← div_eq_mul_inv, inv_pow] using
    eventually_pair_peak_of_transfer hp hb hc (Eventually.of_forall fun _ => le_rfl) hFZ

/-- The quadratic error at every nonzero integer null, including moving integers. -/
theorem eventually_primePowerPairPeak_nulls {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    {c : ℝ} (hc : PrimePowerPeakBand (p ^ b) c)
    (hFZ : CompactOrdinateTransfer (Real.log (p ^ b : ℕ) - c) (Real.log (p ^ b : ℕ) + c)
      (fun T => 1 / Real.log T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 → |2 * Real.pi * k| ≤ c * T →
      ‖distinctCopyDifferenceMode T (Real.log (p ^ b : ℕ) + (2 * Real.pi * k) / T) / (T : ℂ) ^ 2‖ ≤
        C / (Real.log T) ^ 2 := by
  obtain ⟨C, hC, h⟩ := eventually_primePowerPairPeak hp hb hc hFZ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with T hT
  intro k hk hs
  have hz : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  simpa [show 2 * Real.pi * (k : ℝ) / 2 = k * Real.pi by ring, Real.sinc_of_ne_zero hz,
    Real.sin_int_mul_pi, div_eq_mul_inv] using hT (2 * Real.pi * k) hs

/-- Fully internal version with the repository's unconditional Cauchy-density rate. -/
theorem eventually_primePowerPairPeak_loglog {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    {c : ℝ} (hc : PrimePowerPeakBand (p ^ b) c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, |s| ≤ c * T →
      ‖distinctCopyDifferenceMode T (Real.log (p ^ b : ℕ) + s / T) / (T : ℂ) ^ 2 -
        (((Real.log p) ^ 2 * Real.sinc (s / 2) ^ 2 / (4 * Real.pi ^ 2 * (p ^ b : ℕ)) : ℝ) : ℂ)‖ ≤
        C * (|Real.sinc (s / 2)| * horizontalLogRate T + horizontalLogRate T ^ 2) := by
  have hr : ∀ᶠ T : ℝ in atTop, 1 / Real.log T ≤ horizontalLogRate T := by
    filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with T hT ht
    change 1 ≤ Real.log (Real.log T) at hT
    exact div_le_div_of_nonneg_right (by nlinarith only [hT]) (Real.log_pos ht).le
  have hr0 : ∀ᶠ T : ℝ in atTop, 0 ≤ horizontalLogRate T := by
    filter_upwards [hr, eventually_gt_atTop (1 : ℝ)] with T h ht
    exact (one_div_pos.mpr (Real.log_pos ht)).le.trans h
  exact eventually_pair_peak_of_transfer hp hb hc hr
    (compactTransfer_of_energy hc.gap.1.le hr0 horizontalEnergy_div_height_isBigO_loglog_sq_div_log)

/-- Every integer conductor at least two admits such a band. The definition also
allows larger widths when the neighboring prime powers are further away. -/
theorem exists_primePowerPeakBand {q : ℕ} (hq : 1 < q) : ∃ c, PrimePowerPeakBand q c := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  let d : ℝ := 1 / 2
  have hd : 0 < d := by norm_num [d]
  have hdq : d ≤ (q : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    dsimp [d]; linarith
  have h1 := Real.log_pos ((one_lt_div (show 0 < (q : ℝ) - d by linarith)).2
    (show (q : ℝ) - d < q by linarith))
  have h2 := Real.log_pos ((one_lt_div (show 0 < (q : ℝ) by linarith)).2
    (show (q : ℝ) < q + d by linarith))
  let w := min (Real.log ((q : ℝ) / (q - d))) (Real.log (((q : ℝ) + d) / q))
  have hw : 0 < w := lt_min h1 h2
  refine ⟨w / 2, half_pos hw, d, hd, hdq, ?_, half_lt_self hw⟩
  intro k _ hk
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k : ℝ) + 1 ≤ q := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (k : ℝ) - q ≤ 0)]
    dsimp [d]; linarith
  · have h' : (q : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - q)]
    dsimp [d]; linarith

/-- At every fixed signed offset the exact sinc-squared limit needs no external
transfer input. The shrinking diagonal contribution is already included. -/
theorem tendsto_primePowerPairPeak {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (s : ℝ) :
    Tendsto (fun T : ℝ => distinctCopyDifferenceMode T (Real.log (p ^ b : ℕ) + s / T) / (T : ℂ) ^ 2)
      atTop (𝓝 (((Real.log p) ^ 2 * Real.sinc (s / 2) ^ 2 /
        (4 * Real.pi ^ 2 * (p ^ b : ℕ)) : ℝ) : ℂ)) := by
  obtain ⟨c, hc⟩ := exists_primePowerPeakBand (Nat.one_lt_pow hb hp.one_lt)
  obtain ⟨C, _, h⟩ := eventually_primePowerPairPeak_loglog hp hb hc
  have hz := ((horizontalLogRate_tendsto_zero.const_mul |Real.sinc (s / 2)|).add
    (horizontalLogRate_tendsto_zero.pow 2)).const_mul C
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hz
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h, eventually_ge_atTop (|s| / c), hz.eventually_lt_const hε] with T hT hs hsmall
  rw [dist_eq_norm]
  exact (hT s ((div_le_iff₀' hc.1).mp hs)).trans_lt hsmall

/-- A fixed positive Montgomery frequency eventually lies above the entire compact band. -/
theorem eventually_montgomeryFrequency_above_primePowerBand {α : ℝ} (hα : 0 < α)
    (q : ℕ) (c : ℝ) : ∀ᶠ T : ℝ in atTop, Real.log q + c < α * Real.log T := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop ((Real.log q + c) / α)] with T hT
  exact (div_lt_iff₀' hα).mp hT

end RiemannResearch.Analysis.ActualZeroOrdinate
