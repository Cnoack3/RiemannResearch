import RiemannResearch.Analysis.GLSSAlternativeWeakDensity

/-!
# A one-sided central-bin criterion for horizontal multiplicity

Goldston, Lee, Schettler and Suriajaya, Parts I and II,
https://doi.org/10.1112/mtk.70127 and https://doi.org/10.1016/j.jnt.2026.05.010.
We remove genuinely different ordinates from the Part II central bin before
taking its upper bound. Both counting errors in the exact identity are retained.
-/

noncomputable section
open Filter Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GLSSAlternative
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Normalizing count used in the paper. -/
def binScale (T : ℝ) : ℝ := T * Real.log T / (2 * Real.pi)

/-- Central-bin density after deleting ordered pairs at different heights. -/
def correctedCentralBin (T : ℝ) : ℝ :=
  pairBinDensity T 0 - (unequalZeroBinCount T : ℝ) / binScale T

theorem correctedCentralBin_exact (T : ℝ) :
    correctedCentralBin T + (lowHeightCollision T : ℝ) / binScale T =
      (actualCollision T : ℝ) / binScale T := by
  have h : (pairBinCount T 0 : ℝ) + lowHeightCollision T =
      (actualCollision T : ℝ) + unequalZeroBinCount T := by
    exact_mod_cast zeroBin_collision_identity T
  unfold correctedCentralBin pairBinDensity binScale
  rw [← sub_div, ← add_div]
  congr 1
  linarith

theorem lowHeightCollision_density_zero :
    Tendsto (fun T : ℝ => (lowHeightCollision T : ℝ) / binScale T) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := eventually_lowHeightCollision_le
  have hu : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C)
  apply squeeze_zero' _ h hu
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact div_nonneg (Nat.cast_nonneg _) (div_nonneg
    (mul_nonneg (by linarith) (Real.log_nonneg hT.le)) (by positivity))

/-- The lower side of convergence holds unconditionally for the actual ordinates. -/
theorem correctedCentralBin_eventually_gt {a : ℝ} (ha : a < 1) :
    ∀ᶠ T : ℝ in atTop, a < correctedCentralBin T := by
  have ht : Tendsto (fun T : ℝ =>
      (Ncount 0 T : ℝ) / binScale T - (lowHeightCollision T : ℝ) / binScale T)
      atTop (𝓝 1) := by
    simpa only [sub_zero, binScale] using tendsto_count_div_mainTerm.sub lowHeightCollision_density_zero
  filter_upwards [ht.eventually (eventually_gt_nhds ha), eventually_gt_atTop (1 : ℝ)] with T h hT
  have hle : Ncount 0 T ≤ actualCollision T := by rw [actualCollision_eq_count_add_excess]; omega
  have hv : 0 ≤ binScale T := by
    unfold binScale
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hT.le)) (by positivity)
  have hcmp := div_le_div_of_nonneg_right (show (Ncount 0 T : ℝ) ≤ actualCollision T by exact_mod_cast hle) hv
  linarith only [h, hcmp, correctedCentralBin_exact T]

/-- All three GLSS count asymptotics are equivalent to one upper estimate.
No hypothesis on positive gaps is required. -/
theorem glss_counts_iff_correctedCentralBin_upper :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, correctedCentralBin T ≤ 1 + ε := by
  let V := binScale
  have hv : ∀ᶠ T : ℝ in atTop, V T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (div_pos (mul_pos (by linarith) (Real.log_pos hT)) (by positivity)).ne'
  have hn : (fun T : ℝ => (Ncount 0 T : ℝ)) ~[atTop] V :=
    isEquivalent_of_tendsto_one tendsto_count_div_mainTerm
  constructor
  · intro hall ε hε
    have hc : (fun T : ℝ => (actualCollision T : ℝ)) ~[atTop] V := by
      simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
        hall.horizontal.trans hn
    have ht := ((isEquivalent_iff_tendsto_one hv).mp hc).sub lowHeightCollision_density_zero
    have hc' : Tendsto correctedCentralBin atTop (𝓝 1) := by
      apply (show Tendsto (fun T : ℝ => (actualCollision T : ℝ) / V T -
        (lowHeightCollision T : ℝ) / binScale T) atTop (𝓝 1) by
          simpa only [Pi.div_apply, sub_zero] using ht).congr'
      filter_upwards with T
      dsimp only [V]
      linarith only [correctedCentralBin_exact T]
    exact (hc'.eventually_lt_const (show 1 < 1 + ε by linarith)).mono fun _ h => h.le
  · intro hup
    have ht : Tendsto correctedCentralBin atTop (𝓝 1) := by
      apply tendsto_order.2
      refine ⟨fun _ ha => correctedCentralBin_eventually_gt ha, ?_⟩
      intro b hb
      filter_upwards [hup ((b-1)/2) (by linarith)] with T hT
      linarith
    have hc : (fun T : ℝ => (actualCollision T : ℝ)) ~[atTop] V := by
      apply isEquivalent_of_tendsto_one
      change Tendsto (fun T : ℝ => (actualCollision T : ℝ) / binScale T) atTop (𝓝 1)
      have h := ht.add lowHeightCollision_density_zero
      simpa only [Pi.add_apply, correctedCentralBin_exact, add_zero] using h
    apply glss_counts_of_horizontal_multiplicity
    simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
      hc.trans hn.symm

/-- The three Part II errors can cancel. A single positive even width per
tolerance suffices, and unequal-height central pairs are charged explicitly. -/
theorem glss_counts_iff_one_sided_bin_balance :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
      ∀ᶠ T : ℝ in atTop,
        triangleRemainder T (2*m) - 2 * weightedBinError T (2*m) -
          halfBinRemainder T (2*m) + 1/4 ≤
          ((2*m : ℕ) : ℝ) * ((unequalZeroBinCount T : ℝ) / binScale T + ε) := by
  rw [glss_counts_iff_correctedCentralBin_upper]
  have he (T : ℝ) (m : ℕ) (hm : 0 < m) (ε : ℝ) :
      triangleRemainder T (2*m) - 2 * weightedBinError T (2*m) -
          halfBinRemainder T (2*m) + 1/4 ≤
          ((2*m : ℕ) : ℝ) * ((unequalZeroBinCount T : ℝ) / binScale T + ε) ↔
        correctedCentralBin T ≤ 1 + ε := by
    rw [← centralBin_balance_identity, mul_comm (((2*m : ℕ) : ℝ)),
      mul_le_mul_iff_of_pos_right (by exact_mod_cast (show 0 < 2*m by omega))]
    unfold correctedCentralBin
    constructor <;> intro h <;> linarith
  constructor
  · intro h ε hε
    exact ⟨1, by decide, (h ε hε).mono fun T hT => (he T 1 (by decide) ε).2 hT⟩
  · intro h ε hε
    obtain ⟨m, hm, hT⟩ := h ε hε
    exact hT.mono fun T h' => (he T m hm ε).1 h'

/-- A sufficient set of independently stated one-sided estimates. The
triangle needs an upper bound, the weighted adjacent-bin error a lower bound,
and the half-integer total only a lower bound to first order after crediting
unequal central pairs. Width is fixed before the cutoff grows. -/
theorem glss_counts_of_one_sided_components
    (h : ∀ η : ℝ, 0 < η → ∃ m : ℕ, 0 < m ∧ ∀ᶠ T : ℝ in atTop,
      let M := 2*m
      triangleRemainder T M ≤ η * (M : ℝ) ∧
        -(η * (M : ℝ)) ≤ 2 * weightedBinError T M ∧
        (1/2 - η - (unequalZeroBinCount T : ℝ) / binScale T) * (M : ℝ) ≤ halfBinSum T M) :
    GLSSCountAsymptotics := by
  apply glss_counts_iff_correctedCentralBin_upper.mpr
  intro ε hε
  obtain ⟨m,hm,hT⟩ := h (ε/3) (by positivity)
  filter_upwards [hT] with T ht
  obtain ⟨htr,had,hhalf⟩ := ht
  have hM : (0:ℝ) < ((2*m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  unfold triangleRemainder at htr
  unfold correctedCentralBin
  by_contra! hbad
  have hh := mul_lt_mul_of_pos_right hbad hM
  nlinarith only [htr,had,hhalf,hh]

end RiemannResearch.Analysis.GLSSAlternative
