import RiemannResearch.Analysis.ActualLewkoBellottiBand

/-!
# A separate Bellotti-edge density estimate near unity

Ford, *Vinogradov's integral and bounds for the Riemann zeta function*,
Proc. London Math. Soc. 85 (2002), §1, consequence (iii), gives a
near-unity estimate with coefficient 58.05 and a fifteenth power of the
logarithm. The exponent of T is proportional to (1 − σ)^(3/2).
The density, Bellotti's bounded fixed window and the zero-free cap are
explicit source hypotheses here. The fixed window is selected before T.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Uniform multiplicity-counted near-unity input on positive heights.
The exponent is written as a square root times its radicand. -/
def NearUnityDensityHypothesis (σ₀ B p : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc σ₀ 1,
    rightInclusiveCount T σ ≤
      H * T ^ (B * Real.sqrt (1 - σ) * (1 - σ)) * (Real.log T) ^ p

/-- The effective density slope is at most B √(1 − b). Every larger
positive coefficient can pay for the full zero-free width on the fixed strip. -/
theorem rightInclusiveCount_nearUnity_full_bellotti_width {σ₀ B p b c : ℝ}
    (hB : 0 ≤ B) (hp : 0 < p) (hb : b ∈ Icc σ₀ 1)
    (hc : B * Real.sqrt (1 - b) < c)
    (hN : NearUnityDensityHypothesis σ₀ B p)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (bellottiAbscissa T - σ)) := by
  let m := c - B * Real.sqrt (1 - b)
  have hm : 0 < m := sub_pos.mpr hc
  have hcp : 0 < c := (mul_nonneg hB (Real.sqrt_nonneg _)).trans_lt hc
  let M := (c + 1) / m
  have hM : 0 < M := div_pos (by linarith only [hcp]) hm
  have hmM : m * M = c + 1 := by dsimp [M]; field_simp [hm.ne']
  obtain ⟨H, hH, hcount⟩ := hN
  obtain ⟨J, hJ, hedge⟩ := hw M hM
  refine ⟨max H J, hH.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hcount, hedge, hv, eventually_loglog_le_bellottiWidth p hp,
    eventually_gt_atTop (Real.exp 1)] with T hcountT hedgeT hzero hlog hT
  let L := Real.log T
  let w := 1 - bellottiAbscissa T
  have hTp : 0 < T := (Real.exp_pos _).trans hT
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hT.le
  have hLp : 0 < L := Real.log_pos (lt_of_le_of_lt
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) hT)
  have hlog' : p * Real.log L ≤ w * L := (div_le_iff₀ hLp).mp hlog
  intro σ hσ
  by_cases hz : bellottiAbscissa T ≤ σ
  · change rightInclusiveCount T (bellottiAbscissa T) = 0 at hzero
    exact ((rightInclusiveCount_antitone T hz).trans hzero.le).trans
      (mul_nonneg (hH.le.trans (le_max_left _ _)) (Real.rpow_nonneg hTp.le _))
  have hweight : 1 ≤ T ^ (c * (bellottiAbscissa T - σ)) :=
    Real.one_le_rpow hT1 (mul_nonneg hcp.le (sub_nonneg.mpr (lt_of_not_ge hz).le))
  by_cases he : 1 - M * w ≤ σ
  · have h := (rightInclusiveCount_antitone T he).trans hedgeT
    exact h.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hJ.le.trans (le_max_right _ _)) hweight))
  let x := 1 - σ
  have hx : 0 ≤ x := sub_nonneg.mpr hσ.2
  have hs : Real.sqrt x ≤ Real.sqrt (1 - b) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hσ.1 1)
  have hpow : B * Real.sqrt x * x ≤ (c - m) * x := by
    dsimp [m]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hB) hx
  have hpay := mul_le_mul_of_nonneg_left
    (show M * w ≤ x by dsimp [x]; linarith only [lt_of_not_ge he]) hm.le
  rw [← mul_assoc, hmM] at hpay
  have hcap : L * (B * Real.sqrt x * x) + Real.log L * p ≤
      L * (c * (bellottiAbscissa T - σ)) := by
    have h₁ := mul_le_mul_of_nonneg_left hpow hLp.le
    have h₂ := mul_le_mul_of_nonneg_left hpay hLp.le
    have heq : bellottiAbscissa T - σ = x - w := by dsimp [x, w]; ring
    rw [heq]
    linarith only [h₁, h₂, hlog']
  have h := hcountT σ ⟨hb.1.trans hσ.1, hσ.2⟩
  calc
    _ ≤ H * T ^ (B * Real.sqrt x * x) * L ^ p := h
    _ = H * Real.exp (L * (B * Real.sqrt x * x) + Real.log L * p) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLp]
      dsimp [L]
      ring
    _ ≤ (max H J) * Real.exp (L * (c * (bellottiAbscissa T - σ))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hcap)
        (Real.exp_pos _).le (hH.le.trans (le_max_left _ _))
    _ = _ := by rw [Real.rpow_def_of_pos hTp]

/-- Ford's numerical profile at b = 0.9999 permits density slope one.
It leaves a margin of one half for the weight a = 3/2. -/
theorem rightInclusiveCount_ford_one_full_bellotti_width
    (hN : NearUnityDensityHypothesis (9 / 10) (5805 / 100) 15)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (9999 / 10000 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ (1 * (bellottiAbscissa T - σ)) := by
  apply rightInclusiveCount_nearUnity_full_bellotti_width (by norm_num) (by norm_num)
    (by constructor <;> norm_num) _ hN hw hv
  rw [show 1 - (9999 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (1 / 100 : ℝ))]
  norm_num

end RiemannResearch.Analysis.ActualZeroOrdinate
