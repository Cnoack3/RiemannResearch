import RiemannResearch.Analysis.FMZSplitFrequencyTails

/-! # An unconditional logarithmic refinement of the critical Sobolev FMZ law -/
noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ

/-- Only the absolute frequency enters the extra logarithmic weight. -/
def logCriticalTest {ι : Type*} (a : ι → ℂ) (u : ι → ℝ) (i : ι) : ℂ :=
  ((1+Real.log (2+2*|u i|):ℝ):ℂ) * a i

private theorem logWeight_one_le (t : ℝ) : 1 ≤ 1+Real.log (2+2*|t|) := by
  have h := Real.log_nonneg (show 1 ≤ 2+2*|t| by linarith [abs_nonneg t])
  linarith

private theorem norm_logCriticalTest {ι : Type*} (a : ι → ℂ) (u : ι → ℝ) (i : ι) :
    ‖logCriticalTest a u i‖ = (1+Real.log (2+2*|u i|))*‖a i‖ := by
  rw [logCriticalTest,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (logWeight_one_le _))]

private theorem logCritical_energy_le {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (u : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) :
    FMZCriticalSobolev.energy a k ≤ FMZCriticalSobolev.energy (logCriticalTest a u) k := by
  have h := mul_le_mul_of_nonneg_right (logWeight_one_le (u k)) (norm_nonneg (a k))
  simp only [one_mul] at h
  unfold FMZCriticalSobolev.energy
  rw [norm_logCriticalTest]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

/-- At the critical Sobolev exponent, one additional frequency logarithm
suffices to remove all zeta-density premises. The small-frequency condition
retains only the arithmetic information about the given test. -/
theorem criticalSobolev_logWeighted_FMZ {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ)
    (hE : Summable (FMZCriticalSobolev.energy (logCriticalTest a (angularFrequency α))))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) x)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im) / (T:ℂ)) atTop
      (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  let u := angularFrequency α
  let b := logCriticalTest a u
  let w := fun k : Fin d → ℤ => |u k|
  let M₀ := (2*Real.pi)*∑ i, |α i|
  let M := 1+M₀
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hM : 0 < M := by dsimp [M]; linarith
  have hwu (k : Fin d → ℤ) : w k ≤ M*‖k‖ := (angularFrequency_bound α k).trans
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
  have haE := hE.of_nonneg_of_le (fun k => by unfold FMZCriticalSobolev.energy; positivity)
    (logCritical_energy_le a u)
  have ha := FMZCriticalSobolev.summable_norm_of_energy haE
  have hb := FMZCriticalSobolev.summable_norm_of_energy hE
  apply actual_FMZ_of_two_frequency_tails a u ha hsmall
  have hl := ((FMZCriticalSobolev.tendsto_radius_mul_tail hE).comp
    (tendsto_id.atTop_div_const hM)).const_mul M
  simp only [mul_zero] at hl
  have ht : Tendsto (fun x : ℝ => x * modeTail b (fun k => ‖k‖) (x/M)) atTop (𝓝 0) := by
    apply hl.congr'
    exact Eventually.of_forall fun x => by dsimp [Function.comp_def,b,u]; field_simp
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (modeTail_nonneg _ _ _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold modeTail
    rw [← tsum_mul_left]
    apply ((modeTail_summable ha w x).mul_left (Real.log (2*x))).tsum_le_tsum _
      (modeTail_summable hb (fun k => ‖k‖) (x/M))
    intro k
    by_cases hw : x < w k
    · have hr : x/M < ‖k‖ := (div_lt_iff₀ hM).mpr (by linarith only [hw,hwu k])
      rw [if_pos hw,if_pos hr,norm_logCriticalTest]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hlog := Real.log_le_log (by linarith : 0 < 2*x)
        (show 2*x ≤ 2+2*|u k| by change x < |u k| at hw; linarith)
      linarith
    · rw [if_neg hw,mul_zero]
      split_ifs <;> positivity

/-- The existing inverse-mass test supplies the arithmetic hypothesis
uniformly for every test in this logarithmically weighted class. -/
theorem criticalSobolev_logWeighted_FMZ_of_inverse_mass {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ)
    (hE : Summable (FMZCriticalSobolev.energy (logCriticalTest a (angularFrequency α))))
    {C : ℝ} (hC : ∀ x : ℝ, 1 ≤ x → x^2 * smallFrequencyInverseMass (angularFrequency α) x ≤ C) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im) / (T:ℂ)) atTop
      (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  apply criticalSobolev_logWeighted_FMZ α a hE
  apply small_frequency_tail_of_inverse_mass _ _ hC
  exact hE.of_nonneg_of_le (fun k => by unfold FMZCriticalSobolev.energy; positivity)
    (logCritical_energy_le a (angularFrequency α))

/-- A linear exponential floor converts critical Sobolev energy into the
required decay of the mass at very small nonzero modes. -/
theorem critical_near_tail_of_exponential_floor {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) (he : Summable (FMZCriticalSobolev.energy a))
    {A : ℝ} (hA : 0 ≤ A) (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      Real.exp (-(A*(1+‖k‖))) ≤ |angularFrequency α k|) :
    Tendsto (fun x : ℝ => x * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) x)
      atTop (𝓝 0) := by
  let u := angularFrequency α
  let B := 2*(A+1)
  have hB : 0 < B := by dsimp [B]; linarith
  have ha := FMZCriticalSobolev.summable_norm_of_energy he
  have hb := ((FMZCriticalSobolev.tendsto_radius_mul_tail he).comp
    (tendsto_id.atTop_div_const hB)).const_mul B
  simp only [mul_zero] at hb
  have ht : Tendsto (fun x : ℝ => x * modeTail a (fun k => ‖k‖) (x/B)) atTop (𝓝 0) := by
    apply hb.congr'
    exact Eventually.of_forall fun x => by dsimp [Function.comp_def]; field_simp
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply mul_nonneg hx
    apply tsum_nonneg
    intro k
    split_ifs <;> positivity
  · filter_upwards [eventually_gt_atTop B] with x hx
    apply mul_le_mul_of_nonneg_left _ (hB.trans hx).le
    let f := fun k => if 0 < |u k| ∧ |u k| ≤ Real.exp (-x) then ‖a k‖ else 0
    have hf : Summable f := by
      apply ha.of_norm_bounded
      intro k
      dsimp [f]; split_ifs <;> simp
    apply hf.tsum_le_tsum _ (modeTail_summable ha (fun k => ‖k‖) (x/B))
    intro k
    dsimp only [f]
    by_cases h : 0 < |u k| ∧ |u k| ≤ Real.exp (-x)
    · rw [if_pos h]
      by_cases hk : a k = 0
      · simp [hk]
      have hc := Real.exp_le_exp.mp ((hfloor k hk (abs_pos.mp h.1)).trans h.2)
      have hn : 1 < ‖k‖ := by
        by_contra! hnot
        have hh := mul_le_mul_of_nonneg_left hnot hA
        dsimp [B] at hx
        linarith only [hc,hh,hx]
      have hl : x/B < ‖k‖ := by
        apply (div_lt_iff₀ hB).mpr
        dsimp [B]
        nlinarith only [hc,hn,mul_nonneg hA (sub_nonneg.mpr hn.le)]
      rw [if_pos hl]
    · rw [if_neg h]
      split_ifs <;> positivity

/-- On an exponentially separated active spectrum the arithmetic tail is
automatic. The logarithmic energy is the sole Fourier regularity input. -/
theorem criticalSobolev_logWeighted_FMZ_of_exponential_floor {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ)
    (hE : Summable (FMZCriticalSobolev.energy (logCriticalTest a (angularFrequency α))))
    {A : ℝ} (hA : 0 ≤ A) (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      Real.exp (-(A*(1+‖k‖))) ≤ |angularFrequency α k|) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im) / (T:ℂ)) atTop
      (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  apply criticalSobolev_logWeighted_FMZ α a hE
  apply critical_near_tail_of_exponential_floor α a _ hA hfloor
  exact hE.of_nonneg_of_le (fun k => by unfold FMZCriticalSobolev.energy; positivity)
    (logCritical_energy_le a (angularFrequency α))

end RiemannResearch.Analysis.GeneralFrequencyFMZ
