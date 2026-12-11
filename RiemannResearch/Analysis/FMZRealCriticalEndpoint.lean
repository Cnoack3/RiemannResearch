import RiemannResearch.Analysis.FMZRealAxisBlock
import RiemannResearch.Analysis.FMZRealUnconditional
import RiemannResearch.Analysis.FMZLogCriticalTests

/-! # A single FMZ estimate for moving real frequency vectors and moving tests -/
noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZQuantitativeEndpoint FMZCriticalSobolev

/-- The threshold and all constants precede the vector, the separated coordinate,
and the critical-energy test. The other coordinates may have arbitrary relations. -/
theorem eventually_uniform_moving_real_FMZ (d : ℕ) (M g : ℝ) (hM : 0 ≤ M) (hg : 0 < g) :
    ∃ b A C : ℝ, 0 ≤ b ∧ 0 ≤ A ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (α : Fin d → ℝ) (i : Fin d), (2*Real.pi)*∑ j, |α j| ≤ M →
      g ≤ |(2*Real.pi)*α i| → ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (angularHom α) a‖ ≤
        (clippedMass a (angularHom α) b T + (A*Real.log T) *
          nearZeroMass (angularHom α) (fun k => ‖a k‖) (Real.log T/4)) +
          (C*energyNorm a)*criticalSignedRate T := by
  classical
  obtain ⟨b,A,K,hb,hA,hK,hmode⟩ := eventually_signedMode_split_frequency
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  let F := K*M^2
  have hF : 0 ≤ F := mul_nonneg hK (sq_nonneg _)
  let b₀ := b+1/(Real.pi*Real.exp 1)
  have hb₀ : 1/(Real.pi*Real.exp 1) ≤ b₀ := by dsimp [b₀]; linarith
  have hbp : 0 ≤ b₀ := by dsimp [b₀]; positivity
  let C := axisConstant d*(N+b₀+50*F)
  refine ⟨b,A,C,hb,hA,mul_pos (axisConstant_pos _) (by positivity),?_⟩
  filter_upwards [hmode,eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_gt_atTop (-4*Real.log g)] with T hTmode hT hL hgT α i hα hgap a ha
  let v := angularHom α
  have has := summable_norm_of_energy ha
  let L := Real.log T
  let l := Real.log L
  let J := L/(16*l)
  let Q := F*l^2
  let Z := centralEnvelope v b (A*L) (L/4) T
  have hL0 : 0 < L := by change 2 ≤ L at hL; linarith
  have hl : 0 < l := Real.log_pos (show 1 < L by linarith)
  have hJ : 0 ≤ J := div_nonneg hL0.le (by positivity)
  have hQ : 0 ≤ Q := mul_nonneg hF (sq_nonneg _)
  have hgexp : Real.exp (-(L/4)) < g := by
    rw [← Real.exp_log hg]
    exact Real.exp_lt_exp.mpr (by change -4*Real.log g < L at hgT; linarith)
  have hZ (k) : 0 ≤ Z k := centralEnvelope_nonneg v hb (mul_nonneg hA hL0.le) _ _ _
  obtain ⟨hZs,hZeq⟩ := centralEnvelope_mass v a has (H:=A*L) hb (L/4) T
  change (∑' k, ‖a k‖*Z k) = clippedMass a v b T + (A*L)*nearZeroMass v (fun k => ‖a k‖) (L/4) at hZeq
  have hB (k : Mode d) : ‖signedMode T (v k)‖ ≤ Z k+(Q/L)*(1+‖k‖)^2 := by
    have h := hTmode (v k)
    change _ ≤ Z k + K*horizontalLogRate T*(min |v k| J)^2 at h
    have hr : min |v k| J ≤ M*(1+‖k‖) := (min_le_left _ _).trans
      (((angularFrequency_bound α k).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (by linarith) hM))
    have hs := pow_le_pow_left₀ (le_min (abs_nonneg _) hJ) hr 2
    apply h.trans
    apply add_le_add (le_refl _)
    have hrate : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) hL0.le
    exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hK hrate)).trans_eq (by
      dsimp only [horizontalLogRate,Q,F,L,l]; ring)
  have haxis (j : Mode d) (hj : ∃ n : ℤ, n ≠ 0 ∧ axisLine i n = j) :
      ‖rawMode T (v j)‖ ≤ b₀+(Q/L)*(1+‖j‖)^2 := by
    obtain ⟨n,hn,rfl⟩ := hj
    have hv : g ≤ |v (axisLine i n)| := by
      apply hgap.trans
      rw [show v (axisLine i n) = (n:ℝ)*((2*Real.pi)*α i) from angularHom_axis α i n,abs_mul (n:ℝ) ((2*Real.pi)*α i)]
      apply le_mul_of_one_le_left (abs_nonneg _)
      have hnabs : (0:ℤ) < |n| := abs_pos.mpr hn
      exact_mod_cast (show (1:ℤ) ≤ |n| by omega)
    have hz : v (axisLine i n) ≠ 0 := abs_pos.mp (hg.trans_le hv)
    have hd : ¬ (0 < |v (axisLine i n)| ∧ |v (axisLine i n)| ≤ Real.exp (-(L/4))) :=
      fun h => (not_le.mpr (hgexp.trans_le hv)) h.2
    have hzb : Z (axisLine i n) ≤ b := by
      dsimp only [Z,centralEnvelope]
      simp only [if_neg hd,add_zero]
      exact min_le_right _ _
    rw [rawMode_eq_of_ne hz T]
    exact (norm_add_le _ _).trans (by
      dsimp only [b₀]; linarith only [hB (axisLine i n),hzb,norm_mainMode_le (v (axisLine i n))])
  have h := real_axis_fifth v i hb₀ (show 0 < T by linarith)
    (show 1 ≤ L by linarith) hN.le hQ (hcount T 0 hT) haxis a ha Z hZ hZs hB
  rw [hZeq] at h
  apply h.trans
  apply add_le_add (le_refl _)
  have hcoef : N+b₀+50*Q ≤ (N+b₀+50*F)*(1+l^2) := by
    dsimp only [Q]; nlinarith only [hF,mul_nonneg (add_nonneg hN.le hbp) (sq_nonneg l)]
  have hden : 0 ≤ L^(1/5:ℝ) := Real.rpow_nonneg hL0.le _
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hcoef hden) (axisConstant_pos d).le)
    (show 0 ≤ energyNorm a from Real.sqrt_nonneg _)
  exact hx.trans_eq (by dsimp only [criticalSignedRate,C,L,l]; ring)


/-- A moving-test corollary. All three costs may vary with height, including
the actual clipped residual at the frequency vector used at that height. -/
theorem moving_real_FMZ_limit {d : ℕ} (M g : ℝ) (hM : 0 ≤ M) (hg : 0 < g)
    (α : ℝ → Fin d → ℝ) (i : ℝ → Fin d) (a : ℝ → Mode d → ℂ)
    (hα : ∀ᶠ T in atTop, (2*Real.pi)*∑ j, |α T j| ≤ M)
    (hgap : ∀ᶠ T in atTop, g ≤ |(2*Real.pi)*α T (i T)|)
    (ha : ∀ᶠ T in atTop, Summable (energy (a T)))
    (hcl : ∀ b : ℝ, 0 ≤ b → Tendsto (fun T => clippedMass (a T) (angularHom (α T)) b T) atTop (𝓝 0))
    (hnear : Tendsto (fun T => Real.log T * nearZeroMass (angularHom (α T)) (fun k => ‖a T k‖)
      (Real.log T/4)) atTop (𝓝 0))
    (hrate : Tendsto (fun T => energyNorm (a T)*criticalSignedRate T) atTop (𝓝 0)) :
    Tendsto (fun T => signedError T (angularHom (α T)) (a T)) atTop (𝓝 0) := by
  obtain ⟨b,A,C,hb,_,_,hbound⟩ := eventually_uniform_moving_real_FMZ d M g hM hg
  have hlim := ((hcl b hb).add (hnear.const_mul A)).add (hrate.const_mul C)
  simp only [mul_zero,add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hbound,hα,hgap,ha] with T hT hM' hg' ha'
  simpa only [mul_assoc] using hT (α T) (i T) hM' hg' (a T) ha'

/-- Every critical-energy test with an exponential floor on its active
nonconstant frequencies satisfies the actual signed FMZ limit. -/
theorem criticalSobolev_FMZ_floor_unconditional {d : ℕ} (α : Fin d → ℝ)
    (a : Mode d → ℂ) (he : Summable (energy a)) {A : ℝ} (hA : 0 ≤ A)
    (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      Real.exp (-(A*(1+‖k‖))) ≤ |angularFrequency α k|) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im) / (T:ℂ)) atTop
      (𝓝 (∑' k, a k*mainMode (angularFrequency α k))) := by
  exact criticalSobolev_FMZ_of_small_frequency_tail_unconditional α a he
    (critical_near_tail_of_exponential_floor α a he hA hfloor)

theorem criticalSobolev_FMZ_unconditional {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (henergy : Summable (FMZCriticalSobolev.energy a))
    (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      c * Real.exp (-(B * ‖k‖)) ≤ |angularFrequency α k|) :
    Tendsto (fun T : ℝ =>
      (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  refine criticalSobolev_FMZ_floor_unconditional α a henergy (A := B + |Real.log c|)
    (add_nonneg hB (abs_nonneg _)) ?_
  intro k hk hu
  calc
    _ ≤ Real.exp (Real.log c - B * ‖k‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hB, neg_abs_le (Real.log c),
        mul_nonneg (abs_nonneg (Real.log c)) (norm_nonneg k)]
    _ = c * Real.exp (-(B * ‖k‖)) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
    _ ≤ _ := hfloor k hk hu


/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.eventually_uniform_moving_real_FMZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_uniform_moving_real_FMZ

/-- The inverse-mass form of the published-input FMZ endpoint, with both
arithmetic providers discharged by the unconditional critical-test criterion. -/
theorem criticalSobolev_FMZ_of_small_inverse_mass_unconditional {d : ℕ} (α : Fin d → ℝ)
    {C : ℝ} (hC : ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass (angularFrequency α) X ≤ C)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
      (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T:ℂ)) atTop
      (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) :=
  (all_critical_tests_iff_small_inverse_mass_unconditional α).mpr ⟨C,hC⟩ a ha

end RiemannResearch.Analysis.GeneralFrequencyFMZ
