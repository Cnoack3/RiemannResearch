import RiemannResearch.Analysis.SineWindowVariance
import RiemannResearch.RH.MellinWindowTraceDefect
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance

/-!
# Count moment obstructions for Pareto Mellin occupations

First and second factorial moments of a continuum DPP, when supplied,
determine its count variance. Two-window covariances force the local
occupation deficit to disappear in a projection-process limit with
vanishing exterior covariance. The windows and occupations can both move.
-/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency MellinSpectralMass PositiveOccupations
open RiemannResearch.Analysis

/-- The part of the local expected count carried by occupations at most
one minus epsilon. Zero occupations automatically carry zero weight. -/
def lowOccupationMass (θ : ℕ → ℝ) (B : Set ℝ) (ε : ℝ) : ℝ :=
  ∑' j, if θ j ≤ 1 - ε then θ j * localMellinModeMass B j else 0

theorem lowOccupationMass_le_noise (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∀ j, θ j ≤ 1) (B : Set ℝ) (ε : ℝ)
    (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    ε * lowOccupationMass θ B ε ≤ windowNoise θ B := by
  classical
  let f (j : ℕ) := if θ j ≤ 1 - ε then θ j * localMellinModeMass B j else 0
  have hp (j : ℕ) : 0 ≤ θ j * localMellinModeMass B j :=
    mul_nonneg (h0 j) (localMellinModeMass_nonneg B j)
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun j => by dsimp [f]; split <;> first | exact hp j | exact le_rfl)
    (fun j => by dsimp [f]; split <;> first | exact le_rfl | exact hp j) hloc
  change ε * (∑' j, f j) ≤ _
  rw [← tsum_mul_left]
  apply (hs.mul_left ε).tsum_le_tsum _ (windowNoise_hasSum θ h0 h1 B hloc).summable
  intro j
  dsimp [f]
  split
  · rename_i hj
    calc
      _ ≤ (1 - θ j) * (θ j * localMellinModeMass B j) :=
        mul_le_mul_of_nonneg_right (by linarith) (hp j)
      _ = _ := by ring
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (h0 j) (sub_nonneg.mpr (h1 j))) (localMellinModeMass_nonneg B j)

theorem cap_le_trace_defect {ι : Type*} (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∀ j, θ j ≤ 1) {c : ℝ} (hc : ∀ j, θ j ≤ c) (B : Set ℝ)
    (hB : MeasurableSet B) (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    (1 - c) * windowIntensity θ B ≤ windowIntensity θ B - crossEnergy θ h0 h1 B B b := by
  have h := lowOccupationMass_le_noise θ h0 h1 B (1 - c) hloc
  have he : lowOccupationMass θ B (1 - c) = windowIntensity θ B := by
    unfold lowOccupationMass windowIntensity
    simp only [sub_sub_cancel, if_pos (hc _)]
  rw [he] at h
  rw [crossWindow_trace_balance θ h0 h1 B B hB b hloc]
  exact h.trans (le_add_of_nonneg_right (tsum_nonneg (fun _ => sq_nonneg _)))

/-- Counts whose first and second factorial moments come from the window
correlations have the claimed variance. No continuum law is postulated. -/
theorem count_variance_of_factorial_moments {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P)
    (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j))
    (hmean : (∫ x, X x ∂P) = windowIntensity θ B)
    (hfac : (∫ x, X x * (X x - 1) ∂P) =
      windowIntensity θ B ^ 2 - crossEnergy θ h0 h1 B B b) :
    variance X P = windowNoise θ B + crossEnergy θ h0 h1 B Bᶜ b := by
  have he (x : Ω) : X x * (X x - 1) = X x ^ 2 - X x := by ring
  simp_rw [he] at hfac
  rw [integral_sub hX.integrable_sq (hX.integrable (by norm_num)), hmean] at hfac
  rw [← crossWindow_trace_balance θ h0 h1 B B hB b hloc, variance_eq_sub hX, hmean]
  change (∫ x, X x ^ 2 ∂P) - _ = _
  linarith

/-- For nested counts, the distinct-pair statistic is X * Y - X.
Its factorial moment and the two intensities determine the covariance
under the supplied law. -/
theorem nested_count_covariance_of_factorial_moments {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B D : Set ℝ) (hD : MeasurableSet D) (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j))
    (hmeanB : (∫ x, X x ∂P) = windowIntensity θ B)
    (hmeanD : (∫ x, Y x ∂P) = windowIntensity θ D)
    (hfac : (∫ x, X x * Y x - X x ∂P) =
      windowIntensity θ B * windowIntensity θ D - crossEnergy θ h0 h1 B D b) :
    covariance X Y P = windowNoise θ B + crossEnergy θ h0 h1 B Dᶜ b := by
  change (∫ x, (X * Y) x - X x ∂P) = _ at hfac
  rw [integral_sub (hX.integrable_mul hY) (hX.integrable (by norm_num)), hmeanB] at hfac
  rw [← crossWindow_trace_balance θ h0 h1 B D hD b hloc, covariance_eq_sub hX hY,
    hmeanB, hmeanD]
  linarith only [hfac]

/-- The harmonic operator has globally square-summable occupations.
The deficit from Poisson variance is at most the Basel sum, on every window. -/
theorem harmonic_trace_defect_lower {ι : Type*} (B : Set ℝ) (hB : MeasurableSet B)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (b : HilbertBasis ι ℂ (WindowSpace B)) :
    harmonicLocalMass B - Real.pi ^ 2 / 6 ≤ harmonicLocalMass B -
      crossEnergy harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
        harmonicOccupation_le_one B B b := by
  let h0 := fun j => (harmonicOccupation_pos j).le
  have hs := harmonic_local_mass_summable B
  have hmass (j : ℕ) : localMellinModeMass B j ≤ 1 := by
    rw [← restricted_vector_sq]
    have h := (restriction B).le_opNorm (vector j)
    rw [vector_orthonormal.norm_eq_one j, mul_one] at h
    have hh := h.trans (restriction_norm_le_one B)
    nlinarith [norm_nonneg (restriction B (vector j))]
  have hz : HasSum (fun j => harmonicOccupation j ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa [harmonicOccupation, div_pow] using h
  have hle : windowIntensity (fun j => harmonicOccupation j ^ 2) B ≤ Real.pi ^ 2 / 6 := by
    rw [← hz.tsum_eq]
    apply (windowSquare_summable _ h0 harmonicOccupation_le_one B hs).tsum_le_tsum _ hz.summable
    intro j
    exact (mul_le_mul_of_nonneg_left (hmass j) (sq_nonneg _)).trans_eq (mul_one _)
  have ht := crossWindow_trace_balance _ h0 harmonicOccupation_le_one B B hB b hs
  have hn := (windowNoise_hasSum _ h0 harmonicOccupation_le_one B hs).tsum_eq
  have hp : 0 ≤ crossEnergy harmonicOccupation h0 harmonicOccupation_le_one B Bᶜ b :=
    tsum_nonneg (fun _ => sq_nonneg _)
  change windowIntensity harmonicOccupation B - _ ≤ windowIntensity harmonicOccupation B - _
  change windowNoise harmonicOccupation B = _ at hn
  linarith

/-- The harmonic variance floor already separates the unfolded length four. -/
theorem harmonic_four_witness : SineWindowVariance.countVariance 4 < 4 - Real.pi ^ 2 / 6 := by
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h := SineWindowVariance.countVariance_le_log (by norm_num : (1 : ℝ) ≤ 4)
  have hpi := Real.pi_gt_three
  have hup := Real.pi_lt_d2
  have hlow : 8 < Real.pi ^ 2 := by nlinarith
  have hc : 2 / Real.pi ^ 2 < 1 / 4 :=
    (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2 (by linarith)
  have hlog' : (2 / Real.pi ^ 2) * (1 + Real.log 4) ≤ (2 / Real.pi ^ 2) * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htop : Real.pi ^ 2 < 12 :=
    (pow_le_pow_left₀ Real.pi_pos.le hup.le 2).trans_lt (by norm_num)
  calc
    _ ≤ 1 + (2 / Real.pi ^ 2) * 4 := h.trans (add_le_add_right hlog' 1)
    _ < 2 := by linarith only [hc]
    _ < _ := by linarith only [htop]

/-- One fixed interval precludes moment convergence to sine under a uniform
cap. Both the scaling of the window and the occupation schedule may vary. -/
theorem cap_excludes_sine_moments {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (mean var : ℕ → ℝ) (hcap : ∀ᶠ n in atTop, (1 - c) * mean n ≤ var n)
    (hmean : Tendsto mean atTop (𝓝 ((2 / (1 - c)) ^ 2))) :
    ¬ Tendsto var atTop (𝓝 (SineWindowVariance.countVariance ((2 / (1 - c)) ^ 2))) := by
  intro hv
  exact (SineWindowVariance.cap_witness hc0 hc).not_ge
    (le_of_tendsto_of_tendsto (hmean.const_mul (1 - c)) hv hcap)

/-- The intrinsic defect on a fixed unfolded window is forced to zero if
the nested covariance limits vanish as the outer box exhausts the line. -/
theorem windowNoise_tendsto_zero_of_nested {ι : ℕ → Type*}
    (θ : ℕ → ℕ → ℝ) (h0 : ∀ n j, 0 ≤ θ n j) (h1 : ∀ n j, θ n j ≤ 1)
    (B : ℕ → Set ℝ) (D : ℕ → ℕ → Set ℝ) (hD : ∀ k n, MeasurableSet (D k n))
    (b : (n : ℕ) → HilbertBasis (ι n) ℂ (WindowSpace (B n)))
    (hloc : ∀ n, Summable (fun j => θ n j * localMellinModeMass (B n) j))
    (v : ℕ → ℝ) (hcov : ∀ k, Tendsto (fun n => windowIntensity (θ n) (B n) -
      crossEnergy (θ n) (h0 n) (h1 n) (B n) (D k n) (b n)) atTop (𝓝 (v k)))
    (hexhaust : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => windowNoise (θ n) (B n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Filter.Eventually.of_forall fun n => hx.trans_le (tsum_nonneg fun j =>
      mul_nonneg (mul_nonneg (h0 n j) (sub_nonneg.mpr (h1 n j)))
        (localMellinModeMass_nonneg (B n) j))
  · intro x hx
    obtain ⟨k, hk⟩ := (hexhaust.eventually_lt_const hx).exists
    filter_upwards [(hcov k).eventually_lt_const hk] with n hn
    rw [crossWindow_trace_balance _ (h0 n) (h1 n) _ _ (hD k n) (b n) (hloc n)] at hn
    have hp : 0 ≤ crossEnergy (θ n) (h0 n) (h1 n) (B n) (D k n)ᶜ (b n) :=
      tsum_nonneg (fun _ => sq_nonneg _)
    linarith only [hn, hp]

/-- Occupations below any fixed threshold separated from one carry vanishing local mass. -/
theorem lowOccupationMass_tendsto_zero_of_nested {ι : ℕ → Type*}
    (θ : ℕ → ℕ → ℝ) (h0 : ∀ n j, 0 ≤ θ n j) (h1 : ∀ n j, θ n j ≤ 1)
    (B : ℕ → Set ℝ) (D : ℕ → ℕ → Set ℝ) (hD : ∀ k n, MeasurableSet (D k n))
    (b : (n : ℕ) → HilbertBasis (ι n) ℂ (WindowSpace (B n)))
    (hloc : ∀ n, Summable (fun j => θ n j * localMellinModeMass (B n) j))
    (v : ℕ → ℝ) (hcov : ∀ k, Tendsto (fun n => windowIntensity (θ n) (B n) -
      crossEnergy (θ n) (h0 n) (h1 n) (B n) (D k n) (b n)) atTop (𝓝 (v k)))
    (hexhaust : Tendsto v atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => lowOccupationMass (θ n) (B n) ε) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Filter.Eventually.of_forall fun n => hx.trans_le (tsum_nonneg (fun j =>
      by split <;> first | exact mul_nonneg (h0 n j) (localMellinModeMass_nonneg (B n) j)
                         | exact le_rfl))
  · intro x hx
    have hn := windowNoise_tendsto_zero_of_nested θ h0 h1 B D hD b hloc v hcov hexhaust
    filter_upwards [hn.eventually_lt_const (mul_pos hε hx)] with n hn
    exact (mul_lt_mul_iff_right₀ hε).mp
      (lt_of_le_of_lt (lowOccupationMass_le_noise (θ n) (h0 n) (h1 n) (B n) ε (hloc n)) hn)

/-- For an actual sine covariance target the exhaustion bound comes from
the sine kernel itself. Inner and outer windows are the pullbacks of the
fixed unfolded windows by the same chart at each index. -/
theorem lowOccupationMass_tendsto_zero_of_sine_covariance {ι : ℕ → Type*}
    (θ : ℕ → ℕ → ℝ) (h0 : ∀ n j, 0 ≤ θ n j) (h1 : ∀ n j, θ n j ≤ 1)
    (B : ℕ → Set ℝ) (D : ℕ → ℕ → Set ℝ) (hD : ∀ k n, MeasurableSet (D k n))
    (b : (n : ℕ) → HilbertBasis (ι n) ℂ (WindowSpace (B n)))
    (hloc : ∀ n, Summable (fun j => θ n j * localMellinModeMass (B n) j))
    {u v : ℝ} (huv : u ≤ v)
    (hcov : ∀ k : ℕ, Tendsto (fun n => windowIntensity (θ n) (B n) -
      crossEnergy (θ n) (h0 n) (h1 n) (B n) (D k n) (b n)) atTop
        (𝓝 (SineWindowVariance.nestedCovariance u v ((k : ℝ) + 1)))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => lowOccupationMass (θ n) (B n) ε) atTop (𝓝 0) :=
  lowOccupationMass_tendsto_zero_of_nested θ h0 h1 B D hD b hloc _ hcov
    (SineWindowVariance.nestedCovariance_tendsto huv) hε

end RiemannResearch.RH.Pareto.MellinOccupations
