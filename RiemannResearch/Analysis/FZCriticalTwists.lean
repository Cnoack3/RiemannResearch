import RiemannResearch.Analysis.FZGaussianProduct
import RiemannResearch.Analysis.FZGaussianTail
import Mathlib.Tactic

/-!
# The remaining twists of the actual critical product

The Fourier tail estimate is unconditional. The retained finite sum
is an explicit arithmetic input for the uniform conclusion.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators FourierTransform
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def twistRate (α : ℝ) := 2 * π * (α / 4)

/-- These are Fourier integrals of the actual Gaussian-weighted square. -/
def criticalTwist (α S : ℝ) (X : ℕ) (n : ℤ) :=
  𝓕 (fun x : ℝ => weightedTaper α S X x) (n : ℝ)

theorem criticalTwist_eq (α S : ℝ) (X : ℕ) (n : ℤ) :
    criticalTwist α S X n = ∫ x : ℝ,
      Complex.exp (↑(-2 * π * x * n) * Complex.I) *
        ↑(Real.exp (-(x / (α * S)) ^ 2) * ‖taperProduct X (x / α)‖ ^ 2) := by
  simp only [criticalTwist, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul,
    weightedTaper_real]

theorem criticalTwist_decay {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X : ℝ) ≤ S →
      ∀ n : ℤ, ‖criticalTwist α S X n‖ ≤ D * S ^ 5 * modeWeight (twistRate α) n := by
  obtain ⟨C, hc, hC⟩ := weightedTaper_band
  refine ⟨C * Real.sqrt (2 * π) * α, by positivity, ?_⟩
  intro S X hs hx hX n
  have hs' := zero_lt_one.trans_le hs
  have he := (hC ha hs hx hX).decay (by positivity) (by positivity) (by positivity) (n : ℝ)
  have hr : π / (1 / (2 * (α * S) ^ 2)) = (2 * π) * (α * S) ^ 2 := by
    rw [one_div, div_inv_eq_mul]
    ring
  rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at he
  refine he.trans_eq ?_
  unfold modeWeight twistRate
  ring

def retainedCost (α S : ℝ) (X : ℕ) :=
  ∑ n ∈ lowModes (twistRate α) S, ‖criticalTwist α S X n‖

theorem criticalTwist_cut {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X : ℝ) ≤ S →
      Summable (fun n => ‖criticalTwist α S X n‖) ∧
      ∑' n, ‖criticalTwist α S X n‖ ≤ retainedCost α S X + B := by
  obtain ⟨D, hd, hD⟩ := criticalTwist_decay ha
  refine ⟨D * ∑' n, modeWeight (twistRate α / 2) n, mul_nonneg hd
    (tsum_nonneg fun n => Real.exp_nonneg _), ?_⟩
  intro S X hs hx hX
  exact cut_modes (by unfold twistRate; positivity : 0 < twistRate α)
    hs hd _ (hD hs hx hX)

def gaussianSample (α S : ℝ) (X : ℕ) (v : ℝ) (j : ℤ) :=
  Real.exp (-((v + j) / (α * S)) ^ 2) * ‖taperProduct X (node α v j)‖ ^ 2

def sampledSquare (α S : ℝ) (X : ℕ) (v : ℝ) :=
  ∑' j : ℤ, gaussianSample α S X v j

theorem sample_eq (α S : ℝ) (X : ℕ) (v : ℝ) (j : ℤ) :
    weightedTaper α S X ↑(v + (j : ℝ)) = ↑(gaussianSample α S X v j) := by
  rw [weightedTaper_real]
  unfold gaussianSample node
  rw [add_comm (j : ℝ) v]

theorem samples_le_gaussian {α S : ℝ} {X : ℕ}
    (ha : 0 < α) (hs : 1 ≤ S) (hx : 1 < X) (hX : (X : ℝ) ≤ S)
    (v : ℝ) (J : Finset ℤ) (hj : ∀ j ∈ J, node α v j ∈ Icc (S / 2) (3 * S)) :
    (∑ j ∈ J, ‖taperProduct X (node α v j)‖ ^ 2) ≤
      Real.exp 9 * sampledSquare α S X v := by
  obtain ⟨C, hc, hC⟩ := weightedTaper_band
  have hs' := zero_lt_one.trans_le hs
  have hb := hC ha hs hx hX
  have hsm := hb.lattice (by positivity) (by positivity) (by positivity) v
  have hg (j : ℤ) : 0 ≤ gaussianSample α S X v j := by unfold gaussianSample; positivity
  have hsumm : Summable (gaussianSample α S X v) := hsm.norm.congr (fun j => by
    rw [sample_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg _)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsumm.sum_le_tsum J (fun j _ => hg j)) (Real.exp_nonneg 9))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj' => ?_
  have hn : (v + j) / (α * S) = node α v j / S := by unfold node; ring
  obtain ⟨h1, h2⟩ := hj j hj'
  have hl : 0 ≤ node α v j / S := div_nonneg (by linarith) hs'.le
  have hr : node α v j / S ≤ 3 := (div_le_iff₀ hs').mpr h2
  unfold gaussianSample
  rw [← mul_assoc, ← Real.exp_add, hn]
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by nlinarith))

theorem samples_le_twists {α S : ℝ} {X : ℕ}
    (ha : 0 < α) (hs : 1 ≤ S) (hx : 1 < X) (hX : (X : ℝ) ≤ S)
    (v : ℝ) (J : Finset ℤ) (hj : ∀ j ∈ J, node α v j ∈ Icc (S / 2) (3 * S)) :
    (∑ j ∈ J, ‖taperProduct X (node α v j)‖ ^ 2) ≤
      Real.exp 9 * ∑' n : ℤ, ‖criticalTwist α S X n‖ := by
  obtain ⟨C, hc, hC⟩ := weightedTaper_band
  have hs' := zero_lt_one.trans_le hs
  have hb := hC ha hs hx hX
  obtain ⟨_, _, hsum⟩ := criticalTwist_cut ha
  have hp := hb.poisson (by positivity) (by positivity) (by positivity) v (hsum hs hx hX).1
  refine (samples_le_gaussian ha hs hx hX v J hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  simp_rw [sample_eq] at hp
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs] at hp
  exact (le_abs_self _).trans hp

def RetainedTwists (α l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
      retainedCost α S X ≤ B * S

theorem progression_of_twists {α l u : ℝ} (ha : 0 < α) (hu : u ≤ 1)
    (h : RetainedTwists α l u) : ProgressionMoment α l u := by
  obtain ⟨A, hA, ha'⟩ := h
  obtain ⟨B, hB, hb'⟩ := criticalTwist_cut ha
  refine ⟨Real.exp 9 * (A + B), by positivity, ?_⟩
  filter_upwards [ha', eventually_gt_atTop (1 : ℝ)] with S hS hs
  obtain ⟨X, hx, hl, hu', he⟩ := hS
  have hX : (X : ℝ) ≤ S :=
    (Real.log_le_log_iff (by exact_mod_cast zero_lt_one.trans hx) (zero_lt_one.trans hs)).mp
      (hu'.trans (mul_le_of_le_one_left (Real.log_nonneg hs.le) hu))
  refine ⟨X, hx, hl, hu', ?_⟩
  intro v J hj
  refine (samples_le_twists ha hs.le hx hX v J hj).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact (hb' hs.le hx hX).2.trans (by linarith [mul_le_mul_of_nonneg_left hs.le hB])

theorem phaseSelberg_of_twists {α l u v w b W : ℝ} (ha : 0 < α) (hu : u < v)
    (hu' : u ≤ 1) (hw : w ≤ 1) (hW : 0 ≤ W) (hb : 0 ≤ b) (hb' : b < 1)
    (hl : b < 2 * l) (h1 : RetainedTwists α l u) (h2 : RetainedTwists α v w) :
    PhaseSelberg α W b :=
  prescribed_phase ha hu hw hW hb hb' hl
    (progression_of_twists ha hu' h1) (progression_of_twists ha hw h2)

#print axioms criticalTwist_cut
#print axioms samples_le_twists
#print axioms phaseSelberg_of_twists

end RiemannResearch.Analysis.FZInterval
