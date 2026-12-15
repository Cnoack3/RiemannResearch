import RiemannResearch.Analysis.FZCriticalTwists
import Mathlib.Tactic

/-!
# The signed trigonometric polynomial at a prescribed frequency

Keep the phase on the low modes. All other modes together cost O(1),
uniformly in the shift and the integer cutoff.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators FourierTransform
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def twistTerm (α S : ℝ) (X : ℕ) (v : ℝ) (n : ℤ) :=
  criticalTwist α S X n * fourier n (v : UnitAddCircle)

def twistTrace (α S : ℝ) (X : ℕ) (v : ℝ) :=
  ∑ n ∈ lowModes (twistRate α) S, twistTerm α S X v n

theorem twistTerm_norm (α S : ℝ) (X : ℕ) (v : ℝ) (n : ℤ) :
    ‖twistTerm α S X v n‖ = ‖criticalTwist α S X n‖ := by
  rw [twistTerm, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

theorem twist_periodization {α S : ℝ} {X : ℕ}
    (ha : 0 < α) (hs : 1 ≤ S) (hx : 1 < X) (hX : (X : ℝ) ≤ S) (v : ℝ) :
    HasSum (twistTerm α S X v) (↑(sampledSquare α S X v) : ℂ) := by
  obtain ⟨C, hc, hC⟩ := weightedTaper_band
  have hs' := zero_lt_one.trans_le hs
  have hb := hC ha hs hx hX
  obtain ⟨_, _, hsum⟩ := criticalTwist_cut ha
  have hsm := (hsum hs hx hX).1
  have hsm' : Summable (twistTerm α S X v) := (hsm.congr
    (fun n => (twistTerm_norm α S X v n).symm)).of_norm
  have hcont : Continuous (fun x : ℝ => weightedTaper α S X x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hb.analytic x (by simpa using (show (0 : ℝ) ≤ α / 4 by positivity))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont one_lt_two
    (hb.rpow (by positivity) (by positivity) (by positivity)) hsm.of_norm v
  simp_rw [sample_eq] at he
  rw [← Complex.ofReal_tsum] at he
  change (↑(sampledSquare α S X v) : ℂ) = ∑' n, twistTerm α S X v n at he
  rw [he]
  exact hsm'.hasSum

theorem twist_trace_error {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X : ℝ) ≤ S →
      ∀ v : ℝ, ‖(sampledSquare α S X v : ℂ) - twistTrace α S X v‖ ≤ B := by
  obtain ⟨D, hd, hD⟩ := criticalTwist_decay ha
  have hk : 0 < twistRate α := by unfold twistRate; positivity
  let r := twistRate α / 2
  refine ⟨D * ∑' n, modeWeight r n, mul_nonneg hd (tsum_nonneg fun n => Real.exp_nonneg _), ?_⟩
  intro S X hs hx hX v
  let f := twistTerm α S X v
  let L := lowModes (twistRate α) S
  let g (n : ℤ) := if n ∈ L then f n else 0
  have hg : HasSum g (∑ n ∈ L, g n) :=
    hasSum_sum_of_ne_finset_zero (s := L) (f := g) (fun n hn => by simp [g, hn])
  rw [show (∑ n ∈ L, g n) = twistTrace α S X v from Finset.sum_congr rfl
    fun n hn => if_pos hn] at hg
  have herr := (twist_periodization ha hs hx hX v).sub hg
  have hm := (summable_modes (show 0 < r by unfold r; positivity)).hasSum.mul_left D
  have hw (n : ℤ) : ‖twistTerm α S X v n - g n‖ ≤ D * modeWeight r n := by
    unfold g f
    split
    · rw [sub_self, norm_zero]
      exact mul_nonneg hd (Real.exp_nonneg _)
    · rename_i hn
      rw [sub_zero, twistTerm_norm]
      refine (hD hs hx hX n).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_mode hk hs hn) hd
  rw [← herr.tsum_eq, ← hm.tsum_eq]
  exact (norm_tsum_le_tsum_norm herr.summable.norm).trans
    (herr.summable.norm.tsum_le_tsum hw hm.summable)

/-- A one-sided finite test. The signed trigonometric polynomial keeps every phase. -/
def SignedTwists (α l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
      ∀ v : ℝ, (twistTrace α S X v).re ≤ B * S

theorem sample_trace_diff {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} {X : ℕ}, 1 ≤ S → 1 < X → (X : ℝ) ≤ S →
      ∀ v : ℝ, |sampledSquare α S X v - (twistTrace α S X v).re| ≤ B := by
  obtain ⟨B, hb, he⟩ := twist_trace_error ha
  refine ⟨B, hb, ?_⟩
  intro S X hs hx hX v
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans (he hs hx hX v)

theorem signed_of_retained {α l u : ℝ} (h : RetainedTwists α l u) : SignedTwists α l u := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with S hs
  obtain ⟨X, hx, hl, hu, hX⟩ := hs
  refine ⟨X, hx, hl, hu, fun v => ?_⟩
  unfold twistTrace
  refine (Complex.re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_)
  simp only [twistTerm_norm]
  exact hX

theorem progression_of_signed {α l u : ℝ} (ha : 0 < α) (hu : u ≤ 1)
    (h : SignedTwists α l u) : ProgressionMoment α l u := by
  obtain ⟨A, hA, ha'⟩ := h
  obtain ⟨B, hB, hb'⟩ := sample_trace_diff ha
  refine ⟨Real.exp 9 * (A + B), by positivity, ?_⟩
  filter_upwards [ha', eventually_gt_atTop (1 : ℝ)] with S hS hs
  obtain ⟨X, hx, hl, hu', he⟩ := hS
  have hX : (X : ℝ) ≤ S :=
    (Real.log_le_log_iff (by exact_mod_cast zero_lt_one.trans hx) (zero_lt_one.trans hs)).mp
      (hu'.trans (mul_le_of_le_one_left (Real.log_nonneg hs.le) hu))
  refine ⟨X, hx, hl, hu', ?_⟩
  intro v J hj
  refine (samples_le_gaussian ha hs.le hx hX v J hj).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  linarith only [(abs_le.mp (hb' hs.le hx hX v)).2, he v, mul_le_mul_of_nonneg_left hs.le hB]

theorem phaseSelberg_of_signed {α l u v w b W : ℝ} (ha : 0 < α) (hu : u < v)
    (hu' : u ≤ 1) (hw : w ≤ 1) (hW : 0 ≤ W) (hb : 0 ≤ b) (hb' : b < 1)
    (hl : b < 2 * l) (h1 : SignedTwists α l u) (h2 : SignedTwists α v w) :
    PhaseSelberg α W b :=
  prescribed_phase ha hu hw hW hb hb' hl
    (progression_of_signed ha hu' h1) (progression_of_signed ha hw h2)

#print axioms twist_periodization
#print axioms twist_trace_error
#print axioms phaseSelberg_of_signed

end RiemannResearch.Analysis.FZInterval
