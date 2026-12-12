import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rational-slope variance test for the reflected passage

The finite exponential family uses the same array at every tilt. Its
response is the variance. The mean value theorem starting at the Ingham
window, followed by continuity, detects an off-line copy at a rational
multiple of log N. The rational slope may depend on height. The open
estimate is simultaneous control over all rational slopes in each fixed
bounded interval, at cofinally many heights.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

def edgeTiltVariance (order : RowOrder) (n : ℕ) (T τ : ℝ) : ℝ :=
  (∑ c : Copies T, Real.exp (τ * passageDisplacement order n c.1.1) *
    passageDisplacement order n c.1.1 * passageDisplacement order n c.1.1) /
    edgePartition order n T τ - edgeTiltMean order n T τ ^ 2

private theorem tilt_partition_pos (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (τ : ℝ) : 0 < edgePartition order n T τ := by
  obtain ⟨c⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Copies T => Real.exp (τ * passageDisplacement order n j.1.1))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ c))

/-- The response is the centered mean square, with the same partition. -/
theorem edgeTiltVariance_centered (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (τ : ℝ) :
    edgeTiltVariance order n T τ =
      (∑ c : Copies T, Real.exp (τ * passageDisplacement order n c.1.1) *
        (passageDisplacement order n c.1.1 - edgeTiltMean order n T τ)^2) /
        edgePartition order n T τ := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let w (c : Copies T) := Real.exp (τ * d c)
  let Z := edgePartition order n T τ
  let A := ∑ c, w c * d c
  let B := ∑ c, w c * d c * d c
  have hZ : 0 < Z := tilt_partition_pos order n hN τ
  have hs (m : ℝ) : (∑ c, w c * (d c - m)^2) = B - 2*m*A + m^2*Z := by
    change _ = (∑ c, w c * d c * d c) - 2*m*(∑ c, w c * d c) + m^2*(∑ c, w c)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  change B/Z - (A/Z)^2 = (∑ c, w c * (d c - A/Z)^2) / Z
  rw [hs]
  field_simp
  ring

theorem edgeTiltMean_hasDerivAt (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (τ : ℝ) :
    HasDerivAt (edgeTiltMean order n T) (edgeTiltVariance order n T τ) τ := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let A (t : ℝ) := ∑ c, Real.exp (t * d c) * d c
  let B (t : ℝ) := ∑ c, Real.exp (t * d c) * d c * d c
  have hterm (c : Copies T) : HasDerivAt (fun t : ℝ => Real.exp (t * d c))
      (Real.exp (τ * d c) * d c) τ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id τ).mul_const (d c)).exp
  have hZ : HasDerivAt (edgePartition order n T) (A τ) τ := by
    unfold edgePartition A
    apply HasDerivAt.fun_sum
    intro c _
    exact hterm c
  have hA : HasDerivAt A (B τ) τ := by
    unfold A B
    apply HasDerivAt.fun_sum
    intro c _
    exact (hterm c).mul_const (d c)
  have hp := tilt_partition_pos order n hN τ
  apply (hA.div hZ hp.ne').congr_deriv
  let Z := edgePartition order n T τ
  change (B τ * Z - A τ * A τ) / Z^2 = B τ / Z - (A τ / Z)^2
  change 0 < Z at hp
  field_simp

theorem continuous_edgeTiltVariance (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) : Continuous (edgeTiltVariance order n T) := by
  apply continuous_iff_continuousAt.mpr
  intro τ
  unfold edgeTiltVariance
  apply ContinuousAt.sub
  · apply ContinuousAt.div
    · fun_prop
    · unfold edgePartition
      fun_prop
    · exact (tilt_partition_pos order n hN τ).ne'
  · exact (edgeTiltMean_hasDerivAt order n hN τ).continuousAt.pow 2

/-- Rational approximation keeps any strict lower bound at an interior point. -/
private theorem rational_inside {a b z y : ℝ} (hz : z ∈ Set.Ioo a b) {f : ℝ → ℝ}
    (hf : Continuous f) (hy : y < f z) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ y < f q := by
  have hmem : {x : ℝ | y < f x} ∈ 𝓝 z := (hf.tendsto z).eventually (Ioi_mem_nhds hy)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hz.2 (show z < z+δ by linarith))
  obtain ⟨hqb,hqδ⟩ := lt_min_iff.mp hq'
  refine ⟨q, hz.1.trans hq, hqb, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
  linarith

/-- One copy forces a rational-slope response with an arbitrarily small
loss ε. The exact interval width C − v/log N is retained. -/
theorem rational_variance_lower (order : RowOrder) (n : ℕ) {T C v ε : ℝ}
    (hN : 1 < (Ncount 0 T : ℝ)) (hC : 0 < C)
    (hv : v / Real.log (Ncount 0 T) < C) (he : 0 < ε)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    let L := Real.log (Ncount 0 T)
    ∃ q : ℚ, v/L < (q : ℝ) ∧ (q : ℝ) < C ∧
      C * passageDisplacement order n ρ - 1 - C * edgeTiltMean order n T v - ε <
        C * (C-v/L) * L * edgeTiltVariance order n T (q*L) := by
  intro L
  have hL : 0 < L := Real.log_pos hN
  have hN' : 0 < Ncount 0 T := Nat.cast_pos.mp (zero_lt_one.trans hN)
  let M := edgeTiltMean order n T
  let V := edgeTiltVariance order n T
  let d := passageDisplacement order n ρ
  have hanchor : C*d - 1 ≤ C*M (C*L) := by
    apply (mul_le_mul_iff_right₀ hL).mp
    have h := edgeTiltMean_anchor order n hN' (mul_pos hC hL).le hρ
    change C*L*d - L ≤ C*L*M (C*L) at h
    nlinarith only [h]
  have hd (x : ℝ) : HasDerivAt (fun t => M (t*L)) (V (x*L) * L) x := by
    simpa only [id_eq, one_mul, Function.comp_def, M, V] using
      (edgeTiltMean_hasDerivAt order n hN' (x*L)).comp x ((hasDerivAt_id x).mul_const L)
  obtain ⟨z,hz,hsec⟩ := exists_hasDerivAt_eq_slope (fun t => M (t*L))
    (fun t => V (t*L) * L) hv
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  change V (z*L) * L = (M (C*L) - M (v/L * L)) / (C - v/L) at hsec
  rw [div_mul_cancel₀ _ hL.ne'] at hsec
  have hs := (eq_div_iff (sub_pos.mpr hv).ne').mp hsec
  have hc : Continuous (fun t : ℝ => C*(C-v/L)*L*V (t*L)) :=
    continuous_const.mul ((continuous_edgeTiltVariance order n hN').comp
      (continuous_id.mul continuous_const))
  apply rational_inside hz hc
  change C * d - 1 - C * M v - ε < C * (C-v/L) * L * V (z*L)
  calc
    _ < C * (M (C*L) - M v) := by linarith only [hanchor, he]
    _ = _ := by rw [← hs]; ring

private theorem window_below_two_log_count (r : ℝ) :
    ∀ᶠ T : ℝ in atTop, 1 < (Ncount 0 T : ℝ) ∧
      (4 / 3) * Real.log T + r * Real.sqrt (Real.log T) ≤ 2 * Real.log (Ncount 0 T) := by
  filter_upwards [eventually_count_ge_log, Real.tendsto_log_atTop.eventually_ge_atTop
    (16 * Real.pi), eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((3/2)*r)]
    with T hN hl ht hs
  have ht' := zero_lt_one.trans ht
  have hcount : T ≤ (Ncount 0 T : ℝ) := by
    apply le_trans _ hN
    calc
      T = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine ⟨ht.trans_le hcount, ?_⟩
  have hL := Real.log_le_log ht' hcount
  change (3/2)*r ≤ Real.sqrt (Real.log T) at hs
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log T))
  nlinarith only [hL, hh, Real.sq_sqrt (Real.log_pos ht).le]

/-- For every fixed slope ceiling C above two, the rational responses
eventually exceed every nonnegative k below C D − 1, where D is the
supremal displacement. The lower endpoint can include a fixed positive
square-root shift above the Ingham tangent. -/
theorem eventually_rational_variance_spike (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T))
    {C k : ℝ} (hC : 2 < C) (hk : 0 ≤ k) (hD : k < C * maximalDisplacement - 1) :
    ∀ᶠ T : ℝ in atTop, ∃ q : ℚ, v T / Real.log (Ncount 0 T) < (q : ℝ) ∧ (q : ℝ) < C ∧
      k < C^2 * Real.log (Ncount 0 T) *
        edgeTiltVariance order (n T) T (q * Real.log (Ncount 0 T)) := by
  have hCp : 0 < C := by linarith
  have hb : (k+1)/C < maximalDisplacement := (div_lt_iff₀ hCp).mpr (by linarith)
  obtain ⟨H,ρ,hρ,hd⟩ : ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, (k+1)/C < |ρ.re-1/2| := by
    by_contra! hall
    apply hb.not_ge
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨H,ρ,hρ,rfl⟩)
    · positivity
    · exact hall H ρ hρ
  obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
  have hread := (passageDisplacement_tendsto order ρ hγ).comp hn
  have hmean := edgeTiltMean_ingham order (hn.eventually_gt_atTop 0) v r hv
  have hlim := ((hread.const_mul C).sub_const 1).sub (hmean.const_mul C)
  rw [mul_zero, sub_zero] at hlim
  have hstrict : k < C * |ρ.re-1/2| - 1 := by
    nlinarith only [(div_lt_iff₀ hCp).mp hd]
  filter_upwards [window_below_two_log_count r, hv, eventually_ge_atTop H,
    hlim.eventually (Ioi_mem_nhds hstrict)] with T hwin hvT ht hgap
  let L := Real.log (Ncount 0 T)
  let B := C * passageDisplacement order (n T) ρ - 1 - C * edgeTiltMean order (n T) T (v T)
  change k < B at hgap
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans ht⟩
  have hL : 0 < L := Real.log_pos hwin.1
  have hvc : v T / L < C := ((div_le_iff₀ hL).mpr (hvT.2.trans hwin.2)).trans_lt hC
  have he := half_pos (sub_pos.mpr hgap)
  obtain ⟨q,hq,hq',hs⟩ := rational_variance_lower order (n T) hwin.1 hCp hvc he hρT
  let V := edgeTiltVariance order (n T) T (q * L)
  change B - (B-k)/2 < C * (C-v T/L) * L * V at hs
  have hV : 0 ≤ V := by
    have hN : 0 < Ncount 0 T := Nat.cast_pos.mp (zero_lt_one.trans hwin.1)
    unfold V
    rw [edgeTiltVariance_centered order (n T) hN]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (tilt_partition_pos order (n T) hN _).le
  refine ⟨q,hq,hq', ?_⟩
  apply ((show k < B - (B-k)/2 by linarith).trans hs).trans_le
  have hcoef : C * (C-v T/L) ≤ C^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hvT.1 hL.le)) hCp.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hL.le) hV

/-- The quantifier on rational slopes is inside the cofinal-height test.
Separate asymptotics at each fixed rational slope would not suffice for
this argument. -/
theorem rational_variance_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    (∀ C : ℕ, 2 < C → ∃ᶠ T : ℝ in atTop, ∀ q : ℚ,
      v T / Real.log (Ncount 0 T) < (q : ℝ) → (q : ℝ) < C →
      (C : ℝ)^2 * Real.log (Ncount 0 T) *
        edgeTiltVariance order (n T) T (q * Real.log (Ncount 0 T)) ≤ 1) ↔ RiemannHypothesis := by
  constructor
  · intro h
    rw [← maximalDisplacement_eq_zero_iff_RH]
    by_contra hne
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg (Ne.symm hne)
    obtain ⟨C,hC⟩ := exists_nat_gt (max 2 (2 / maximalDisplacement))
    obtain ⟨h2,hbig⟩ := max_lt_iff.mp hC
    have hD : 1 < (C:ℝ) * maximalDisplacement - 1 := by
      linarith only [(div_lt_iff₀ hd).mp hbig]
    obtain ⟨T,hT,q,hq,hq',hlarge⟩ := ((h C (by exact_mod_cast h2)).and_eventually
      (eventually_rational_variance_spike order hn v r hv h2 zero_le_one hD)).exists
    exact (not_lt.mpr (hT q hq hq')) hlarge
  · intro h C _
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0] with T hi q _ _
    have hz (c : Copies T) : passageDisplacement order (n T) c.1.1 = 0 :=
      le_antisymm (((passageDisplacement_le order hi _).trans
        (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
        (passageDisplacement_nonneg _ _ _)
    simp only [edgeTiltVariance, edgeTiltMean, hz, mul_zero, Finset.sum_const_zero, zero_div,
      sq, sub_self]
    exact zero_le_one

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
