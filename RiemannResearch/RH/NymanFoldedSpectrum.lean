import RiemannResearch.Analysis.CompressedSpectralCutoff
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RiemannResearch.RH.LegalTailNymanProjection
import RiemannResearch.RH.LegalTailMeanCapacityDilation
/-! # Spectral escape on the folded Nyman grid

Source: folded Nyman loss argument, sections 6 and 7. Mesh size Q=N+1.
We use the physical L² norm, so the squared mass of the embedded cell
projection is already normalized by Q. The true constant-vector limit
is identified unconditionally. Its vanishing remains equivalent to RH.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid


open RiemannResearch.Analysis.CompressedSpectralCutoff
open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- The cell operator is defined directly by compressing the orthogonal projection
onto the clipped homogeneous grid. With cell means as coordinates it is the graph
resolvent. The cutoff is closed, so modes at the endpoint are retained. -/
def high (Q : ℕ) (t : ℝ) (x : Hilbert) : Hilbert :=
  embedded (cells Q) (headSpace Q) t x

theorem high_tendsto {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : Hilbert) :
    Tendsto (fun Q => high Q t x) atTop (𝓝 (x - closedSpace.starProjection x)) :=
  embedded_tendsto cells headSpace closedSpace cells_tendsto head_tendsto ht ht' x

/-- Every fixed finite spectral band away from zero and one has negligible
mass, without a hypothesis on the zeta zeros. -/
theorem band_tendsto_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (x : Hilbert) :
    Tendsto (fun Q => high Q b x - high Q a x) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (high_tendsto (ha.trans hab) hb x).sub (high_tendsto ha (hab.trans hb) x)

theorem high_constant_tendsto {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun Q => ‖high Q t unitVector‖ ^ 2) atTop
      (𝓝 (1 - ⨆ K, normalizedLegalTailMeanCapacity K)) := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection unitVector closedSpace
  rw [unitVector_norm, one_pow, Submodule.starProjection_orthogonal_val] at h
  rw [normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection,
    show 1 - ‖closedSpace.starProjection unitVector‖ ^ 2 =
      ‖unitVector - closedSpace.starProjection unitVector‖ ^ 2 by linarith]
  exact (high_tendsto ht ht' unitVector).norm.pow 2

/-- In the physical interval the normalized constant has value one. At
R = 1/2 this is precisely the cutoff corresponding to L ≥ 1. -/
theorem high_constant_zero_iff_rh :
    Tendsto (fun Q => ‖high Q (1 / 2) unitVector‖ ^ 2) atTop (𝓝 0) ↔ RiemannHypothesis := by
  have h := high_constant_tendsto (t := 1 / 2) (by norm_num) (by norm_num)
  rw [← normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH]
  constructor
  · intro hz
    linarith [tendsto_nhds_unique h hz]
  · intro hc
    rw [hc, sub_self] at h
    exact h


/-- Embedded graph resolvent on the actual mesh. -/
def resolvent (Q : ℕ) (x : Hilbert) : Hilbert :=
  (cells Q).starProjection ((headSpace Q).starProjection ((cells Q).starProjection x))

def defect (Q : ℕ) (x : Hilbert) : ℝ :=
  ‖resolvent Q x - (cells Q).starProjection ((headSpace Q).starProjection (resolvent Q x))‖

theorem resolvent_tendsto (x : Hilbert) :
    Tendsto (fun Q => resolvent Q x) atTop (𝓝 (closedSpace.starProjection x)) :=
  project_varying cells (project_varying headSpace (cells_tendsto x) (head_tendsto x))
    (cells_tendsto _)

theorem defect_tendsto_zero (x : Hilbert) :
    Tendsto (fun Q => defect Q x) atTop (𝓝 0) := by
  have hp := head_tendsto (closedSpace.starProjection x)
  rw [Submodule.starProjection_eq_self_iff.mpr (closedSpace.starProjection_apply_mem x)] at hp
  have h := project_varying cells (project_varying headSpace (resolvent_tendsto x) hp)
    (cells_tendsto _)
  simpa only [defect, sub_self, norm_zero] using ((resolvent_tendsto x).sub h).norm

/-- The cutoff moves toward the singular end of the resolvent spectrum.
Its value only involves the current finite compression on x. -/
def moving (Q : ℕ) (x : Hilbert) : ℝ :=
  Real.sqrt (defect Q x) + 1 / ((Q : ℝ) + 1)

theorem moving_pos (Q : ℕ) (x : Hilbert) : 0 < moving Q x := by
  unfold moving
  positivity

theorem moving_tendsto_zero (x : Hilbert) :
    Tendsto (fun Q => moving Q x) atTop (𝓝 0) := by
  have hu : Tendsto (fun Q : ℕ => 1 / ((Q : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (f := fun Q : ℕ => (Q:ℝ)) (fun Q => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  simpa only [moving, Real.sqrt_zero, zero_add] using (defect_tendsto_zero x).sqrt.add hu

theorem moving_error {Q : ℕ} {x : Hilbert} (h : moving Q x ≤ 1 / 2) :
    ‖high Q (moving Q x) x - ((cells Q).starProjection x - resolvent Q x)‖ ≤
      moving Q x := by
  let t := moving Q x
  have hp : 0 < t := moving_pos _ _
  have hl : 1 ≤ 1 / t * t := by rw [one_div, inv_mul_cancel₀ hp.ne']
  have hu : 1 ≤ 1 / t * (1 - t) := hl.trans
    (mul_le_mul_of_nonneg_left (by dsimp [t]; linarith) (by positivity))
  refine (embedded_error (cells Q) (headSpace Q) x (by positivity) hl hu).trans ?_
  change 1 / t * defect Q x ≤ t
  rw [one_div, inv_mul_le_iff₀ hp, ← sq]
  have hs : Real.sqrt (defect Q x) ≤ t := le_add_of_nonneg_right (by positivity)
  exact (Real.sqrt_le_iff.mp hs).2

theorem high_moving_tendsto (x : Hilbert) :
    Tendsto (fun Q => high Q (moving Q x) x) atTop
      (𝓝 (x - closedSpace.starProjection x)) := by
  have hz : Tendsto (fun Q => high Q (moving Q x) x -
      ((cells Q).starProjection x - resolvent Q x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (moving_tendsto_zero x)
    filter_upwards [(moving_tendsto_zero x).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with Q hQ
    exact moving_error hQ.le
  simpa only [sub_add_cancel, zero_add] using
    hz.add ((cells_tendsto x).sub (resolvent_tendsto x))

/-- Unconditional negligibility on a growing band of the high spectrum. -/
theorem growing_band_tendsto_zero (x : Hilbert) :
    Tendsto (fun Q => high Q (1 / 2) x - high Q (moving Q x) x) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (high_tendsto (t := 1 / 2) (by norm_num) (by norm_num) x).sub (high_moving_tendsto x)


/-- The surviving mass at the shrinking resolvent cutoff is exactly the
same capacity gap. In particular an estimate on just this piece suffices. -/
theorem moving_constant_tendsto :
    Tendsto (fun Q => ‖high Q (moving Q unitVector) unitVector‖ ^ 2) atTop
      (𝓝 (1 - ⨆ K, normalizedLegalTailMeanCapacity K)) := by
  have h := high_constant_tendsto (t := 1 / 2) (by norm_num) (by norm_num)
  have hu := (high_tendsto (t := 1 / 2) (by norm_num) (by norm_num) unitVector).norm.pow 2
  rw [← tendsto_nhds_unique hu h]
  exact (high_moving_tendsto unitVector).norm.pow 2

/-- A cofinal upper bound at the moving cutoff is necessary and sufficient.
No ineffectivity in the speed of escape appears in this condition. -/
theorem moving_cofinal_iff_rh :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N, ‖high Q (moving Q unitVector) unitVector‖ ^ 2 < ε)
      ↔ RiemannHypothesis := by
  rw [← normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH]
  have h := moving_constant_tendsto
  constructor
  · intro hc
    have hl : (0:ℝ) ≤ 1 - ⨆ K, normalizedLegalTailMeanCapacity K :=
      ge_of_tendsto h (Eventually.of_forall fun _ => sq_nonneg _)
    by_contra hne
    let d : ℝ := 1 - ⨆ K, normalizedLegalTailMeanCapacity K
    have hd : 0 < d := by
      unfold d
      exact lt_of_le_of_ne hl (by intro e; apply hne; linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hd)))
    obtain ⟨Q,hQ,hsmall⟩ := hc (d / 2) (half_pos hd) N
    have he : d / 2 < ‖high Q (moving Q unitVector) unitVector‖ ^ 2 := hN Q hQ
    exact (not_lt_of_ge he.le) hsmall
  · intro hc ε hε N
    rw [hc, sub_self] at h
    obtain ⟨Q, hQ, hsmall⟩ := ((eventually_ge_atTop N).and
      (h.eventually (gt_mem_nhds hε))).exists
    exact ⟨Q,hQ,hsmall⟩

end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
