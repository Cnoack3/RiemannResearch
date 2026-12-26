import RiemannResearch.Analysis.MellinTwinFredholm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Growing Mellin windows and the small tail of a local boundary

Companion to TP-02 papers 289, 2735 and 2769. The L¹ input below is a
hypothesis on an actual boundary representative. The operator estimate and
the arithmetic sign are separate hypotheses in applications.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinWindowRates
open MellinBoundary

/-- A measurable representative on the band splits into an L² core and an
arbitrarily small L¹ remainder. The L² energy bound retains the cutoff. -/
theorem split_band {B ε : ℝ} {G : ℝ → ℂ} (hg : Measurable G)
    (hi : IntegrableOn G (Icc (-B) B)) (he : 0 < ε) :
    ∃ (n : ℕ) (F R : ℝ → ℂ), G = F + R ∧
      IntegrableOn (fun x => ‖F x‖  ^  2) (Icc (-B) B) ∧
      IntegrableOn R (Icc (-B) B) ∧
      (∫ x in Icc (-B) B, ‖R x‖) < ε ∧
      energy F B ≤ n * (∫ x in Icc (-B) B, ‖G x‖) := by
  let μ := volume.restrict (Icc (-B) B)
  let R (n : ℕ) := {x | (n : ℝ) < ‖G x‖}.indicator G
  have hR (n : ℕ) : Integrable (R n) μ :=
    hi.indicator (measurableSet_lt measurable_const hg.norm)
  have hb (n : ℕ) (x : ℝ) : ‖R n x‖ ≤ ‖G x‖ := by
    simp only [R, Set.indicator, Set.mem_ofPred_eq]
    split <;> simp
  have ht : Tendsto (fun n => ∫ x, ‖R n x‖ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖)
      (fun n => (hR n).norm.aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by simpa using hb n x
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖G x‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh : ¬ (n : ℝ) < ‖G x‖ :=
        not_lt.mpr (hN.le.trans (by exact_mod_cast hn))
      simp [R, hh]
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let F := G - R n
  have hF : Integrable F μ := hi.sub (hR n)
  have hd (x : ℝ) : ‖F x‖  ^  2 ≤ (n : ℝ) * ‖G x‖ := by
    simp only [F, Pi.sub_apply, R, Set.indicator, Set.mem_ofPred_eq]
    split
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · rename_i h
      rw [sub_zero, pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg _)
  have hmajor : Integrable (fun x => (n : ℝ) * ‖G x‖) μ := hi.norm.const_mul _
  have hsq : Integrable (fun x => ‖F x‖  ^  2) μ := by
    refine hmajor.mono' (hF.norm.aestronglyMeasurable.pow 2) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hd x
  refine ⟨n, F, R n, (sub_add_cancel G (R n)).symm, hsq, hR n, hn, ?_⟩
  unfold energy
  rw [← integral_const_mul]
  exact integral_mono hsq hmajor hd

/-- The exact three-way scaling law for the squared L² contribution.
The quantity R is the bound m² E / U, not a lower bound on the operator. -/
theorem power_identity (m : ℝ) (k j : ℕ) (C : ℝ) :
    m ^ 2 * (C * m ^ k) / m ^ j = C * m ^ (k + 2) / m ^ j := by
  rw [pow_add]
  ring

theorem above_threshold {m U E C : ℝ} (hm : 1 ≤ m) (k d : ℕ)
    (hC : 0 ≤ C) (hE : E ≤ C * m ^ k) (hU : m ^ (k + 2 + d) ≤ U) :
    m ^ 2 * E / U ≤ C / m ^ d := by
  have h : 0 < m := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  rw [div_le_div_iff₀ hu (by positivity : 0 < m ^ d)]
  calc
    _ ≤ m ^ 2 * (C * m ^ k) * m ^ d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (sq_nonneg _)) (by positivity)
    _ = C * m ^ (k + 2 + d) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU hC

theorem critical {m C : ℝ} (hm : 0 < m) (k : ℕ) :
    m ^ 2 * (C * m ^ k) / m ^ (k + 2) = C := by
  rw [power_identity m, mul_div_cancel_right₀ _ (by positivity)]

theorem below_threshold {m U E c : ℝ} (hm : 0 < m) (k j d : ℕ)
    (h : j + d = k + 2) (hc : 0 ≤ c) (he : c * m ^ k ≤ E)
    (hu : 0 < U) (hU : U ≤ m ^ j) :
    c * m ^ d ≤ m ^ 2 * E / U := by
  rw [le_div_iff₀ hu]
  calc
    _ ≤ c * m ^ d * m ^ j := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = c * m ^ (j + d) := by rw [pow_add]; ring
    _ = m ^ 2 * (c * m ^ k) := by rw [h, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- On the freely chosen schedule, include the squared L¹ tail cost
as well as the full three-term budget of MellinBoundaryWindow. -/
theorem adaptive {F : ℝ → ℂ} {m U L : ℝ} (hm : 1 ≤ m)
    (hU : m ^ 4 * (1 + energy F (m ^ 3)) ≤ U) (hl : 0 ≤ L) (ht : L ≤ 1 / m ^ 2) :
    budget F m U + (m * L) ^ 2 ≤ 4 / m ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hx : m * L ≤ 1 / m := by
    calc
      _ ≤ m * (1 / m ^ 2) := mul_le_mul_of_nonneg_left ht hm0.le
      _ = 1 / m := by field_simp
  have hy := pow_le_pow_left₀ (mul_nonneg hm0.le hl) hx 2
  rw [div_pow, one_pow] at hy
  calc
    _ ≤ 3 / m ^ 2 + 1 / m ^ 2 := add_le_add (cubic_budget F hm hU) hy
    _ = _ := by rw [← add_div]; norm_num

/-- For every block size and any lower height there exists an admissible
truncation and a height. No prior growth rate for the local L¹ norms. -/
theorem free_schedule {G : ℝ → ℂ} (hg : Measurable G)
    {m : ℝ} (hm : 1 ≤ m) (Y : ℝ)
    (hi : IntegrableOn G (Icc (-(m ^ 3)) (m ^ 3))) :
    ∃ (U : ℝ) (F R : ℝ → ℂ), Y ≤ U ∧ G = F + R ∧
      IntegrableOn (fun x => ‖F x‖  ^  2) (Icc (-(m ^ 3)) (m ^ 3)) ∧
      IntegrableOn R (Icc (-(m ^ 3)) (m ^ 3)) ∧
      budget F m U + (m * (∫ x in Icc (-(m ^ 3)) (m ^ 3), ‖R x‖)) ^ 2 ≤ 4 / m ^ 2 := by
  have hm0 : 0 < m := by linarith
  obtain ⟨_, F, R, eq, hF, hR, ht, _⟩ :=
    split_band hg hi (show 0 < 1 / m ^ 2 by positivity)
  refine ⟨max Y (m ^ 4 * (1 + energy F (m ^ 3))), F, R, le_max_left _ _, eq, hF, hR,
    adaptive hm (le_max_right _ _) ?_ ht.le⟩
  exact integral_nonneg fun _ => norm_nonneg _

/-- Once a subcritical logarithmic bound is known, the weighted sum
beats every constant. The one-band Fourier inequality and the gain
are explicit inputs. -/
theorem sublog_gain {M A L C c δ Y : ℝ}
    (hband : |c * L - A| ≤ M / 2 + C)
    (hgain : M ≤ (2 * c - δ) * L) (hY : 2 * (Y + C) < δ * L) :
    Y < A := by
  linarith only [(abs_le.mp hband).2, hgain, hY]

/-- A linear dependence on the length m in the comparison error
can be traded against the density scale of a witness. -/
theorem determinant_margin {m d gap δ e r g ε : ℝ}
    (hm : 0 < m) (hd : d ≤ 1 - δ) (hgap : |gap - d| ≤ e)
    (hprod : 1 - gap ≤ m * r) (hr : |r - g| ≤ ε) :
    (δ - e) / m - ε ≤ g := by
  rw [sub_le_iff_le_add, div_le_iff₀ hm]
  linarith only [hd, (abs_le.mp hgap).2, hprod,
    mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hm.le]

end RiemannResearch.Analysis.MellinWindowRates
