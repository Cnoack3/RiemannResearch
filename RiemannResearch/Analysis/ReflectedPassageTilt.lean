import RiemannResearch.Analysis.ReflectedPassageEdgeTail
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential tilting of the reflected passage at the soft edge

An observation with passage displacement d receives weight exp(τ d).
Every reading at or below the critical cap still has weight one. A single
persistent positive reading dominates the partition sum when τ/log N grows.
The escape theorem and the moving-cap criterion are unconditional.

Tracy and Widom, *Level-spacing distributions and the Airy kernel*,
https://arxiv.org/abs/hep-th/9211141, supplies the reference law only.
The fixed-level equivalence assumes the ordinary one-point limit and its
positivity. Proving non-escape for the tilted arithmetic law remains open.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate GUEHermite.SoftEdge

/-- The marked reading is evaluated at the same origin as the ordinary score. -/
def markedOriginScore (order : RowOrder) (n : ℕ) (ρ : ℂ) : ℝ :=
  field .pareto order n (n^3) (ρ.re-1/2) ρ.im 0 0

/-- The normalizer counts every occurrence, retaining analytic multiplicity. -/
def edgePartition (order : RowOrder) (n : ℕ) (T τ : ℝ) : ℝ :=
  ∑ c : Copies T, Real.exp (τ * passageDisplacement order n c.1.1)

def tiltedOriginCDF (order : RowOrder) (n : ℕ) (T τ s : ℝ) : ℝ :=
  (∑ c : Copies T, if markedOriginScore order n c.1.1 ≤ s then
    Real.exp (τ * passageDisplacement order n c.1.1) else 0) /
      edgePartition order n T τ

/-- Below the cap the numerator is exactly the ordinary marked count. -/
theorem tiltedOriginCDF_eq (order : RowOrder) {n : ℕ} (hn : 0 < n)
    (T τ : ℝ) {s : ℝ} (hs : s ≤ passageEdgeThreshold n 0) :
    tiltedOriginCDF order n T τ s =
      (∑ c : Copies T, if markedOriginScore order n c.1.1 ≤ s then (1 : ℝ) else 0) /
        edgePartition order n T τ := by
  unfold tiltedOriginCDF
  apply congrArg (fun x : ℝ => x / edgePartition order n T τ)
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hc
  · have hd : passageDisplacement order n c.1.1 ≤ 0 := by
      rw [← not_lt, ← passageEdge_exceeds_iff order hn (le_refl 0)]
      exact not_lt.mpr (hc.trans hs)
    rw [le_antisymm hd (passageDisplacement_nonneg _ _ _), mul_zero, Real.exp_zero]
  · rfl

theorem edge_copy_sum_one (T : ℝ) :
    (∑ _c : Copies T, (1 : ℝ)) = (Ncount 0 T : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_one]

private theorem copy_weight_le_sum {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T)
    (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    f ρ ≤ ∑ c : Copies T, f c.1.1 := by
  rw [← realSum_eq_copies T f]
  have hm : (1 : ℝ) ≤ zeroMult ρ := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  calc
    f ρ ≤ (zeroMult ρ : ℝ) * f ρ := le_mul_of_one_le_left (hf ρ) hm
    _ ≤ realSum T f := Finset.single_le_sum (f := fun z => (zeroMult z : ℝ) * f z)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hf z)) hρ

theorem edgePartition_ge_weight (order : RowOrder) (n : ℕ) {T : ℝ} (τ : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    Real.exp (τ * passageDisplacement order n ρ) ≤ edgePartition order n T τ :=
  copy_weight_le_sum hρ (fun z => Real.exp (τ * passageDisplacement order n z))
    (fun _ => (Real.exp_pos _).le)


/-- A single occurrence gives a quantitative upper bound on the whole
lower tail. There is no rate assumption on the ordinary edge law. -/
theorem tiltedOriginCDF_le_of_copy (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T s : ℝ} (τ : ℝ) (hs : s ≤ passageEdgeThreshold n 0)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    tiltedOriginCDF order n T τ s ≤
      (Ncount 0 T : ℝ) / Real.exp (τ * passageDisplacement order n ρ) := by
  have hm := edgePartition_ge_weight order n τ hρ
  rw [tiltedOriginCDF_eq order hn T τ hs]
  apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) hm)
  apply div_le_div_of_nonneg_right _ ((Real.exp_pos _).le.trans hm)
  calc
    _ ≤ ∑ _c : Copies T, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = _ := edge_copy_sum_one T

theorem passageEdgeThreshold_atTop :
    Tendsto (fun n : ℕ => passageEdgeThreshold n 0) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually_ge_atTop (a+2), hc.eventually_ge_atTop 2] with n ha hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have he : 1 ≤ (n : ℝ) ^ (1/6 : ℝ) :=
    Real.one_le_rpow hn1 (by norm_num)
  have hroot : Real.sqrt (n^3 : ℕ) = (n : ℝ) * Real.sqrt n := by
    rw [Nat.cast_pow, pow_succ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [passageEdgeThreshold, zero_mul, Real.exp_zero, mul_one, hroot]
  have hl : (n : ℝ) - 2 ≤ Real.sqrt 2 * ((n : ℝ) * Real.sqrt n) - 2 * Real.sqrt n := by
    calc
      _ ≤ ((n : ℝ)-2) * Real.sqrt n :=
        le_mul_of_one_le_right (sub_nonneg.mpr hn) (Real.one_le_sqrt.mpr hn1)
      _ = (n : ℝ) * Real.sqrt n - 2 * Real.sqrt n := by ring
      _ ≤ _ := sub_le_sub (le_mul_of_one_le_left (by positivity)
        (Real.one_le_sqrt.mpr (by norm_num))) le_rfl
  exact (show a ≤ (n : ℝ)-2 by linarith).trans
    (hl.trans (le_mul_of_one_le_left ((sub_nonneg.mpr hn).trans hl) he))

private theorem edge_count_atTop :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ Real.tendsto_log_atTop
  filter_upwards [eventually_count_ge_log, eventually_ge_atTop (16 * Real.pi),
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hN ht hlog
  apply le_trans _ hN
  apply le_mul_of_one_le_left hlog
  rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
  exact ht

/-- If RH fails, the tilted mass below the critical cap is eventually at
most 1/N. The multiplier u may tend to infinity arbitrarily slowly. -/
theorem tiltedOriginCDF_eventually_small (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    (h : ¬ RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ s ≤ passageEdgeThreshold (n T) 0,
      tiltedOriginCDF order (n T) T (u T * Real.log (Ncount 0 T)) s ≤
        1 / (Ncount 0 T : ℝ) := by
  have hline : (∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  have hout : ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re ≠ 1/2 := by
    by_contra! hall
    exact h (hline.mp hall)
  obtain ⟨H,ρ,hρ,hoff⟩ := hout
  obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
  let b := |ρ.re-1/2|/2
  have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
  have hb : 0 < b := half_pos hd
  have hlim := (passageDisplacement_tendsto order ρ hγ).comp hn
  filter_upwards [hn.eventually_gt_atTop 0, eventually_ge_atTop H,
    hlim.eventually (Ioi_mem_nhds (half_lt_self hd)), hu.eventually_ge_atTop (2/b),
    edge_count_atTop.eventually_ge_atTop 1] with T hi ht hread huT hN s hs
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans ht⟩
  have hm : 2 ≤ u T * passageDisplacement order (n T) ρ :=
    ((div_le_iff₀ hb).mp huT).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hread) ((by positivity : 0 ≤ 2/b).trans huT))
  have hp : (0 : ℝ) < Ncount 0 T := zero_lt_one.trans_le hN
  have hw : (Ncount 0 T : ℝ)^2 ≤
      Real.exp (u T * Real.log (Ncount 0 T) * passageDisplacement order (n T) ρ) := by
    calc
      _ = Real.exp (2 * Real.log (Ncount 0 T)) := by
        rw [two_mul, Real.exp_add, Real.exp_log hp, sq]
      _ ≤ _ := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hm
        (Real.log_nonneg hN)).trans_eq (by ring))
  apply (tiltedOriginCDF_le_of_copy order hi _ hs hρT).trans
  apply (div_le_div_of_nonneg_left hp.le (by positivity) hw).trans
  exact le_of_eq (by field_simp)

/-- Every fixed finite level loses all its mass if RH fails. -/
theorem tiltedOriginCDF_escape (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    (h : ¬ RiemannHypothesis) (s : ℝ) :
    Tendsto (fun T => tiltedOriginCDF order (n T) T (u T * Real.log (Ncount 0 T)) s)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop edge_count_atTop)
  · filter_upwards with T
    unfold tiltedOriginCDF edgePartition
    apply div_nonneg
    · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  · filter_upwards [tiltedOriginCDF_eventually_small order hn hu h,
      (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop s] with T hT hs
    exact hT s hs

private theorem displacement_zero_of_RH (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (h : RiemannHypothesis) (c : Copies T) :
    passageDisplacement order n c.1.1 = 0 :=
  le_antisymm (((passageDisplacement_le order hn _).trans
    (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
    (passageDisplacement_nonneg _ _ _)

theorem tiltedOriginCDF_at_cap_of_RH (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hN : 0 < Ncount 0 T) (τ : ℝ) (h : RiemannHypothesis) :
    tiltedOriginCDF order n T τ (passageEdgeThreshold n 0) = 1 := by
  have hle (c : Copies T) : markedOriginScore order n c.1.1 ≤ passageEdgeThreshold n 0 := by
    rw [markedOriginScore, ← not_lt, passageEdge_exceeds_iff order hn (le_refl 0),
      displacement_zero_of_RH order hn h c]
    exact lt_irrefl _
  simp only [tiltedOriginCDF, edgePartition, displacement_zero_of_RH order hn h, hle,
    if_true, mul_zero, Real.exp_zero, edge_copy_sum_one]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- Absolute tail resolution can be replaced by a fixed mass test in the
tilted law. The price is the exponential change of sampling probabilities. -/
theorem cofinal_tilted_cap_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    (∃ᶠ T : ℝ in atTop, 1/2 < tiltedOriginCDF order (n T) T
      (u T * Real.log (Ncount 0 T)) (passageEdgeThreshold (n T) 0)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hneg
    obtain ⟨T,ht,hs,hN⟩ := (h.and_eventually
      ((tiltedOriginCDF_eventually_small order hn hu hneg).and
        (edge_count_atTop.eventually_ge_atTop 2))).exists
    exact (not_le_of_gt ht) ((hs _ le_rfl).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) hN))
  · intro h
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos] with T hi hN
    rw [tiltedOriginCDF_at_cap_of_RH order hi hN _ h]
    norm_num

/-- On the line the reflected law agrees exactly with the ordinary
one-ordinate law, for every temperature on the cubic schedule. -/
theorem tiltedOriginCDF_eq_occurrenceCDF_of_RH {T : ℝ} (hn : 0 < rows T)
    (τ s : ℝ) (h : RiemannHypothesis) :
    tiltedOriginCDF .decreasing (rows T) T τ s = occurrenceCDF T s := by
  have he (c : Copies T) : markedOriginScore .decreasing (rows T) c.1.1 =
      originScore T c.1.1.im := by
    have hz : c.1.1.re - 1/2 = 0 := abs_nonpos_iff.mp
      ((displacement_le_maximal c.1.2).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
    rw [markedOriginScore, hz, originScore, ← field_orbit .decreasing (rows T) (mesh T) 0]
    have hr (j : ℕ) : row .pareto (mesh T) 0 c.1.1.im j = row .orbit (mesh T) 0 c.1.1.im j := by
      funext t
      simp only [row, step, View.amplitude, zero_mul, Real.cosh_zero, one_mul]
    change field .pareto .decreasing (rows T) (mesh T) 0 c.1.1.im 0 0 = _
    simp only [field, hr]
  simp only [tiltedOriginCDF, edgePartition, occurrenceCDF, copyCDF, he,
    displacement_zero_of_RH .decreasing hn h, mul_zero, Real.exp_zero, edge_copy_sum_one]

/-- The ordinary limit is an input only in the RH-to-Airy direction.
The tilted limit at any single positive Airy level forces RH on its own. -/
theorem tiltedOriginCDF_airy_iff_RH {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) {s : ℝ}
    (hp : 0 < airyFredholm s)
    (hbase : Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s))) :
    Tendsto (fun T => tiltedOriginCDF .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) s) atTop (𝓝 (airyFredholm s)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hneg
    exact hp.ne' (tendsto_nhds_unique h
      (tiltedOriginCDF_escape .decreasing cubic_schedule_limits.rows_atTop hu hneg s))
  · intro h
    apply hbase.congr'
    filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hi
    exact (tiltedOriginCDF_eq_occurrenceCDF_of_RH hi _ s h).symm

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
