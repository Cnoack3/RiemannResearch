import RiemannResearch.Analysis.ActualZeroDensityFraction
import RiemannResearch.Analysis.RunEdgeQuantitative
import RiemannResearch.Analysis.RelativeLogError
import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp density estimates in the marked prefactor error

The scalar field envelope and the actual-zero density bound share one
exceptional set. Its width may depend on height, level, or the requested
error budget. The prefactor identity removes the tilt exactly, so the
resulting inequalities hold simultaneously for all real tilts.

The ordinary actual-ordinate CDF errors remain explicit premises.
The Ingham estimates below are supplied by the checked density theorem;
the alternative Selberg estimate keeps `UniformSelbergDensity a` visible.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine

/-- The common-array field envelope at an arbitrary horizontal cutoff. -/
def markedFieldBudget (T cut : ℝ) : ℝ :=
  3 * Real.sqrt 2 * Real.log (Real.log T) *
    (Real.exp (cut * Real.log (Real.log T)) - 1)

theorem markedFieldBudget_nonneg {T cut : ℝ}
    (hX : 0 ≤ Real.log (Real.log T)) (hcut : 0 ≤ cut) :
    0 ≤ markedFieldBudget T cut := by
  unfold markedFieldBudget
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hcut hX)))

/-- One height threshold works for all cutoffs, including moving ones. -/
theorem eventually_markedOriginScore_close_cut :
    ∀ᶠ T : ℝ in atTop, ∀ cut : ℝ, ∀ z : ℂ, |z.re - 1/2| ≤ cut →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤
        markedFieldBudget T cut := by
  unfold markedFieldBudget
  let K : Set (ℝ × ℝ) := {(0,0)}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  let p : K := ⟨(0,0),by simp [K]⟩
  filter_upwards [compact_duration K,
    (rowCount_tendsto (by norm_num : (0:ℝ)<1/5)).eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T htime hn hx cut ρ hcut
  let X := Real.log (Real.log T)
  let n := rows T
  let m := mesh T
  have hX : 0 ≤ X := (by norm_num : (0:ℝ)≤1).trans hx
  have hn3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hn0 : 0 < n := by change 3 ≤ n at hn; omega
  have hpow : (n:ℝ)^5 ≤ X := calc
    _ ≤ (X^(1/5:ℝ))^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (Real.rpow_nonneg hX (1/5:ℝ))) _
    _ = X := by rw [← Real.rpow_natCast,← Real.rpow_mul hX]; norm_num
  have hm : (m:ℝ) = (n:ℝ)^3 := by simp [m,mesh,n]
  have hdim : (dimension n m:ℝ) ≤ X := calc
    _ = 3*(n:ℝ)^4 := by simp only [dimension,Nat.cast_mul,Nat.cast_ofNat,hm]; ring
    _ ≤ (n:ℝ)^5 := by
      nlinarith only [mul_le_mul_of_nonneg_right hn3 (show 0 ≤ (n:ℝ)^4 by positivity)]
    _ ≤ _ := hpow
  have hn16 : (n:ℝ)^(1/6:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (1/6:ℝ) ≤ 1 by norm_num)
  have hsqrt : Real.sqrt (m:ℝ) ≤ (n:ℝ)^2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨sq_nonneg _,?_⟩
    rw [hm]
    calc
      (n:ℝ)^3 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn1 (by decide)
      _ = _ := by ring
  have hpf : (n:ℝ)^(1/6:ℝ) * Real.sqrt m ≤ X := calc
    _ ≤ (n:ℝ) * (n:ℝ)^2 :=
      mul_le_mul hn16 hsqrt (Real.sqrt_nonneg _) (Nat.cast_nonneg n)
    _ = (n:ℝ)^3 := by ring
    _ ≤ (n:ℝ)^5 := pow_le_pow_right₀ hn1 (by decide)
    _ ≤ X := hpow
  let A := Real.exp (|ρ.re-1/2| * X) - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (abs_nonneg _) hX))
  have hobs : dist (observation K .pareto .decreasing T ρ)
      (observation K .orbit .decreasing T ρ) ≤ 3 * Real.sqrt 2 * X * A := by
    apply (ContinuousMap.dist_le (show 0 ≤ 3 * Real.sqrt 2 * X * A by positivity)).2
    intro z
    rw [Real.dist_eq]
    have hb := field_difference .pareto .orbit .decreasing (n := n) (m := m) hn0
      (ρ.re-1/2) ρ.im _ _ X (htime z).1 hX
      (fun j _ hr => (logCell_le_dimension j hr).trans hdim)
    apply hb.trans
    calc
      (n:ℝ)^(1/6:ℝ) * Real.sqrt m * (Real.sqrt 2 * A) *
          (right n z.val.2-left n z.val.1) ≤ X * (Real.sqrt 2 * A) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpf (by positivity)) (htime z).2
          (sub_nonneg.mpr (htime z).1) (by positivity)
      _ = _ := by ring
  have hd := (ContinuousMap.dist_apply_le_dist
    (f := observation K .pareto .decreasing T ρ)
    (g := observation K .orbit .decreasing T ρ) p).trans hobs
  rw [observation_orbit,Real.dist_eq] at hd
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hcut hX)) 1

/-- The full curved Ingham density profile enters the prefactor estimate,
uniformly in strip width, comparison function, level, and real tilt. -/
theorem eventually_prefactor_error_ingham_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
      ∀ F : ℝ → ℝ, ∀ s ε : ℝ,
      s ≤ passageEdgeThreshold (rows T) 0 →
      OrdinaryEdgeError F T s (markedFieldBudget T δ) ε → ∀ τ : ℝ,
      |edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
        tiltedOriginCDF .decreasing (rows T) T τ s - F s| ≤
          edgeErrorBudget F s (markedFieldBudget T δ) ε (C * inghamFractionKernel T δ) := by
  obtain ⟨C,hC,htail⟩ := exceptional_fraction_ingham_sharp
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_markedOriginScore_close_cut,htail,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,eventually_count_pos]
    with T hgood htail hn hN δ hδ F s ε hs hbase τ
  exact tiltedOriginCDF_prefactor_error hn hN hs (hgood δ) (htail δ hδ) hbase τ

/-- The exact curved cutoff gives the prescribed exceptional budget exp(-g).
The common threshold is independent of the nonnegative margin g. -/
theorem eventually_prefactor_error_ingham_curved :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      ∀ F : ℝ → ℝ, ∀ s ε : ℝ,
      s ≤ passageEdgeThreshold (rows T) 0 →
      OrdinaryEdgeError F T s (markedFieldBudget T (curvedInghamMarkCut T g)) ε → ∀ τ : ℝ,
      |edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
        tiltedOriginCDF .decreasing (rows T) T τ s - F s| ≤
          edgeErrorBudget F s (markedFieldBudget T (curvedInghamMarkCut T g)) ε
            (C * Real.exp (-g)) := by
  obtain ⟨C,hC,htail⟩ := exceptional_fraction_ingham_curved
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_markedOriginScore_close_cut,htail,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,eventually_count_pos]
    with T hgood htail hn hN g hg F s ε hs hbase τ
  exact tiltedOriginCDF_prefactor_error hn hN hs (hgood (curvedInghamMarkCut T g))
    (htail g hg) hbase τ

/-- Each height and cutoff may use the better density estimate. The
stronger Selberg input is a theorem premise, not an implicit assumption. -/
theorem eventually_prefactor_error_selberg_ingham {a : ℝ} (hD : UniformSelbergDensity a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
      ∀ F : ℝ → ℝ, ∀ s ε : ℝ,
      s ≤ passageEdgeThreshold (rows T) 0 →
      OrdinaryEdgeError F T s (markedFieldBudget T δ) ε → ∀ τ : ℝ,
      |edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
        tiltedOriginCDF .decreasing (rows T) T τ s - F s| ≤
          edgeErrorBudget F s (markedFieldBudget T δ) ε
            (min (C * Real.exp (-(a*Real.log T)*δ)) (D * inghamFractionKernel T δ)) := by
  obtain ⟨C,D,hC,hD,htail⟩ := exceptional_fraction_selberg_ingham hD
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [eventually_markedOriginScore_close_cut,htail,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,eventually_count_pos]
    with T hgood htail hn hN δ hδ F s ε hs hbase τ
  exact tiltedOriginCDF_prefactor_error hn hN hs (hgood δ) (htail δ hδ) hbase τ

/-- Relative smallness of the curved error certificate gives positivity
and the centered logarithmic bound, simultaneously for every real tilt. -/
theorem eventually_centered_log_error_ingham_curved :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      ∀ F : ℝ → ℝ, ∀ s ε : ℝ,
      s ≤ passageEdgeThreshold (rows T) 0 → 0 < F s →
      OrdinaryEdgeError F T s (markedFieldBudget T (curvedInghamMarkCut T g)) ε →
      let η := edgeErrorBudget F s (markedFieldBudget T (curvedInghamMarkCut T g)) ε
        (C * Real.exp (-g))
      η ≤ F s / 2 → ∀ τ : ℝ,
      0 < tiltedOriginCDF .decreasing (rows T) T τ s ∧
        |(-Real.log (tiltedOriginCDF .decreasing (rows T) T τ s) -
          Real.log (edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ))) +
            Real.log (F s)| ≤ 2 * η / F s := by
  obtain ⟨C,hC,hprefactor⟩ := eventually_prefactor_error_ingham_curved
  refine ⟨C,hC,?_⟩
  filter_upwards [hprefactor,cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos] with T h hn hN g hg F s ε hs hpos hbase
  dsimp only
  intro hsmall τ
  have he := h g hg F s ε hs hbase 0
  rw [tiltedOriginCDF_prefactor_eq hn hN hs 0] at he
  exact tiltedOriginCDF_centered_log_error hn hN hs hpos he hsmall τ

/-- Exact relative error decomposition. Ordinary neighboring CDF errors
and the modulus remain separate from the tuned exceptional budget. -/
theorem edgeErrorBudget_log_margin_ratio {F : ℝ → ℝ} {s B ε C h : ℝ}
    (hf : 0 < F s) :
    edgeErrorBudget F s B ε (C * Real.exp (-(-Real.log (F s) + h))) / F s =
      ε / F s + C * Real.exp (-h) + edgeCDFModulus F s B / F s := by
  rw [edgeErrorBudget, add_div, add_div, mul_div_assoc, exp_neg_log_margin_div hf]

#print axioms edgeErrorBudget_log_margin_ratio
#print axioms eventually_prefactor_error_ingham_sharp
#print axioms eventually_prefactor_error_ingham_curved
#print axioms eventually_prefactor_error_selberg_ingham
#print axioms eventually_centered_log_error_ingham_curved

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
