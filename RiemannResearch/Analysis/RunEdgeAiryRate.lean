import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroDensityFraction
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.PrimePassageCDFBand
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.PrimePassageUniformRate
import RiemannResearch.Analysis.RelativeLogError
import RiemannResearch.Analysis.RunEdgeCofinalSecant
import RiemannResearch.Analysis.RunEdgePrefactorSecant
import RiemannResearch.Analysis.RunPrimeEdge
import RiemannResearch.Analysis.RunEdgeCoshBudget
import RiemannResearch.Analysis.RunEdgeQuantitative
import RiemannResearch.Analysis.RunEdgeUniformTransfer
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the actual occurrence comparison to the marked Airy rate

The first comparison is an unconditional two-sided band at the independent
grid, via the actual arithmetic theorem in PrimePassageUniformRate. Its
horizontal and vertical errors stay separate. The Airy conclusions use
that module's three explicit model inputs. In particular, a statement
about independent rewards alone is never applied to the zero ordinates.
See MARKED_AIRY_PREFACTOR_BOUNDS.md.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open Cells SparseCells ActualZeroOrdinate GUEHermite.SoftEdge

theorem markedEdgeCDF_cosh_band {T : ℝ} (hn : 0 < rows T) (δ : ℝ) :
    CDFBand (markedEdgeCDF T) (occurrenceCDF T) (coshFieldBudget (rows T) δ)
      (strictTail T δ / (Ncount 0 T : ℝ)) := by
  intro s
  have h := markedEdgeCDF_sandwich (markedOriginScore_close_cosh (δ := δ) hn) s
  exact ⟨sub_le_iff_le_add.mpr h.1, h.2⟩

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- The actual marked sample versus the independent grid, simultaneously
for all cutoffs and levels. The comparison has no Airy premise. -/
theorem marked_grid_cdf_band (hK : (0, 0) ∈ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ,
      CDFBand (markedEdgeCDF T)
        (fieldCDF K ⟨(0, 0), hK⟩ (gridLaw K (rows T) (mesh T) rewardLaw))
        (coshFieldBudget (rows T) δ + 1 / (rows T : ℝ))
        (strictTail T δ / (Ncount 0 T : ℝ) +
          (12 * Real.sqrt 2 * (rows T : ℝ) * fejerError (rows T) (mesh T)
            + C * modeError (rows T) (mesh T) T)) := by
  obtain ⟨C,hC,h⟩ := occurrence_grid_cdf_band K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [h,cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hb hn δ
  exact (markedEdgeCDF_cosh_band hn δ).trans hb

/-- A global finite error certificate. The conditions on s are imposed
only for the tilted readings. -/
def MarkedAiryBound (T η : ℝ) : Prop :=
  ∀ s : ℝ, |markedEdgeCDF T s - airyFredholm s| ≤ η ∧
    (s ≤ passageEdgeThreshold (rows T) 0 → ∀ c : ℝ, 0 < c → c ≤ airyFredholm s →
      η ≤ c / 2 → EdgeReadings T s (airyFredholm s) η c)

private theorem airy_bound_of_error {T η : ℝ} (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    (h : ∀ s, |markedEdgeCDF T s - airyFredholm s| ≤ η) : MarkedAiryBound T η :=
  fun s => ⟨h s, fun hs _ hc hf => edgeReadings_of_error hn hN hs hc hf (h s)⟩

variable (hK : (0, 0) ∈ K)
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (hKMT : KMTTheoremOneAt μ rewardLaw) (hGUE : WienerOriginGUE K hK)
  {F : ℝ → ℝ} (edge : MovingHermiteEdge F)

include hK hKMT hGUE edge in
/-- Uniform in the cutoff and its certified exceptional fraction. -/
theorem marked_airy_cosh_rate :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ᶠ T : ℝ in atTop, ∀ δ E : ℝ,
      strictTail T δ / (Ncount 0 T : ℝ) ≤ E →
      MarkedAiryBound T (E + A * cubicRate (rows T) + L * coshFieldBudget (rows T) δ) := by
  obtain ⟨A,hA,hr⟩ := occurrenceCDF_uniform_rate K hK μ hKMT hGUE edge
  obtain ⟨L,hL,hl⟩ := edge.modulus
  have ha (x y : ℝ) : |airyFredholm x - airyFredholm y| ≤ L * |x-y| := by
    rw [airyFredholm, airyFredholm, (edge.series x).tsum_eq, (edge.series y).tsum_eq]
    exact hl x y
  refine ⟨A,L,hA,hL,?_⟩
  filter_upwards [hr,cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos] with T h hn hN δ E he
  apply airy_bound_of_error hn hN
  intro s
  exact ((markedEdgeCDF_cosh_band hn δ).error (coshFieldBudget_nonneg _ _) h ha s).trans
    (add_le_add (add_le_add he le_rfl) le_rfl)

include hK hKMT hGUE edge in
/-- Curved Ingham choice, simultaneous in all nonnegative moving margins. -/
theorem marked_airy_curved_rate :
    ∃ A L C : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      MarkedAiryBound T (C * Real.exp (-g) + A * cubicRate (rows T) +
        L * coshFieldBudget (rows T) (curvedInghamMarkCut T g)) := by
  obtain ⟨A,L,hA,hL,h⟩ := marked_airy_cosh_rate K hK μ hKMT hGUE edge
  obtain ⟨C,hC,hc⟩ := exceptional_fraction_ingham_curved
  refine ⟨A,L,C,hA,hL,hC,?_⟩
  filter_upwards [h,hc] with T ht htail g hg
  exact ht _ _ (htail g hg)

include hK hKMT hGUE edge in
/-- The smaller applicable density cost at each cutoff. The Selberg
provider is an additional, explicit hypothesis. -/
theorem marked_airy_selberg_ingham_rate {a : ℝ} (hd : UniformSelbergDensity a) :
    ∃ A L C D : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 < C ∧ 0 < D ∧
      ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
        MarkedAiryBound T (min (C * Real.exp (-(a*Real.log T)*δ))
          (D * inghamFractionKernel T δ) + A * cubicRate (rows T) +
          L * coshFieldBudget (rows T) δ) := by
  obtain ⟨A,L,hA,hL,h⟩ := marked_airy_cosh_rate K hK μ hKMT hGUE edge
  obtain ⟨C,D,hC,hD,hc⟩ := exceptional_fraction_selberg_ingham hd
  refine ⟨A,L,C,D,hA,hL,hC,hD,?_⟩
  filter_upwards [h,hc] with T ht htail δ hδ
  exact ht _ _ (htail δ hδ)

/-- For the order of magnitude alone, the coarser Ingham transport
already costs at most one inverse rank, even after fixed multipliers. -/
theorem ingham_transport_le_cubicRate (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∀ᶠ T : ℝ in atTop,
      C / (Real.log T)^2 + L * inghamFieldBudget T ≤ cubicRate (rows T) := by
  let k := 9 * Real.sqrt 2 * Real.exp 1
  have hk : 0 ≤ k := by unfold k; positivity
  have hu := (loglog_power_over_log 4).const_mul (C + L*k)
  rw [mul_zero] at hu
  filter_upwards [hu.eventually_le_const zero_lt_one,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      cubic_schedule_limits.rows_atTop)).eventually_ge_atTop 1] with T ht ht1 hx hn hnlog
  let X := Real.log (Real.log T)
  let n : ℝ := rows T
  have hx1 : 1 ≤ X := hx
  have hx0 : 0 < X := zero_lt_one.trans_le hx1
  have ht0 : 0 < Real.log T := zero_lt_one.trans_le ht1
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hnx : n ≤ X := (Nat.floor_le (Real.rpow_nonneg hx0.le (1/5:ℝ))).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1/5:ℝ) ≤ 1 by norm_num))
  have hc : C / (Real.log T)^2 ≤ C * (X^3 / Real.log T) := by
    calc
      _ ≤ C / Real.log T := div_le_div_of_nonneg_left hC ht0 (by nlinarith)
      _ ≤ C * (X^3 / Real.log T) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ hx1)) ht0.le
  calc
    _ ≤ (C + L*k) * (X^3 / Real.log T) := by
      rw [add_mul, mul_assoc L]
      exact add_le_add hc le_rfl
    _ ≤ 1 / n := by
      apply (le_div_iff₀ hn0).mpr
      calc
        _ ≤ (C + L*k) * (X^3 / Real.log T) * X :=
          mul_le_mul_of_nonneg_left hnx (by positivity)
        _ = (C + L*k) * (X^4 / Real.log T) := by ring
        _ ≤ 1 := ht
    _ ≤ n ^ (-1 / 3:ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ ≤ cubicRate (rows T) := le_mul_of_one_le_right (by positivity)
      ((show 1 ≤ Real.log n from hnlog).trans (Real.log_le_log hn0 (by change n ≤ 2*n; linarith)))

include hK hKMT hGUE edge in
/-- The marked sample preserves the entire ordinary cubic rate. -/
theorem marked_airy_cubic_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, MarkedAiryBound T (A * cubicRate (rows T)) := by
  obtain ⟨A,hA,hr⟩ := occurrenceCDF_uniform_rate K hK μ hKMT hGUE edge
  obtain ⟨L,hL,hl⟩ := edge.modulus
  have ha (x y : ℝ) : |airyFredholm x - airyFredholm y| ≤ L * |x-y| := by
    rw [airyFredholm, airyFredholm, (edge.series x).tsum_eq, (edge.series y).tsum_eq]
    exact hl x y
  obtain ⟨C,hC,hc⟩ := exceptional_fraction_ingham
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [hr, hc, eventually_markedOriginScore_close_ingham,
    ingham_transport_le_cubicRate C L hC.le hL,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with T h he hg ht hn hN hlog hx
  apply airy_bound_of_error hn hN
  intro s
  have hb : 0 ≤ inghamFieldBudget T := by unfold inghamFieldBudget; positivity
  have hbase : OrdinaryEdgeError airyFredholm T s (inghamFieldBudget T) (A * cubicRate (rows T)) :=
    ⟨h _, h _⟩
  refine (markedEdgeCDF_error hg he hbase).trans ?_
  have hm := edgeCDFModulus_le hb (fun x => ha x s)
  unfold edgeErrorBudget
  linarith only [hm,ht]

include hK hKMT hGUE edge in
/-- At moving levels only the displayed rate relative to the Airy value
must vanish. The tilt in the first two conclusions is arbitrary. The last
conclusion tests the upper endpoint u log N against any lower tilt in range. -/
theorem marked_airy_moving (τ : ℝ → ℝ) {s u a : ℝ → ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < airyFredholm (s T))
    (hr : Tendsto (fun T => cubicRate (rows T) / airyFredholm (s T)) atTop (𝓝 0))
    (hu : Tendsto u atTop atTop)
    (ha : ∀ᶠ T : ℝ in atTop, 0 ≤ a T ∧ a T < u T * Real.log (Ncount 0 T)) :
    Tendsto (fun T => (edgePartition .decreasing (rows T) T (τ T) /
      (Ncount 0 T : ℝ) * tiltedOriginCDF .decreasing (rows T) T (τ T) (s T)) /
        airyFredholm (s T)) atTop (𝓝 1) ∧
    Tendsto (fun T => (-Real.log (tiltedOriginCDF .decreasing (rows T) T (τ T) (s T)) -
      Real.log (edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ))) +
        Real.log (airyFredholm (s T))) atTop (𝓝 0) ∧
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T
      (a T) (u T * Real.log (Ncount 0 T)) (s T)) atTop (𝓝 PrimeRuns.primeTailExponent) := by
  obtain ⟨A,_,h⟩ := marked_airy_cubic_rate K hK μ hKMT hGUE edge
  have he : ∀ᶠ T : ℝ in atTop,
      |markedEdgeCDF T (s T) - airyFredholm (s T)| ≤ A * cubicRate (rows T) :=
    h.mono fun T ht => (ht (s T)).1
  have hrel : Tendsto (fun T => A * cubicRate (rows T) / airyFredholm (s T)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using hr.const_mul A
  refine ⟨tiltedOriginCDF_moving_relative_tendsto τ hs hp he hrel,
    tiltedOriginCDF_moving_centered_log_tendsto τ hs hp he hrel, ?_⟩
  apply (edgeSecant_upper_prime_limit .decreasing cubic_schedule_limits.rows_atTop hu ha hs).congr'
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0, eventually_count_pos,
    hs, hp, he, hrel.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with T hn hN hcap hf herr hh
  have hhalf := (div_le_iff₀ hf).mp hh
  have hpos := pos_of_abs_sub_le_half hf herr (by linarith only [hhalf])
  exact (rawEdgeSecant_eq_edgeSecant hn hN hcap hpos _ _).symm

#print axioms marked_airy_moving
#print axioms marked_grid_cdf_band
#print axioms marked_airy_curved_rate
#print axioms marked_airy_selberg_ingham_rate
#print axioms marked_airy_cubic_rate

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
