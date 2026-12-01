import RiemannResearch.Analysis.ActualHalfBlockTransport
import RiemannResearch.Analysis.ActualHorizontalHalfTurnMatching
import RiemannResearch.Analysis.ActualMovingArcDiscrepancy
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MovingOrdinatePhysicalMoments
import Mathlib.Tactic

/-! # Moving-frequency chronological half-turns and arc bounds

The finite coupling counts analytic multiplicities. Its aggregate rate follows
from the ordinary Fujii count-window moment (GLSS, arXiv:2503.15449,
Proposition 2 and the Riemann–von Mangoldt drift). The all-arc estimate uses
the translated count moment at twice the ceiling of log(2+q), as in
Tsang's Theorem 4, stated in Trudgian, *On the success and failure of Gram's
Law and the Rosser Rule*, Theorem 5.1. See ActualHalfPeriodOrdinateMatching.md.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- The paper's ordinary count-window second moment, in the finite occurrence
cutoff normalization. The integration includes the clipped final window. -/
def FujiiCountVariance : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ v ∈ Icc (0 : ℝ) 1,
    (∫ a in (0 : ℝ)..T, (((halfBlockCopies T a v).card : ℝ) -
      v * Real.log T / (2 * Real.pi)) ^ 2) ≤ T * A ^ 2 * Real.log (2 + v * Real.log T)

/-- The second-moment input in the published GLSS Proposition 2
normalization, on the actual gamma-centered discrepancy for positive widths. -/
def FujiiArgumentEstimate : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
    let L := Real.log T / (2 * Real.pi)
    |(∫ t in (0 : ℝ)..T, (ActualZeroDiscrepancy.discrepancy (t + s) -
        ActualZeroDiscrepancy.discrepancy t) ^ 2) - T * Real.log (2 + s * L) / Real.pi ^ 2| ≤
      A * T * Real.sqrt (Real.log (2 + s * L))

theorem fujiiCountVariance_of_argument (hf : FujiiArgumentEstimate) : FujiiCountVariance := by
  obtain ⟨A, hA, hF⟩ := hf
  have hraw : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..T, |ActualZeroDiscrepancy.discrepancy (t + s) -
        ActualZeroDiscrepancy.discrepancy t|^2) ≤ T * B ^ 2 * Real.log (2 + s * Real.log T) := by
    refine ⟨2 * (A + 1), by linarith, ?_⟩
    filter_upwards [hF, eventually_ge_atTop (2 : ℝ)] with T hf hT
    intro s hs
    have hT0 : 0 ≤ T := by linarith
    have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    let l := Real.log (2 + s * (Real.log T / (2 * Real.pi)))
    let b := Real.log (2 + s * Real.log T)
    have hlow : 1 / 2 ≤ l := (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [mul_nonneg hs.1 (div_nonneg hL (by positivity : 0 ≤ 2 * Real.pi))]))
    have hlb : l ≤ b := Real.log_le_log (by linarith [mul_nonneg hs.1 (div_nonneg hL (by positivity : 0 ≤ 2 * Real.pi))])
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_self hL
        (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)) hs.1))
    have hroot : Real.sqrt l ≤ 2 * l := by
      nlinarith [Real.sq_sqrt (show 0 ≤ l by linarith), Real.sqrt_nonneg l,
        mul_nonneg (show 0 ≤ l by linarith) (show 0 ≤ 2 * l - 1 by linarith)]
    simp_rw [sq_abs]
    rcases eq_or_lt_of_le hs.1 with h0|hpos
    · subst s
      simp only [add_zero, sub_self, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero,
        zero_mul]
      exact mul_nonneg (mul_nonneg hT0 (sq_nonneg _)) (Real.log_nonneg (by norm_num))
    have H := (abs_le.mp (hf s hpos hs.2)).2
    change (∫ t in (0 : ℝ)..T, (ActualZeroDiscrepancy.discrepancy (t + s) -
      ActualZeroDiscrepancy.discrepancy t) ^ 2) - T * l / Real.pi ^ 2 ≤ A * T * Real.sqrt l at H
    have hmain := div_le_self (mul_nonneg hT0 (by linarith : 0 ≤ l))
      (show 1 ≤ Real.pi ^ 2 by nlinarith [Real.pi_gt_three])
    have hcoeff : 1 + 2 * A ≤ (2 * (A + 1)) ^ 2 := by nlinarith [sq_nonneg A]
    have hLhs := mul_le_mul_of_nonneg_left hroot (mul_nonneg hA hT0)
    calc
      _ ≤ T * (1 + 2 * A) * l := by linarith only [H, hmain, hLhs]
      _ ≤ T * (2 * (A + 1)) ^ 2 * l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hT0) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlb (by positivity)
  obtain ⟨B, hB, hwin⟩ := MovingOrdinateArc.clipped_count_variance_of_argument hraw
  refine ⟨B, hB, ?_⟩
  filter_upwards [hwin] with T H s hs
  have he (t : ℝ) : ((halfBlockCopies T t s).card : ℝ) =
      (Zeta23.Ncount (max 0 t) (min T (t + s)) : ℝ) := by
    rw [← MovingOrdinateArc.clipped_height_count_eq]
    symm
    exact Finset.sum_boole _ _
  simp_rw [he]
  exact H s hs

/-- Uniform chronological matching from the ordinary Fujii count moment.
The chosen grid leaves at most four half-block lengths at the upper boundary. -/
theorem chronological_matching_of_fujii (hF : FujiiCountVariance) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 → 2 ≤ h * Real.log T →
      ∃ M : ℕ, ∃ θ ∈ Icc (0 : ℝ) (2 * h), cutoffMatchingCost T h θ M / (Zeta23.Ncount 0 T : ℝ) ≤
        C * (Real.sqrt (Real.log (2 + h * Real.log T)) / (h * Real.log T)) := by
  obtain ⟨A, hA, hvar⟩ := hF
  obtain ⟨K, hK, hend⟩ := exists_boundary_log_bound
  let c := 1 / (16 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨K / c + 2 * (2 * A / c), by positivity, ?_⟩
  filter_upwards [hvar, eventually_count_ge_log, eventually_ge_atTop (9 : ℝ)] with T hv hcount hT
  intro h hh hh' hq
  have hTp : 0 < T := by linarith
  let L := Real.log T
  let q := h * L
  let M := ⌊(T - 2 * h) / (2 * h)⌋₊
  let d := (M : ℝ) * (2 * h)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hq' : 0 < q := mul_pos hh hL
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdmax : d ≤ T - 2 * h :=
    (le_div_iff₀ (by positivity : 0 < 2 * h)).mp (Nat.floor_le (div_nonneg (by linarith) (by positivity)))
  have hdmin : T - 2 * h < d + 2 * h := by
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * h)).mp (Nat.lt_floor_add_one ((T - 2 * h) / (2 * h)))
    dsimp [d, M] at *
    linarith
  change c * T * L ≤ (Zeta23.Ncount 0 T : ℝ) at hcount
  have hN : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  let r := Real.sqrt (Real.log (2 + q))
  have hlg : 1 ≤ Real.log (2 + q) :=
    (Real.le_log_iff_exp_le (by linarith : 0 < 2 + q)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hr : 1 ≤ r := by dsimp [r]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log (2 + q)), Real.sqrt_nonneg (Real.log (2 + q))]
  have hnorm : T ≤ ((Zeta23.Ncount 0 T : ℝ) / c) / L := by
    apply (le_div_iff₀ hL).mpr
    apply (le_div_iff₀ hc).mpr
    linarith only [hcount]
  refine ⟨M, chronological_matching_of_window_imbalance T M hh hq hN (by positivity : 0 < 2 * A / c) ?_ ?_⟩
  · intro v hvm
    have hlv : Real.log (2 + v * L) ≤ Real.log (2 + q) :=
      Real.log_le_log (by nlinarith [mul_nonneg hvm.1 hL.le])
        (by dsimp [q]; linarith only [mul_le_mul_of_nonneg_right hvm.2 hL.le])
    have hv' := hv v ⟨hvm.1, hvm.2.trans hh'⟩
    have hb : (∫ a in (0 : ℝ)..T, (((halfBlockCopies T a v).card : ℝ) - v * L / (2 * Real.pi)) ^ 2)
        ≤ T * (A * r) ^ 2 := by
      apply hv'.trans
      dsimp [r]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact (mul_le_mul_of_nonneg_left hlv (by positivity : 0 ≤ T * A ^ 2)).trans_eq (by ring)
    have hi := imbalance_integral_of_count_variance hd hh.le (show d + h ≤ T by linarith)
      (mul_pos hA (by linarith : 0 < r)) hb
    apply hi.trans
    calc
      2 * T * (A * r) ≤ 2 * (((Zeta23.Ncount 0 T : ℝ) / c) / L) * (A * r) := by
        nlinarith only [mul_le_mul_of_nonneg_right hnorm (mul_nonneg hA.le (by linarith : 0 ≤ r))]
      _ = (2 * A / c) * (Zeta23.Ncount 0 T : ℝ) * h * (r / q) := by dsimp [q]; field_simp
  · intro θ hθ
    have hb := hend T h θ M hT hh.le hh' hθ (by change θ + d ≤ T; linarith [hθ.2])
      (by change T - (θ + d) ≤ 4 * h; linarith [hθ.1])
    have hscale : T ≤ ((Zeta23.Ncount 0 T : ℝ) / c) * (r / q) := by
      have hqL : q ≤ L := by dsimp [q]; nlinarith only [mul_le_mul_of_nonneg_right hh' hL.le]
      have hinv : 1 / L ≤ r / q := (div_le_div_iff₀ hL hq').mpr
        (by nlinarith only [hqL, mul_le_mul_of_nonneg_right hr hL.le])
      exact hnorm.trans (by simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (Zeta23.Ncount 0 T : ℝ) / c))
    apply hb.trans
    have hLT : L ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left (hLT.trans hscale) hK.le).trans_eq (by ring)

/-- The quantitative trimming used for any disjoint matching. Each rejected
pair removes two labels. -/
theorem halfTurn_trim_bound {ι : Type*} [Fintype ι] (err : ι → ℝ)
    (he : ∀ i, 0 ≤ err i) (U : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ε * ((U : ℝ) + 2 * ((Finset.univ.filter (fun i => ε < err i)).card : ℝ)) ≤
      2 * ((U : ℝ) + ∑ i, err i) := by
  let bad := Finset.univ.filter (fun i => ε < err i)
  have hb : (bad.card : ℝ) * ε ≤ ∑ i, err i := calc
    _ = ∑ _i ∈ bad, ε := by simp
    _ ≤ ∑ i ∈ bad, err i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => he i
  change ε * ((U : ℝ) + 2 * (bad.card : ℝ)) ≤ _
  have hu := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg U : 0 ≤ (U : ℝ))
  nlinarith only [hb, hu, Nat.cast_nonneg U (α := ℝ)]

/-- Trimming at the square root of the cost rate controls the exceptional
fraction; every retained pair separately has relative error at most √b. -/
theorem halfTurn_trim_fraction {ι : Type*} [Fintype ι] (err : ι → ℝ)
    (he : ∀ i, 0 ≤ err i) (U : ℕ) {N b C : ℝ} (hN : 0 < N)
    (hb : 0 < b) (hb' : b ≤ 1) (hcost : ((U : ℝ) + ∑ i, err i) / N ≤ C * b) :
    ((U : ℝ) + 2 * ((Finset.univ.filter (fun i => Real.sqrt b < err i)).card : ℝ)) / N ≤
      2 * C * Real.sqrt b := by
  have hs := Real.sqrt_pos.mpr hb
  have hs1 : Real.sqrt b ≤ 1 := by nlinarith [Real.sq_sqrt hb.le]
  have hm := halfTurn_trim_bound err he U hs hs1
  have hc := (div_le_iff₀ hN).mp hcost
  apply (div_le_iff₀ hN).mpr
  apply le_of_mul_le_mul_left _ hs
  calc
    _ ≤ _ := hm
    _ ≤ 2 * (C * b * N) := by linarith
    _ = _ := by linear_combination -2*C*N * Real.sq_sqrt hb.le

theorem halfTurn_rate_tendsto {q : ℝ → ℝ} (hq : Tendsto q atTop atTop) :
    Tendsto (fun T => Real.sqrt (Real.log (2 + q T)) / q T) atTop (𝓝 0) := by
  have hs : Tendsto (fun T => Real.sqrt (q T)) atTop atTop := Real.tendsto_sqrt_atTop.comp hq
  have hlim : Tendsto (fun T => 2 / Real.sqrt (q T)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hq.eventually_ge_atTop 2] with T hT
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  · filter_upwards [hq.eventually_ge_atTop 2] with T hT
    have hp : 0 < q T := by linarith
    have hl : 0 ≤ Real.log (2 + q T) := Real.log_nonneg (by linarith)
    have hsl : Real.sqrt (Real.log (2 + q T)) ≤ 2 * Real.sqrt (q T) := by
      nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + q T),
        Real.sq_sqrt hl, Real.sq_sqrt hp.le, Real.sqrt_nonneg (q T),
        Real.sqrt_nonneg (Real.log (2 + q T))]
    apply (div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsl (Real.sqrt_nonneg (q T)), Real.sq_sqrt hp.le]

theorem halfTurn_chord_of_relative_gap {u h a b ε : ℝ} (hu : u ≠ 0)
    (hh : h = Real.pi / |u|) (hgap : |b - a - h| ≤ ε * h) :
    ‖phase u b + phase u a‖ ≤ Real.pi * ε := by
  have hπ : |u| * h = Real.pi := by rw [hh]; field_simp [abs_ne_zero.mpr hu]
  have hp : phase u h = -1 := by
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hn : u * h = -Real.pi := by rw [abs_of_neg hneg] at hπ; linarith
      rw [phase, hn, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    · rw [hh, abs_of_pos hpos]
      exact phase_half_period hu
  calc
    _ ≤ |u| * |b - (a + h)| := halfTurn_phase_error_le u a b h hp
    _ ≤ |u| * (ε * h) := mul_le_mul_of_nonneg_left (by simpa [sub_add_eq_sub_sub] using hgap) (abs_nonneg _)
    _ = _ := by linear_combination ε * hπ

theorem moving_halfTurn_scales {u : ℝ → ℝ}
    (hu : Tendsto (fun T => |u T|) atTop atTop)
    (hsmall : Tendsto (fun T => |u T| / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => Real.pi / |u T|) atTop (𝓝 0) ∧
      Tendsto (fun T => (Real.pi / |u T|) * Real.log T) atTop atTop := by
  refine ⟨tendsto_const_nhds.div_atTop hu, tendsto_atTop.2 ?_⟩
  intro b
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [hsmall.eventually_lt_const (div_pos Real.pi_pos hB),
    hu.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)] with T h huT hT
  have hL := Real.log_pos hT
  have hh := (div_lt_div_iff₀ hL hB).mp h
  have hb := le_max_left b (1 : ℝ)
  calc
    b ≤ B := hb
    _ ≤ (Real.pi * Real.log T) / |u T| := (le_div_iff₀ huT).mpr (by linarith only [hh])
    _ = _ := by ring

theorem moving_chronological_matching {u : ℝ → ℝ} (hF : FujiiCountVariance)
    (hu : Tendsto (fun T => |u T|) atTop atTop)
    (hsmall : Tendsto (fun T => |u T| / Real.log T) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let h := Real.pi / |u T|
      let q := h * Real.log T
      ∃ M : ℕ, ∃ θ ∈ Icc (0 : ℝ) (2 * h), cutoffMatchingCost T h θ M / (Zeta23.Ncount 0 T : ℝ) ≤
        C * (Real.sqrt (Real.log (2 + q)) / q) := by
  obtain ⟨C, hC, hmatch⟩ := chronological_matching_of_fujii hF
  obtain ⟨hh, hq⟩ := moving_halfTurn_scales hu hsmall
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmatch, hu.eventually_gt_atTop 0, hh.eventually_lt_const zero_lt_one,
    hq.eventually_ge_atTop 2] with T hmatch hu hh hq
  exact hmatch _ (div_pos Real.pi_pos hu) hh.le hq

/-- Uniform trimming for actual disjoint chronological pairs. Outside the
exceptional occurrences, each retained gap has relative error at most √b and
its phase differs from an exact half-turn by at most π√b. -/
theorem moving_retained_halfTurns {u : ℝ → ℝ} (hf : FujiiArgumentEstimate)
    (hu : Tendsto (fun T => |u T|) atTop atTop)
    (hsmall : Tendsto (fun T => |u T| / Real.log T) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let h := Real.pi / |u T|
      let q := h * Real.log T
      let b := Real.sqrt (Real.log (2 + q)) / q
      ∃ M : ℕ, ∃ θ ∈ Icc (0 : ℝ) (2 * h),
        let P := ChronologicalPairs T h θ M
        let err := relativeGapError T h θ (M := M)
        let bad := Finset.univ.filter (fun p : P => Real.sqrt b < err p)
        (((chronologicalUnused T h θ M).card : ℝ) + 2 * (bad.card : ℝ)) /
          (Zeta23.Ncount 0 T : ℝ) ≤ C * Real.sqrt b ∧
        ∀ p : P, p ∉ bad → err p ≤ Real.sqrt b ∧
          ‖phase (u T) (copyOrdinate T (chronologicalUpper T h θ p)) +
            phase (u T) (copyOrdinate T (chronologicalLower T h θ p))‖ ≤ Real.pi * Real.sqrt b := by
  classical
  obtain ⟨C, hC, H⟩ := moving_chronological_matching (fujiiCountVariance_of_argument hf) hu hsmall
  obtain ⟨_, hq⟩ := moving_halfTurn_scales hu hsmall
  have hb := halfTurn_rate_tendsto hq
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [H, hq.eventually_ge_atTop 2, hb.eventually_lt_const zero_lt_one,
    hu.eventually_gt_atTop 0, eventually_count_ge_log, eventually_gt_atTop (1 : ℝ)]
    with T H hq hb huT hcount hT
  let h := Real.pi / |u T|
  let q := h * Real.log T
  let b := Real.sqrt (Real.log (2 + q)) / q
  have hh : 0 < h := div_pos Real.pi_pos huT
  change 2 ≤ q at hq
  change b < 1 at hb
  obtain ⟨M, θ, hθ, hcost⟩ := H
  refine ⟨M, θ, hθ, ?_, ?_⟩
  · have hpos : 0 < b := div_pos (Real.sqrt_pos.mpr (Real.log_pos (by linarith))) (by linarith)
    have hN : 0 < (Zeta23.Ncount 0 T : ℝ) :=
      lt_of_lt_of_le (by have := Real.log_pos hT; positivity) hcount
    change cutoffMatchingCost T h θ M / _ ≤ C * b at hcost
    rw [cutoffMatchingCost_eq_unused_add_errors T θ hh] at hcost
    exact halfTurn_trim_fraction (relativeGapError T h θ (M := M))
      (fun p => div_nonneg (abs_nonneg _) hh.le) _ hN hpos hb.le hcost
  · intro p hp
    have he : relativeGapError T h θ p ≤ Real.sqrt b := by
      change p ∉ Finset.univ.filter (fun p : ChronologicalPairs T h θ M =>
        Real.sqrt b < relativeGapError T h θ p) at hp
      simpa using hp
    exact ⟨he, halfTurn_chord_of_relative_gap (abs_pos.mp huT) rfl ((div_le_iff₀ hh).mp he)⟩

/-- Even moment order for the geometric smoothing step, with no additive
increase in the order. -/
def halfTurnMomentOrder (q : ℝ) : ℕ := 2 * ⌈Real.log (2 + q)⌉₊

theorem halfTurn_all_arcs {T u K : ℝ} (hK : 0 ≤ K)
    (hq : 2 ≤ Real.pi * Real.log T / |u|)
    (hwin : let q := Real.pi * Real.log T / |u|
      ∀ a w : ℝ, 0 ≤ w → w ≤ 1 + 1 / q → ∃ (M : ℕ) (r : ℤ), 0 < M ∧
        (∀ s ∈ Icc a (a + 1), ∀ i : Copies T,
          Finset.Ioc ⌊s - u * copyOrdinate T i / (2 * Real.pi)⌋
            ⌊s + w - u * copyOrdinate T i / (2 * Real.pi)⌋ ⊆
            (Finset.range M).image (fun k : ℕ => -(r + (k : ℤ)))) ∧
        (∀ c d, IntervalIntegrable (fun v => |(M : ℝ) / Zeta23.Ncount 0 T *
          phaseWindowCount T u v w - w| ^ halfTurnMomentOrder q) volume c d) ∧
        IntervalIntegrable (fun s => |ordinatePhaseLift T u (s + w) - ordinatePhaseLift T u s - w| ^ halfTurnMomentOrder q)
          volume a (a + 1) ∧
        (∫ v in (a + r)..(a + r + M), |(M : ℝ) / Zeta23.Ncount 0 T * phaseWindowCount T u v w - w| ^ halfTurnMomentOrder q) ≤
          M * (K * Real.log (2 + q) / q) ^ halfTurnMomentOrder q)
    (a w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    let q := Real.pi * Real.log T / |u|
    |ordinatePhaseLift T u (a + w) - ordinatePhaseLift T u a - w| ≤
      (Real.exp 1 * K * Real.log (2 + q) + 1) / q := by
  let q := Real.pi * Real.log T / |u|
  change 2 ≤ q at hq
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  have hle : Real.log q ≤ (⌈Real.log (2 + q)⌉₊ : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith)).trans (Nat.le_ceil _)
  have ho : Real.log q ≤ (halfTurnMomentOrder q : ℝ) := by
    unfold halfTurnMomentOrder
    push_cast
    linarith
  have hp : 0 < halfTurnMomentOrder q := by exact_mod_cast (hlog.trans_le ho)
  exact ordinate_arc_of_translated_count_moments hK _ hp hq ho hwin a w hw

/-- Uniform actual-ordinate arc discrepancy, with the arithmetic hypothesis
stated directly as Tsang's theorem on the gamma-centered count discrepancy. -/
theorem halfTurn_all_arcs_of_tsang
    (ht : RiemannResearch.HighMomentTransfer.TsangHighMomentAsymptotic
      ActualZeroDiscrepancy.discrepancy) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ MovingOrdinateArc.halfTurnLoad T u → ∀ a : ℝ, ∀ w ∈ Icc (0 : ℝ) 1,
        |MovingOrdinateArc.arcFraction T u a w - w| ≤
          (1 + 2 * D * Real.log (2 + MovingOrdinateArc.halfTurnLoad T u)) /
            MovingOrdinateArc.halfTurnLoad T u :=
  MovingOrdinateArc.uniform_arc_discrepancy_of_dyadic
    (MovingOrdinateArc.dyadicArgumentMomentUpper_of_tsang ht)

/-- Conversion of the all-arc rate to the log-height scale, keeping the
frequency explicit. A fixed |u| gives log L/L; a square-root-log frequency
gives log L/√L. -/
theorem halfTurn_arc_rate_le {L u : ℝ} (hL : 2 ≤ L) (hu : Real.pi ≤ |u|) :
    Real.log (2 + Real.pi * L / |u|) / (Real.pi * L / |u|) ≤
      2 * |u| * Real.log L / (Real.pi * L) := by
  have hLp : 0 < L := by linarith
  have hv := Real.pi_pos.trans_le hu
  have hq : 0 < Real.pi * L / |u| := by positivity
  have hqL : Real.pi * L / |u| ≤ L := by
    apply (div_le_iff₀ hv).mpr
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hu hLp.le
  have hb : Real.log (2 + Real.pi * L / |u|) ≤ 2 * Real.log L := calc
    _ ≤ Real.log (L * L) := Real.log_le_log (by positivity) (by
      nlinarith [hqL, mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L + 1 by linarith)])
    _ = _ := by rw [Real.log_mul hLp.ne' hLp.ne']; ring
  exact (div_le_div_of_nonneg_right hb hq.le).trans_eq (by field_simp <;> ring)

end RiemannResearch.Analysis.ActualZeroOrdinate
