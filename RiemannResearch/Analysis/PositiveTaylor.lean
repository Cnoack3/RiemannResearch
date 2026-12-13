import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pringsheim's theorem for scalar complex Taylor series
Source: Flajolet and Sedgewick, Analytic Combinatorics, Theorem IV.6
(positive real singularity). The reindexing below uses the equivalence
from Mathlib.Analysis.Analytic.ChangeOrigin in the reverse direction.
-/
noncomputable section
open Filter Set FormalMultilinearSeries
open scoped Topology ENNReal NNReal

namespace RiemannResearch.Analysis.PositiveTaylor

def series (c : ℕ → ℝ) := ofScalars ℂ (fun n => (c n : ℂ))

theorem le_radius {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable fun n => c n * r ^ n) :
    ENNReal.ofReal r ≤ (series c).radius := by
  let R : ℝ≥0 := ⟨r,hr⟩
  rw [show ENNReal.ofReal r = (R : ℝ≥0∞) by exact ENNReal.ofReal_coe_nnreal (p := R)]
  apply FormalMultilinearSeries.le_radius_of_summable
  apply hs.congr
  intro n
  simp only [series, ofScalars_norm, Complex.norm_real, Real.norm_of_nonneg (hc n)]
  rfl

theorem shift_lower {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : (x : ℂ) ∈ Metric.eball (0 : ℂ) (series c).radius)
    (hy' : (y : ℂ) ∈ Metric.eball (0 : ℂ) ((series c).changeOrigin (x : ℂ)).radius) :
    ENNReal.ofReal (x + y) ≤ (series c).radius := by
  let p := series c
  let f : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) → ℂ := fun s =>
    p.changeOriginSeriesTerm s.1 s.2.1 s.2.2 s.2.2.2 (fun _ => (x : ℂ)) fun _ => (y : ℂ)
  have hp : 0 < p.radius := lt_of_le_of_lt zero_le (Metric.mem_eball.mp hx')
  have hf (s) : 0 ≤ (f s).re := by
    rcases s with ⟨k,l,s,hs⟩
    let a : Fin (k+l) → ℝ := s.piecewise (fun _ => x) (fun _ => y)
    have ha (i) : 0 ≤ a i := by
      unfold a
      simp only [Finset.piecewise]
      split <;> assumption
    have he : s.piecewise (fun _ => (x : ℂ)) (fun _ => (y : ℂ)) =
        fun i => (a i : ℂ) := by
      funext i
      by_cases hi : i ∈ s <;> simp [a, Finset.piecewise, hi]
    dsimp only [f]
    rw [changeOriginSeriesTerm_apply, he]
    simpa [p, series, ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.prod_ofFn, ← Complex.ofReal_prod, ← Complex.ofReal_mul] using
      mul_nonneg (hc (k+l)) (Finset.prod_nonneg (s := Finset.univ) fun i _ => ha i)
  have hs (k : ℕ) : HasSum (fun s => f ⟨k,s⟩)
      (p.changeOrigin (x : ℂ) k fun _ => (y : ℂ)) := by
    refine ContinuousMultilinearMap.hasSum_eval ?_ _
    have ht := (p.hasFPowerSeriesOnBall_changeOrigin k hp).hasSum hx'
    rw [zero_add] at ht
    refine HasSum.sigma_of_hasSum ht (fun l => ?_) ?_
    · simp only [changeOriginSeries, sum_apply]
      apply hasSum_fintype
    · refine .of_nnnorm_bounded
        (p.changeOriginSeries_summable_aux₂ (mem_eball_zero_iff.1 hx') k)
        fun s => ?_
      refine (ContinuousMultilinearMap.le_opNNNorm _ _).trans_eq ?_
      simp
  have ht : Summable (fun s => (f s).re) := by
    apply (summable_sigma_of_nonneg hf).mpr
    refine ⟨fun k => (Complex.hasSum_re (hs k)).summable, ?_⟩
    apply (Complex.hasSum_re ((p.changeOrigin (x : ℂ)).hasSum hy')).summable.congr
    intro k
    exact (Complex.hasSum_re (hs k)).tsum_eq.symm
  have hu := changeOriginIndexEquiv.symm.summable_iff.mpr ht
  apply le_radius hc (add_nonneg hx hy)
  apply hu.sigma.congr
  intro n
  simp only [tsum_fintype, Function.comp_apply]
  rw [← Complex.re_sum]
  have hsum : ∑ t, f (changeOriginIndexEquiv.symm ⟨n,t⟩) =
      p n (fun _ => (x : ℂ) + (y : ℂ)) := by
    rw [← Pi.add_def, (p n).map_add_univ (fun _ => (x : ℂ)) fun _ => (y : ℂ)]
    simp_rw [← changeOriginSeriesTerm_changeOriginIndexEquiv_symm]
    rfl
  rw [hsum]
  simp [p, series, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]

/-- A holomorphic germ at zero continued along the straight real interval. -/
def RegularOn (c : ℕ → ℝ) (s : Set ℝ) : Prop :=
  ∃ F : ℂ → ℂ, HasFPowerSeriesAt F (series c) 0 ∧ ∀ x ∈ s, AnalyticAt ℂ F (x : ℂ)

theorem enorm_real {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx]

private theorem germ {c : ℕ → ℝ} {F : ℂ → ℂ} (hg : HasFPowerSeriesAt F (series c) 0)
    {x : ℝ} (hx : 0 ≤ x) (hx' : ENNReal.ofReal x < (series c).radius)
    (ha : ∀ t ∈ Icc 0 x, AnalyticAt ℂ F (t : ℂ)) :
    (series c).sum =ᶠ[𝓝 (x : ℂ)] F := by
  let I := Complex.ofReal '' Icc 0 x
  have hi : IsPreconnected I :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h0 : (0 : ℂ) ∈ I := ⟨0, ⟨le_rfl, hx⟩, by simp⟩
  have h1 : (x : ℂ) ∈ I := ⟨x, ⟨hx, le_rfl⟩, rfl⟩
  have hA : AnalyticOnNhd ℂ F I := by
    rintro _ ⟨t,ht,rfl⟩
    exact ha t ht
  have hB : AnalyticOnNhd ℂ (series c).sum I := by
    rintro _ ⟨t,ht,rfl⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, enorm_real ht.1]
    exact (ENNReal.ofReal_le_ofReal ht.2).trans_lt hx'
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (((hA _ h1).eventually_analyticAt).and ((hB _ h1).eventually_analyticAt))
  let U := I ∪ Metric.ball (x : ℂ) δ
  have hu : IsPreconnected U :=
    hi.union (x : ℂ) h1 (Metric.mem_ball_self hδ) (convex_ball _ _).isPreconnected
  have hf : AnalyticOnNhd ℂ F U := fun z hz =>
    hz.elim (hA z) (fun h => (hd h).1)
  have hs : AnalyticOnNhd ℂ (series c).sum U := fun z hz =>
    hz.elim (hB z) (fun h => (hd h).2)
  have h0eq : (series c).sum =ᶠ[𝓝 0] F := by
    filter_upwards [hg.eventually_hasSum_sub] with z hz
    rw [sub_zero] at hz
    exact hz.tsum_eq
  have he := hs.eqOn_of_preconnected_of_eventuallyEq hf hu (Or.inl h0) h0eq
  filter_upwards [Metric.ball_mem_nhds (x : ℂ) hδ] with z hz
  exact he (Or.inr hz)


/-- A finite positive radius is a singularity of a nonnegative series. -/
theorem pringsheim {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {R : ℝ} (hR : 0 < R)
    (h : (series c).radius = ENNReal.ofReal R) :
    ¬ RegularOn c (Icc 0 R) := by
  rintro ⟨F,hg,ha⟩
  obtain ⟨q,r,hq⟩ := ha R (right_mem_Icc.mpr hR.le)
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  have hδ0 : 0 < (δ : ℝ) := ENNReal.coe_pos.mp hδ
  obtain ⟨u,hu,hum⟩ := exists_between (lt_min hR (show 0 < (δ:ℝ) / 3 by positivity))
  obtain ⟨huR,huδ⟩ := lt_min_iff.mp hum
  let x := R - u
  have hx : 0 ≤ x := (sub_pos.mpr huR).le
  have hxr : x < R := sub_lt_self _ hu
  have hx' : ENNReal.ofReal x < (series c).radius := by
    rw [h]
    exact ENNReal.ofReal_lt_ofReal_iff hR |>.mpr hxr
  have hxm : (x : ℂ) ∈ Metric.eball (0 : ℂ) (series c).radius := by
    rwa [Metric.mem_eball, edist_zero_right, enorm_real hx]
  have he := germ hg hx hx' (fun t ht => ha t ⟨ht.1, ht.2.trans hxr.le⟩)
  have hsmall : ‖((2*u : ℝ) : ℂ)‖ₑ + ‖((-u : ℝ) : ℂ)‖ₑ < r := by
    rw [Complex.ofReal_neg, enorm_neg, enorm_real hu.le, enorm_real (by positivity),
      ← ENNReal.ofReal_add (by positivity) hu.le]
    apply lt_of_lt_of_le _ hδ'.le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ0).mpr (by linarith)
  have hu' : ‖((-u : ℝ) : ℂ)‖ₑ < r := (le_add_left le_rfl).trans_lt hsmall
  have hq' := hq.changeOrigin hu'
  rw [show (R : ℂ) + ↑(-u) = (x : ℂ) by simp [x, sub_eq_add_neg]] at hq'
  have hp := ((series c).hasFPowerSeriesOnBall hg.radius_pos).changeOrigin
    (mem_eball_zero_iff.mp hxm)
  rw [zero_add] at hp
  have hpeq := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hq'.hasFPowerSeriesAt he
  have hy : ((2*u : ℝ) : ℂ) ∈ Metric.eball 0
      ((series c).changeOrigin (x : ℂ)).radius := by
    rw [hpeq, Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le ((lt_tsub_iff_right).mpr hsmall) hq'.r_le
  have hl := shift_lower hc hx (by positivity) hxm hy
  rw [h] at hl
  have hru : R < x + 2*u := by unfold x; linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff (hR.trans hru)).mpr hru).not_ge hl


theorem regular_iff {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {s : Set ℝ}
    (h0 : 0 ∈ s) (hdown : ∀ x ∈ s, Icc 0 x ⊆ s) (hpos : ∀ x ∈ s, 0 ≤ x) :
    RegularOn c s ↔ ∀ x ∈ s, ENNReal.ofReal x < (series c).radius := by
  constructor
  · rintro ⟨F,hg,ha⟩ x hx
    by_contra! h
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    let R := (series c).radius.toReal
    have hp : 0 < R := ENNReal.toReal_pos hg.radius_pos.ne' hf
    have he : (series c).radius = ENNReal.ofReal R := (ENNReal.ofReal_toReal hf).symm
    have hR : R ≤ x := by
      simpa only [ENNReal.toReal_ofReal (hpos x hx)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    exact pringsheim hc hp he ⟨F,hg,fun t ht => ha t (hdown x hx ⟨ht.1,ht.2.trans hR⟩)⟩
  · intro h
    have hp := h 0 h0
    rw [ENNReal.ofReal_zero] at hp
    refine ⟨_, ((series c).hasFPowerSeriesOnBall hp).hasFPowerSeriesAt, fun x hx => ?_⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, enorm_real (hpos x hx)]
    exact h x hx

#print axioms pringsheim
#print axioms regular_iff

end RiemannResearch.Analysis.PositiveTaylor
