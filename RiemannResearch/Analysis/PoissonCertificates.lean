import RiemannResearch.Analysis.GramPoissonWindow
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite multiplicity certificates and joint Laplace transfers

Source: user-provided *Prime powers, zeta ordinates and the twin-prime surplus*,
pp. 10–13, (E)–(G'). The hypotheses isolate the analytic kernel estimates.
The detector uses W = π Z and a fixed relative error at most 1/16.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.PoissonCertificates

/-- Simplicity on a compact interval is equivalent to one finite successful test.
The field F is sampled at decreasing widths. The local two-atom bound is only
required near a repeated height. -/
theorem finite_test {J : Set ℝ} (hc : IsCompact J) (F W : ℕ → ℝ → ℝ)
    (m : ℝ → ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (cont : ∀ k, Continuous (F k)) (mono : ∀ t, Antitone fun k => F k t)
    (lim : ∀ t ∈ J, Tendsto (fun k => F k t) atTop (𝓝 (m t : ℝ)))
    (approx : ∀ k, ∀ g ∈ J, |W k g - F k g| ≤ F k g / 16)
    (pair : ∀ t ∈ J, 2 ≤ m t → ∀ k, ∀ g ∈ J,
      dist t g < a k / 2 → 8 / 5 ≤ F k g) :
    (∀ t ∈ J, m t ≤ 1) ↔ ∃ (k : ℕ) (G : Finset ℝ),
      (∀ g ∈ G, g ∈ J) ∧ (∀ t ∈ J, ∃ g ∈ G, dist t g < a k / 2) ∧
      ∀ g ∈ G, W k g < 3 / 2 := by
  classical
  constructor
  · intro hs
    let U : ℕ → Set ℝ := fun k => {t | F k t < 5 / 4}
    have ho : ∀ k, IsOpen (U k) := fun k => isOpen_lt (cont k) continuous_const
    have hu : J ⊆ ⋃ k, U k := by
      intro t ht
      have h1 : (m t : ℝ) ≤ 1 := by exact_mod_cast hs t ht
      obtain ⟨k, hk⟩ := ((lim t ht).eventually (gt_mem_nhds
        (show (m t : ℝ) < 5 / 4 by linarith))).exists
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hd : Directed (fun u v => u ⊆ v) U := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · intro x hx
        exact lt_of_le_of_lt (mono x (le_max_left i j)) hx
      · intro x hx
        exact lt_of_le_of_lt (mono x (le_max_right i j)) hx
    obtain ⟨k, hk⟩ := hc.elim_directed_cover U ho hu hd
    let V : J → Set ℝ := fun g => Metric.ball g.val (a k / 2)
    have hv : J ⊆ ⋃ g, V g := by
      intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (ha k))⟩
    obtain ⟨S, hS⟩ := hc.elim_finite_subcover V (fun _ => Metric.isOpen_ball) hv
    refine ⟨k, S.image Subtype.val, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
      exact u.property
    · intro t ht
      obtain ⟨g, hg, hgt⟩ := Set.mem_iUnion₂.mp (hS ht)
      exact ⟨g.val, Finset.mem_image.mpr ⟨g, hg, rfl⟩, Metric.mem_ball.mp hgt⟩
    · intro g hg
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
      have h1 : F k u.val < 5 / 4 := hk u.property
      linarith [(abs_le.mp (approx k u.val u.property)).2]
  · rintro ⟨k, G, hG, hcover, hpass⟩ t ht
    by_contra! h
    obtain ⟨g, hg, hd⟩ := hcover t ht
    have hp := pair t ht (show 2 ≤ m t from h) k g (hG g hg) hd
    linarith [(abs_le.mp (approx k g (hG g hg))).1, hpass g hg]

theorem two_atoms {a t g : ℝ} (ha : 0 < a) (hd : dist t g < a / 2) :
    8 / 5 ≤ 2 * (a ^ 2 / (a ^ 2 + (t - g) ^ 2)) := by
  rw [Real.dist_eq] at hd
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hd.le 2
  rw [sq_abs] at h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- Arbitrary nonnegative real coefficients, with no dependence on the
number of probes or the size of the observations. -/
theorem joint_bound {ι : Type*} (s : Finset ι) (c Y Z : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hy : ∀ i ∈ s, 0 ≤ Y i)
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1 / 2)
    (herr : ∀ i ∈ s, |Z i - Y i| ≤ ε * Y i) :
    |Real.exp (-(∑ i ∈ s, c i * Z i)) - Real.exp (-(∑ i ∈ s, c i * Y i))| ≤ 2 * ε := by
  apply GramPoisson.exp_stability
    (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hy i hi)) he hu
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (hc i hi), mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (herr i hi) (hc i hi)

/-- For a family of random fields on possibly varying probability laws,
the two Laplace limits are equivalent for any vanishing relative error. -/
theorem laplace_iff {Ω ι : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)] (s : Finset ι) (c : ι → ℝ)
    (Y Z : ℕ → Ω → ι → ℝ) (ε : ℕ → ℝ) (L : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hy : ∀ k ω, ∀ i ∈ s, 0 ≤ Y k ω i)
    (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ k, 0 ≤ ε k)
    (herr : ∀ k ω, ∀ i ∈ s, |Z k ω i - Y k ω i| ≤ ε k * Y k ω i)
    (iy : ∀ k, Integrable (fun ω => Real.exp (-(∑ i ∈ s, c i * Y k ω i))) (μ k))
    (iz : ∀ k, Integrable (fun ω => Real.exp (-(∑ i ∈ s, c i * Z k ω i))) (μ k)) :
    Tendsto (fun k => ∫ ω, Real.exp (-(∑ i ∈ s, c i * Z k ω i)) ∂μ k) atTop (𝓝 L) ↔
    Tendsto (fun k => ∫ ω, Real.exp (-(∑ i ∈ s, c i * Y k ω i)) ∂μ k) atTop (𝓝 L) := by
  let A := fun k => ∫ ω, Real.exp (-(∑ i ∈ s, c i * Z k ω i)) ∂μ k
  let B := fun k => ∫ ω, Real.exp (-(∑ i ∈ s, c i * Y k ω i)) ∂μ k
  have hl : Tendsto (fun k => A k - B k) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => 2 * ε k) atTop (𝓝 0) := by
      simpa using hε.const_mul 2
    apply squeeze_zero_norm' _ hh
    filter_upwards [hε.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with k hk
    unfold A B
    rw [← integral_sub (iz k) (iy k)]
    refine le_trans (norm_integral_le_of_norm_le_const (C := 2 * ε k) ?_) (by simp)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact joint_bound s c (Y k ω) (Z k ω) hc (hy k ω) (he k) hk.le (herr k ω)
  change Tendsto A atTop (𝓝 L) ↔ Tendsto B atTop (𝓝 L)
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hl
  · intro h
    simpa only [sub_add_cancel, zero_add] using hl.add h

end RiemannResearch.Analysis.PoissonCertificates
