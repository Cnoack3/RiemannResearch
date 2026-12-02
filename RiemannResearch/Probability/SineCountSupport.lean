import RiemannResearch.Probability.SineCountMomentRealization
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Low-count tails from the first two sine correlations

The second factorial moment retains the whole two-point determinant. Its
Hadamard bound gives the dyadic support estimate, on any sample space. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean and second binomial moment determine the variance exactly. -/
theorem count_variance_of_two_moments (X : Ω → ℕ) {R H : ℝ}
    (h₁ : Integrable (fun z => (X z : ℝ)) P) (m₁ : (∫ z, (X z : ℝ) ∂P) = R)
    (h₂ : Integrable (fun z => ((X z).choose 2 : ℝ)) P)
    (m₂ : (∫ z, ((X z).choose 2 : ℝ) ∂P) = H) :
    MemLp (fun z => (X z : ℝ)) 2 P ∧ variance (fun z => (X z : ℝ)) P = 2 * H + R - R^2 := by
  have he : (fun z => (X z : ℝ)^2) = fun z => 2 * ((X z).choose 2 : ℝ) + (X z : ℝ) := by
    funext z
    rw [Nat.cast_choose_two]
    ring
  have hs := (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).2
    (by rw [he]; exact (h₂.const_mul 2).add h₁)
  refine ⟨hs, ?_⟩
  rw [variance_eq_sub hs]
  change (∫ z, (X z : ℝ)^2 ∂P) - (∫ z, (X z : ℝ) ∂P)^2 = _
  rw [he, integral_add (h₂.const_mul 2) h₁, integral_const_mul, m₁, m₂]

/-- Chebyshev's one-sided implication, in a form that also applies before
the construction of an ordered configuration law. -/
theorem count_low_tail (X : Ω → ℕ) {R : ℝ} (k : ℕ) (hk : (k : ℝ) < R)
    (hs : MemLp (fun z => (X z : ℝ)) 2 P) (hm : (∫ z, (X z : ℝ) ∂P) = R)
    (hv : variance (fun z => (X z : ℝ)) P ≤ R) :
    P {z | X z ≤ k} ≤ ENNReal.ofReal (R / (R-k)^2) := by
  refine (measure_mono (t := {z | R-k ≤ |(X z : ℝ) - ∫ w, (X w : ℝ) ∂P|}) ?_).trans
    ((meas_ge_le_variance_div_sq hs (sub_pos.mpr hk)).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  intro z hz
  change R-k ≤ |(X z : ℝ) - ∫ w, (X w : ℝ) ∂P|
  rw [hm]
  have h : (X z : ℝ) ≤ k := by exact_mod_cast (show X z ≤ k from hz)
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The first two sine factorial moments yield the exact centered second
moment and the sub-Poisson bound in any bounded Borel window. -/
theorem SineCountMoments.window_variance {μ : ProbabilityMeasure PointSet} (h : SineCountMoments μ)
    (W : Window) :
    MemLp (fun S => (particles S W : ℝ)) 2 (μ : Measure PointSet) ∧
    (∫ S, (particles S W : ℝ) ∂(μ : Measure PointSet)) = W.length ∧
    variance (fun S => (particles S W : ℝ)) (μ : Measure PointSet) =
      W.length + W.length^2 * (windowMean W.uniform 2 - 1) ∧
    variance (fun S => (particles S W : ℝ)) (μ : Measure PointSet) ≤ W.length := by
  have hm : windowMean W.uniform 1 = 1 := by simp [windowMean, sineGram, S]
  have h₁ := h.one W 1
  simp [binomialTest, hm] at h₁
  have h₂ := h.one W 2
  obtain ⟨hs,hv⟩ := count_variance_of_two_moments (fun S => particles S W)
    (by have hh := h₁.1
        change Integrable (fun z => ((particles z W).choose 1 : ℝ)) _ at hh
        simpa using hh) h₁.2 h₂.1 h₂.2
  have hb : windowMean W.uniform 2 ≤ 1 := by
    apply (le_abs_self _).trans
    change ‖∫ x : Fin 2 → ℝ, (sineGram x).det ∂_‖ ≤ 1
    simpa using norm_integral_le_of_norm_le
      (μ := Measure.pi (fun _ : Fin 2 => (W.uniform : Measure ℝ))) (integrable_const (1 : ℝ))
      (ae_of_all _ fun x => norm_sineGram_det_le_one x)
  refine ⟨hs,h₁.2,?_,?_⟩
  · rw [hv]
    norm_num [Nat.factorial] <;> ring
  · rw [hv]
    norm_num [Nat.factorial]
    nlinarith [mul_nonneg (sq_nonneg W.length) (sub_nonneg.mpr hb)]

/-- For dyadic windows, almost surely the counts eventually exceed every
fixed integer. No monotonicity or independence is needed. -/
theorem ae_tendsto_dyadic_count (X : ℕ → Ω → ℕ)
    (h : ∀ n k : ℕ, (k : ℝ) < 2^n →
      P {z | X n z ≤ k} ≤ ENNReal.ofReal ((2:ℝ)^n / (2^n-k)^2)) :
    ∀ᵐ z ∂P, Tendsto (fun n => X n z) atTop atTop := by
  have each (k : ℕ) : ∀ᵐ z ∂P, ∀ᶠ n : ℕ in atTop, k < X n z := by
    let b (n : ℕ) := P.real {z | X n z ≤ k}
    have hb : Summable b := by
      apply Summable.of_norm_bounded_eventually (summable_geometric_two.mul_left 4)
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop (2*k)] with n hn
      have hp : (0:ℝ) < 2^n := by positivity
      have hk : (k:ℝ) < 2^n := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n k hk)
      rw [ENNReal.toReal_ofReal (by positivity)] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b n from ENNReal.toReal_nonneg)]
      refine ht.trans ?_
      rw [div_pow, one_pow]
      rw [show (4:ℝ) * (1 / 2^n) = 4 / 2^n by ring]
      apply (div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hk)) hp).2
      nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^n-2*k by linarith)
        (show 0 ≤ 3*(2:ℝ)^n-2*k by linarith)]
    have he (n : ℕ) : ENNReal.ofReal (b n) = P {z | X n z ≤ k} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    have ht : (∑' n, P {z | X n z ≤ k}) ≠ ⊤ := by
      simp_rw [← he]
      rw [← ENNReal.ofReal_tsum_of_nonneg (show ∀ n, 0 ≤ b n from fun n => ENNReal.toReal_nonneg) hb]
      exact ENNReal.ofReal_ne_top
    simpa using ae_eventually_notMem ht
  filter_upwards [ae_all_iff.2 each] with z hz
  exact tendsto_atTop.2 fun k => (hz k).mono fun n hn => hn.le

/-- A raw locally finite set is almost surely unbounded in both directions
once the dyadic counts on each side have the sine mean and variance bound.
The sample space has no built-in unboundedness condition. -/
theorem ae_two_sided_of_count_moments (Y : Ω → Set ℝ)
    (hf : ∀ᵐ z ∂P, ∀ a b : ℝ, (Y z ∩ Icc a b).Finite)
    (X : Bool → ℕ → Ω → ℕ)
    (hx : ∀ n, ∀ᵐ z ∂P,
      X true n z = (Y z ∩ Ioc 0 ((2:ℝ)^n)).ncard ∧
      X false n z = (Y z ∩ Ioc (-((2:ℝ)^n)) 0).ncard)
    (h : ∀ side n, MemLp (fun z => (X side n z : ℝ)) 2 P ∧
      (∫ z, (X side n z : ℝ) ∂P) = (2:ℝ)^n ∧
      variance (fun z => (X side n z : ℝ)) P ≤ (2:ℝ)^n) :
    ∀ᵐ z ∂P, (∀ a : ℝ, ∃ t ∈ Y z, a < t) ∧ (∀ a : ℝ, ∃ t ∈ Y z, t < a) := by
  have tend (s : Bool) : ∀ᵐ z ∂P, Tendsto (fun n => X s n z) atTop atTop :=
    ae_tendsto_dyadic_count (X s) fun n k hk =>
      count_low_tail _ k hk (h s n).1 (h s n).2.1 (h s n).2.2
  filter_upwards [hf,ae_all_iff.2 hx,tend true,tend false] with z hz hb hpos hneg
  constructor
  · intro a
    by_contra! hn
    let F := Y z ∩ Icc 0 a
    obtain ⟨n,hn'⟩ := (hpos.eventually_gt_atTop F.ncard).exists
    rw [(hb n).1] at hn'
    exact hn'.not_ge (Set.ncard_le_ncard (fun t ht => ⟨ht.1,ht.2.1.le,hn t ht.1⟩) (hz 0 a))
  · intro a
    by_contra! hn
    let F := Y z ∩ Icc a 0
    obtain ⟨n,hn'⟩ := (hneg.eventually_gt_atTop F.ncard).exists
    rw [(hb n).2] at hn'
    exact hn'.not_ge (Set.ncard_le_ncard (fun t ht => ⟨ht.1,hn t ht.1,ht.2.2⟩) (hz a 0))

/-- info: 'RiemannResearch.Probability.OrderedPalm.ae_two_sided_of_count_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_two_sided_of_count_moments

end RiemannResearch.Probability.OrderedPalm
