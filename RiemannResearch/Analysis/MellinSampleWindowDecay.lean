import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSamplePositive
import Mathlib.Order.Filter.Finite

/-!
# Positive-part decay derived from individual samples

Source: *Mellin sampling at zeta ordinates*, p. 9. This is the transfer to
the Gaussian average, conditional on (A), boundedness, escape of the
ordinate sequence, and Gaussian mass estimates at adjacent dyadic scales.
The frequency window is held fixed until after the limit superior in height.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace RiemannResearch.Analysis.MellinSamplePositive
open RiemannResearch.Analysis.MellinSampleDecay

variable {γ : ℕ → ℝ} {R : ℝ} {j : ℕ}

theorem lower_tail_weight (hR : 0 < R) (hj : 0 ≤ γ j) (hl : γ j ≤ R / 2) :
    weight γ R j ≤ exp (-R / 8) * weight γ (R / 2) j := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R / 2 - γ j by linarith)
    (show 0 ≤ R / 2 + γ j by linarith)]

theorem upper_tail_weight (hR : 0 < R) (hj : 2 * R ≤ γ j) :
    weight γ R j ≤ exp (-R / 8) * weight γ (2 * R) j := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ γ j - 2 * R by linarith)
    (show 0 ≤ γ j + 2 * R by linarith)]

/-- Loss of at most a factor two in the exponent on the whole window. -/
theorem window_rate {u : ℝ} (hR : 0 < R) (hL : 2 ≤ log R) (hK : 2 ≤ log (log R))
    (hu : R / 2 ≤ u) :
    rate (log R) ≤ 2 * rate (log u) := by
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : log R / 2 ≤ log u := by
    have h := Real.log_le_log (by positivity) hu
    rw [Real.log_div hR.ne' (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith
  have hk : log (log R) / 2 ≤ log (log u) := by
    have h := Real.log_le_log (by linarith) hl
    rw [Real.log_div (by linarith : log R ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith
  unfold rate
  have hp : log R * log (log R) ≤ 2 ^ 2 * (log u * log (log u)) := by
    nlinarith [mul_le_mul hl hk (by linarith) (by linarith)]
  exact (Real.sqrt_le_sqrt hp).trans_eq (by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)])

variable {F : ℕ → ℝ}

/-- Split each summand into a central contribution and two Gaussian tails. -/
theorem average_window_bound {A D : ℝ}
    (hR : 0 < R) (hg : ∀ i, 0 ≤ γ i)
    (hw : ∀ r : ℝ, 0 < r → Summable (weight γ r))
    (hm : mass γ (R / 2) + mass γ (2 * R) ≤ D * mass γ R)
    (hf : Bounded F) (hA : 0 ≤ A)
    (hc : ∀ i, R / 2 ≤ γ i → γ i ≤ 2 * R → |F i| ≤ A) :
    avg γ R (pos F) ≤ A + 2 * exp (-R / 8) * D := by
  have h₀ := hw R hR
  have h₁ := hw (R / 2) (by positivity)
  have h₂ := hw (2 * R) (by positivity)
  let k := 2 * exp (-R / 8)
  have hk : 0 ≤ k := by unfold k; positivity
  have hpt (i : ℕ) :
      weight γ R i * pos F i ≤ weight γ R i * A +
      k * (weight γ (R / 2) i + weight γ (2 * R) i) := by
    have hp := (weight_pos γ R i).le
    have hp₁ := (weight_pos γ (R / 2) i).le
    have hp₂ := (weight_pos γ (2 * R) i).le
    have hu : weight γ R i * pos F i ≤ weight γ R i * 2 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pos_bounded hf i)) hp
    by_cases hl : R / 2 ≤ γ i
    · by_cases ht : γ i ≤ 2 * R
      · exact (mul_le_mul_of_nonneg_left
          (max_le ((le_abs_self _).trans (hc i hl ht)) hA) hp).trans
          (le_add_of_nonneg_right (mul_nonneg hk (add_nonneg hp₁ hp₂)))
      · have hh := upper_tail_weight hR (le_of_not_ge ht)
        apply hu.trans
        refine (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hp hA)))
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp₁) hk)
        unfold k
        linarith
    · have hh := lower_tail_weight hR (hg i) (le_of_not_ge hl)
      apply hu.trans
      refine (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hp hA)))
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp₂) hk)
      unfold k
      linarith
  apply (div_le_iff₀ (mass_pos h₀)).mpr
  calc
    _ ≤ ∑' i, (weight γ R i * A + k * (weight γ (R / 2) i + weight γ (2 * R) i)) :=
      (weighted_summable h₀ (pos_bounded hf)).tsum_le_tsum hpt
        ((h₀.mul_right A).add ((h₁.add h₂).mul_left k))
    _ = mass γ R * A + k * (mass γ (R / 2) + mass γ (2 * R)) := by
      rw [(h₀.mul_right A).tsum_add ((h₁.add h₂).mul_left k), h₀.tsum_mul_right,
        (h₁.add h₂).tsum_mul_left, h₁.tsum_add h₂]
      rfl
    _ ≤ _ := by
      change _ ≤ (A + k * D) * mass γ R
      linarith only [mul_le_mul_of_nonneg_left hm hk]

/-- Page 9. The bound concerns the positive part with the height limsup
taken after the sum. No uniform convergence over all ordinates is used. -/
theorem positivePart_decay {Δ : ℝ → ℝ → ℝ} {B c D : ℝ}
    (hg : ∀ i, 0 ≤ γ i) (hγ : Tendsto γ atTop atTop)
    (hw : ∀ r : ℝ, 0 < r → Summable (weight γ r))
    (hD : 0 < D)
    (hm : ∀ᶠ R : ℝ in atTop, mass γ (R / 2) + mass γ (2 * R) ≤ D * exp (R / 16) * mass γ R)
    (hb : ∀ T, Bounded (fun i => Δ T (γ i)))
    (hB : 0 < B) (hc : 0 < c)
    (hA : ∀ᶠ u : ℝ in atTop,
      limsup (fun T => |Δ T u|) atTop ≤ B * exp (-c * rate (log u))) :
    ∀ᶠ R : ℝ in atTop,
      positivePart γ (fun T i => Δ T (γ i)) R ≤
        (2 * B + 2 * D) * exp (-min (c / 2) (1 / 16) * rate (log R)) := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 hA
  have ht : Tendsto (fun R : ℝ => log (log R)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hm, eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2 * U),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 8)] with R hmR hR hU' hL hK
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hγ.eventually (eventually_gt_atTop (2 * R)))
  have hs : ∀ᶠ T : ℝ in atTop, ∀ i ∈ Finset.range n, R / 2 ≤ γ i →
      |Δ T (γ i)| ≤ 2 * B * exp (-(c / 2) * rate (log R)) := by
    apply (eventually_all_finset _).2
    intro i _
    by_cases hj : R / 2 ≤ γ i
    · have hrate := window_rate hR hL (by linarith) hj
      have he : exp (-c * rate (log (γ i))) ≤ exp (-(c / 2) * rate (log R)) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left hrate hc.le]
      have hl := (hU (γ i) (by linarith)).trans (mul_le_mul_of_nonneg_left he hB.le)
      have hl' : limsup (fun T => |Δ T (γ i)|) atTop <
          2 * B * exp (-(c / 2) * rate (log R)) :=
        hl.trans_lt (by linarith [mul_pos hB (Real.exp_pos (-(c / 2) * rate (log R)))])
      have hb' : ∀ᶠ T : ℝ in atTop, |Δ T (γ i)| ≤ 2 :=
        Eventually.of_forall (fun T => hb T i)
      exact (eventually_lt_of_limsup_lt hl' (isBoundedUnder_of_eventually_le hb')).mono
        (fun _ hh _ => hh.le)
    · exact Eventually.of_forall fun _ h => (hj h).elim
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T =>
     (avg_pos_bounds (hw R hR) (hb T)).1))
  filter_upwards [hs] with T hT
  apply (average_window_bound hR hg hw hmR (hb T)
    (A := 2 * B * exp (-(c / 2) * rate (log R))) (by positivity) ?_).trans
  · have hr : 0 ≤ rate (log R) := Real.sqrt_nonneg _
    have hq := (scale_bounds (by linarith : 1 < log R) hK).2.2.1
    have hu : rate (log R) ≤ R := hq.trans (by linarith [Real.log_le_sub_one_of_pos hR])
    rw [add_mul, show 2 * exp (-R / 8) * (D * exp (R / 16)) =
        2 * D * exp (-R / 16) by
      rw [show -R / 16 = -R / 8 + R / 16 by ring, exp_add]
      ring]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hr
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c / 2) (1 / 16 : ℝ)) hr]
  · intro i hi hj
    have hin : i < n := lt_of_not_ge (fun h => (hn i h).not_ge hj)
    exact hT i (Finset.mem_range.mpr hin) hi

end RiemannResearch.Analysis.MellinSamplePositive
