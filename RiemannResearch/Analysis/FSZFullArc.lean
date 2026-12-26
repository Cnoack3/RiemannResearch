import RiemannResearch.Analysis.FZAbsoluteContinuity
import RiemannResearch.Analysis.FZLowerEnvelope
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZTwoWidths
import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.FZEndpointBudget
import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.FZMetricHeights
import RiemannResearch.Analysis.FZPrimeScale
import RiemannResearch.Analysis.FZSharpInterval

/-!
# Full interval discrepancy of the zeta ordinates

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Theorem 1(i)
and Conjectures 1–2 supply the targets. The lower bound below works for
every continuous periodic profile with the correct nonconstant moments,
including profiles with no reflection symmetry. Two nonnegative tests
cancel the unknown constant mode. We retain both endpoints and do not
restrict the intervals to start at zero.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval

/-- Deviations divided by height. Swapping endpoints changes the sign. -/
def arcSize (α T : ℝ) := sSup {z : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
    |sharp α T x y| = z}

def arcD (α T : ℝ) := T / (Ncount 0 T : ℝ) * arcSize α T

theorem arcSize_le {α T b : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |sharp α T x y| ≤ b) :
    arcSize α T ≤ b := by
  refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

theorem le_arcSize (α T : ℝ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |sharp α T x y| ≤ arcSize α T := by
  refine le_csSup ⟨starSize α T + starSize α T, ?_⟩ ⟨x, hx, y, hy, rfl⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (le_star α T hb) (le_star α T ha))

private theorem center_arc {α T b : ℝ} (ht : arcSize α T ≤ b) :
    ∃ m : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, m - b ≤ M α T x ∧ M α T x ≤ m := by
  let s := M α T '' Icc (0 : ℝ) 1
  have hs : BddAbove s := by
    refine ⟨starSize α T, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (le_star α T hx)
  refine ⟨sSup s, fun x hx => ⟨?_, le_csSup hs ⟨x, hx, rfl⟩⟩⟩
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have hw := (abs_le.mp ((le_arcSize α T hx hy).trans ht)).2
  unfold sharp at hw
  linarith

private theorem bump_mass {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hp : 0 < f x) :
    0 < ∫ t, f t ∂unitMeasure := by
  unfold unitMeasure
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_pos zero_lt_one hf.continuousOn
    (fun t _ => hn t) ⟨x, hx, hp⟩

/-- If the entire empirical oscillation were too small, two bumps near
any prescribed pair of points would contradict the weak profile. -/
theorem full_arc_lower {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (he : G 0 = G 1) {x y b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : b < G y - G x) : ∀ᶠ T : ℝ in atTop, b < arcSize α T := by
  by_contra hn
  have hx' : ∃ᶠ T : ℝ in atTop, arcSize α T ≤ b := by
    simpa only [not_lt] using (not_eventually.mp hn)
  let l := atTop ⊓ Filter.principal {T : ℝ | arcSize α T ≤ b}
  have : l.NeBot := frequently_iff_neBot.mp hx'
  have hl : l ≤ atTop := inf_le_left
  have ht : ∀ᶠ T in l, arcSize α T ≤ b := mem_inf_of_right (mem_principal_self _)
  have hm : ∀ᶠ T in l, (∫ t, |M α T t| ∂unitMeasure) ≤ b := by
    filter_upwards [ht] with T hT
    have hh := integral_mono_ae (int_M α T).abs (integrable_const (μ:=unitMeasure) b)
      (show ∀ᵐ t ∂unitMeasure, |M α T t| ≤ b from by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
          with t hx₀
        simpa only [sharp, (M_ends α T).1, sub_zero] using
          (le_arcSize α T (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hx₀)).trans hT)
    simpa [unitMeasure,Real.volume_real_Ioc] using hh
  obtain ⟨u, hu, hu'⟩ := exists_between (show G x < G y - b by linarith)
  obtain ⟨v, hv, hv'⟩ := exists_between (show u + b < G y by linarith)
  let P := fun t => max (G t - v) 0
  let Q := fun t => max (u - G t) 0
  have hp : Continuous P := (h.cont.sub continuous_const).max continuous_const
  have hq : Continuous Q := (continuous_const.sub h.cont).max continuous_const
  let A := ∫ t, P t ∂unitMeasure
  let B := ∫ t, Q t ∂unitMeasure
  have hA : 0 < A := bump_mass hp (fun _ => le_max_right _ _) hy
    ((sub_pos.mpr hv').trans_le (le_max_left _ _))
  have hB : 0 < B := bump_mass hq (fun _ => le_max_right _ _) hx
    ((sub_pos.mpr hu).trans_le (le_max_left _ _))
  let f := fun t => B * P t - A * Q t
  have hf : Continuous f := (continuous_const.mul hp).sub (continuous_const.mul hq)
  have hf₀ : f 0 = f 1 := by simp only [f, P, Q, he]
  have hz : (∫ t, f t ∂unitMeasure) = 0 := by
    unfold f
    rw [integral_sub ((on_unit hp).const_mul B) ((on_unit hq).const_mul A),
      integral_const_mul, integral_const_mul]
    change B * A - A * B = 0
    ring
  have hlim := linear_test ha h hl hm hf hf₀ hz
  have hpos : 0 < (v - (u + b)) * A * B := mul_pos (mul_pos (sub_pos.mpr hv) hA) hB
  apply hpos.not_ge
  apply ge_of_tendsto hlim
  filter_upwards [ht] with T hT
  obtain ⟨m, hM⟩ := center_arc hT
  calc
    _ = ∫ t, ((v - m) * B * P t + (m - b - u) * A * Q t) ∂unitMeasure := by
      rw [integral_add ((on_unit hp).const_mul ((v - m) * B)) ((on_unit hq).const_mul ((m - b - u) * A)),
        integral_const_mul, integral_const_mul]
      change _ = (v - m) * B * A + (m - b - u) * A * B
      ring
    _ ≤ _ := by
      refine integral_mono_ae (((on_unit hp).const_mul _).add ((on_unit hq).const_mul _))
        (int_real_mul ((on_unit h.cont).sub' (int_M α T)) hf) ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
        with t ht'
      obtain ⟨hlo,hhi⟩ := hM t (Ioc_subset_Icc_self ht')
      have hP : (v - m) * B * P t ≤ (G t - M α T t) * (B * P t) := by
        by_cases htv : v ≤ G t
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hB.le (le_max_right _ _))
        · simp [P, max_eq_right (sub_nonpos.mpr (le_of_not_ge htv))]
      have hQ : (m - b - u) * A * Q t ≤ (M α T t - G t) * (A * Q t) := by
        by_cases htu : G t ≤ u
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hA.le (le_max_right _ _))
        · simp [Q, max_eq_right (sub_nonpos.mpr (le_of_not_ge htu))]
      change _ ≤ (G t - M α T t) * (B * P t - A * Q t)
      exact (add_le_add hP hQ).trans_eq (by ring)

/-- The true interval constant at a prime resonance is twice the star
constant. This lower bound has no RH or pair-correlation assumption. -/
theorem prime_arc_lower {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {b : ℝ} (hb : b < 2 * sharpConstant p a q) :
    ∀ᶠ T : ℝ in atTop, b < Real.log T * arcD (scale p a q) T := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  obtain ⟨y,hy,he⟩ := bias_attained hr hl (amp_pos hp hq).le hq
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have ho : resonant p a q (1 - y) = -resonant p a q y := bias_odd hr hl _ _ y
  have hmax : |resonant p a q y| = amplitude p q * Real.arcsin (radius p a) := he
  rw [sharp_identity hq, ← hmax, mul_left_comm] at hb
  obtain ⟨c,hbc,hc'⟩ := exists_between
    ((div_lt_iff₀' (show 0 < 2 * Real.pi by positivity)).mpr hb)
  have hscaled := (star_factor.mul_const c).eventually_const_lt
    ((div_lt_iff₀' (show 0 < 2 * Real.pi by positivity)).mp hbc)
  have hs : ∀ᶠ T : ℝ in atTop, c < arcSize (scale p a q) T := by
    have he' := (prime_ends hp ha q).1.trans (prime_ends hp ha q).2.symm
    have hh := prime_profile hp ha hq hc
    rcases le_total 0 (resonant p a q y) with h|h
    · rw [abs_of_nonneg h] at hc'
      exact full_arc_lower (scale_pos hp ha hq) hh he' hy' hy (by linarith)
    · rw [abs_of_nonpos h] at hc'
      exact full_arc_lower (scale_pos hp ha hq) hh he' hy hy' (by linarith)
  filter_upwards [hscaled,hs,star_factor.eventually_const_lt
    (show 0 < 2 * Real.pi by positivity)] with T ht hs' hpos
  rw [arcD, ← mul_assoc]
  exact ht.trans (mul_lt_mul_of_pos_left hs' hpos)

/-- FSZ Conjecture 1 implies Conjecture 2 at every prime resonance. -/
theorem prime_arc_limit {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q)
    (law : IntervalLaw (scale p a q) (resonant p a q)) :
    Tendsto (fun T => Real.log T * arcD (scale p a q) T) atTop
      (𝓝 (2 * sharpConstant p a q)) := by
  apply tendsto_order.2
  refine ⟨fun _ hb => prime_arc_lower hp ha hq hc hb, fun b hb => ?_⟩
  have hl := prime_star_limit hp ha hq ((interval_iff_uniform (prime_ends hp ha q).1).mp law)
  have hlt := (hl.const_mul 2).eventually_lt_const hb
  filter_upwards [hlt,star_factor.eventually_const_lt (show 0 < 2 * Real.pi by positivity)]
    with T ht hpos
  have hsize : arcSize (scale p a q) T ≤ 2 * starSize (scale p a q) T := by
    apply arcSize_le
    intro x hx y hy
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_star _ _ hy) (le_star _ _ hx))
  rw [arcD, ← mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsize hpos.le)
  refine lt_of_eq_of_lt ?_ ht
  unfold starD
  ring

/-- An unconditional quantitative form of FSZ Conjecture 2 at almost
every scale, using the previously checked maximal interval estimate. -/
theorem ae_arc_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ α : ℝ, ∀ᶠ T : ℝ in atTop, arcD α T ≤ C / rootHeight T := by
  obtain ⟨C,hC,h⟩ := ae_sharp_power
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with α hα
  filter_upwards [hα,eventually_gt_atTop (0 : ℝ)] with T ht hT
  have hpos : 0 ≤ T / (Ncount 0 T : ℝ) := by positivity
  by_cases hzero : T / (Ncount 0 T : ℝ) = 0
  · rw [arcD,hzero,zero_mul]
    unfold rootHeight
    positivity
  have hp := lt_of_le_of_ne hpos (Ne.symm hzero)
  rw [arcD]
  apply (le_div_iff₀' hp).mp
  refine arcSize_le fun x hx y hy => (le_div_iff₀' hp).mpr (ht x hx y hy).2

end RiemannResearch.Analysis.FZInterval

end

section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval

theorem flat_arc_limit {α : ℝ} (law : IntervalLaw α (fun _ => 0)) :
    Tendsto (fun T => Real.log T * arcD α T) atTop (𝓝 0) := by
  have hx : Tendsto (arcSize α) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [law (ε / 2) (by positivity)] with T ht
    have hupper : arcSize α T ≤ ε / 2 := by
      refine arcSize_le fun x hx y hy => ?_
      simpa only [sub_zero] using (ht x hx y hy).le
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hnonneg : 0 ≤ arcSize α T := (abs_nonneg _).trans (le_arcSize α T h0 h0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  simpa only [arcD, mul_assoc, mul_zero] using star_factor.mul hx

end RiemannResearch.Analysis.FZInterval

end

/-! The arithmetic dichotomy in (1.3) of arXiv:0805.2745v3. -/
noncomputable section
open scoped Real
namespace RiemannResearch.Analysis.FZInterval

theorem profile_exists {α : ℝ} (ha : 0 < α) : ∃ G, ArithmeticProfile α G := by
  by_cases hn : Nonresonant α
  · exact ⟨fun _ => 0,Or.inl ⟨by rwa [abs_of_pos ha],rfl⟩⟩
  unfold Nonresonant at hn
  push Not at hn
  obtain ⟨n,m,hn,hm,he⟩ := hn
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  let d := k.gcd n
  let a := k / d
  let q := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hk
  have hka : k = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)).symm
  have hnq : n = d * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k n)).symm
  have ha' : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hka; omega
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hnq; omega
  have hc : a.Coprime q := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨resonant p a q,Or.inr ⟨p,a,q,hp,ha',hq,hc,?_,rfl⟩⟩
  rw [omega, Nat.cast_pow, Real.log_pow, hka, hnq] at he
  push_cast at he
  rw [abs_of_pos ha,scale, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by positivity)
  linarith

end RiemannResearch.Analysis.FZInterval

end
