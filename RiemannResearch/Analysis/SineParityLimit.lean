import RiemannResearch.Analysis.SineParityFredholm
import RiemannResearch.Analysis.SineOccupationPalm

/-!
# The parity grid converges directly from its Fredholm series

Expand the prefix masks on each tuple of integration variables. A sufficiently
fine mesh separates the least member of every nonempty subtuple, so its
character sum vanishes. Coincident tuples have zero determinant. Two dominated
limits suffice and no point-process existence assumption enters.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.SineParity
open PrimeCountingWindow

private def bit (d : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Ioc 0 ((↑(j+1 : ℕ) : ℝ)*d) then -1 else 1

private theorem separate {k : ℕ} {q : ℝ} (hq : 0 < q) {x : Fin k → ℝ}
    (hx : ∀ i, x i ∈ Ioc 0 q) (hi : Function.Injective x)
    (S : Finset (Fin k)) (hs : S.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ j ∈ Finset.range (2^n),
      ∏ i ∈ S, bit (q/2^n) j (x i) = -1 := by
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image x hs
  have hd : Tendsto (fun n : ℕ => q / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hb : ∀ᶠ n : ℕ in atTop, ∀ b ∈ S.erase a, q / 2^n < x b - x a := by
    refine (eventually_all_finset _).mpr fun b h => hd.eventually_lt_const (sub_pos.mpr ?_)
    exact lt_of_le_of_ne (hmin b (Finset.mem_of_mem_erase h))
      (fun e => (Finset.mem_erase.mp h).1 (hi e).symm)
  filter_upwards [hb] with n hn
  let d := q / (2:ℝ)^n
  have hd' : 0 < d := by unfold d; positivity
  have ha' := (hx a).1
  have hc : 0 < ⌈x a / d⌉₊ := Nat.ceil_pos.mpr (div_pos ha' hd')
  have hm : ⌈x a / d⌉₊ ≤ 2^n := by
    rw [Nat.ceil_le, div_le_iff₀ hd']
    push_cast
    simpa [d, mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)] using (hx a).2
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  have h₁ := (div_le_iff₀ hd').mp (Nat.le_ceil (x a / d))
  have h₂ := (lt_div_iff₀ hd').mp (show (⌈x a / d⌉₊ : ℝ) - 1 < x a / d by
    linarith [Nat.ceil_lt_add_one (div_nonneg ha'.le hd'.le)])
  rw [hj] at h₁ h₂
  rw [← Finset.mul_prod_erase S _ ha]
  have hone : ∏ i ∈ S.erase a, bit d j (x i) = 1 := by
    refine Finset.prod_eq_one fun b h => if_neg fun he => ?_
    have hgap : d < x b - x a := hn b h
    linarith [he.2]
  change bit d j (x a) * (∏ i ∈ S.erase a, bit d j (x i)) = -1
  rw [hone, mul_one, bit, if_pos ⟨ha',h₁⟩]

private theorem mask_sum {m k : ℕ} {d : ℝ} {x : Fin k → ℝ}
    (h : ∀ S : Finset (Fin k), S.Nonempty →
      ∃ j ∈ Finset.range m, ∏ i ∈ S, bit d j (x i) = -1) :
    ∑ A ∈ (Finset.range m).powerset, ∏ i, (1 - weight d A (x i)) = (2:ℝ)^m := by
  classical
  let V := (Finset.univ : Finset (Fin k)).powerset
  have expand (A : Finset ℕ) :
      ∏ i, (1 - weight d A (x i)) = ∑ S ∈ V, ∏ i ∈ S, -weight d A (x i) := by
    simp_rw [sub_eq_add_neg, Finset.prod_one_add]
    rfl
  simp_rw [expand]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem ∅ (by simp [V])]
  · simp
  intro S _ hs
  obtain ⟨j,hj,he⟩ := h S (Finset.nonempty_iff_ne_empty.mpr hs)
  have hw (A : Finset ℕ) : (∏ i ∈ S, -weight d A (x i)) =
      (-1:ℝ)^S.card * ∏ l ∈ A, ∏ i ∈ S, bit d l (x i) := by
    rw [Finset.prod_neg, Finset.prod_comm (s := A)]
    rfl
  simp_rw [hw]
  rw [← Finset.mul_sum, ← Finset.prod_one_add,
    Finset.prod_eq_zero hj (by rw [he]; norm_num), mul_zero]

private def box (B : Set ℝ) (k : ℕ) := univ.pi fun _ : Fin k => B

private def term (d : ℝ) (k : ℕ) (A : Finset ℕ) : (Fin k → ℝ) → ℝ :=
  (box (oddSet d A) k).indicator (fun x => (-2:ℝ)^k * (stationarySineGram x).det)

private def avg (m : ℕ) (d : ℝ) (k : ℕ) (x : Fin k → ℝ) :=
  (∑ A ∈ (Finset.range m).powerset, term d k A x) / (2:ℝ)^m

private theorem term_eq {k : ℕ} (d : ℝ) (A : Finset ℕ) (x : Fin k → ℝ) :
    term d k A x = (∏ i, (1 - weight d A (x i))) *
      ((-1:ℝ)^k * (stationarySineGram x).det) := by
  classical
  rw [term, Set.indicator_apply]
  split
  · rename_i h
    have e : ∏ i, (1 - weight d A (x i)) = (2:ℝ)^k := by
      have hw (i : Fin k) : weight d A (x i) = -1 := h i (mem_univ _)
      simp [hw, show (1:ℝ) - -1 = 2 by norm_num]
    rw [e, ← mul_assoc, ← mul_pow]; norm_num
  · rename_i h
    have hex : ∃ i, weight d A (x i) ≠ -1 := by
      by_contra! hf
      exact h fun i _ => hf i
    obtain ⟨i,hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [(weight_cases d A (x i)).resolve_right hi, sub_self]), zero_mul]

private theorem avg_eventually {k : ℕ} {q : ℝ} (hq : 0 < q) {x : Fin k → ℝ}
    (hx : x ∈ box (Ioc 0 q) k) :
    ∀ᶠ n : ℕ in atTop, avg (2^n) (q/2^n) k x =
      (-1:ℝ)^k * (stationarySineGram x).det := by
  by_cases hi : Function.Injective x
  · have h : ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin k), S.Nonempty →
        ∃ j ∈ Finset.range (2^n), ∏ i ∈ S, bit (q/2^n) j (x i) = -1 := by
      refine eventually_all.mpr fun S => ?_
      by_cases hs : S.Nonempty
      · exact (separate hq (fun i => hx i (mem_univ _)) hi S hs).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ he => (hs he).elim
    filter_upwards [h] with n hn
    unfold avg
    simp_rw [term_eq]
    rw [← Finset.sum_mul, mask_sum hn]
    field_simp
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hx',hne⟩ := hi
    have he : (stationarySineGram x).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext l
      simp [stationarySineGram, hx']
    exact Eventually.of_forall fun n => by simp [avg, term_eq, he]

private theorem term_norm {k : ℕ} (d : ℝ) (A : Finset ℕ) (x : Fin k → ℝ) :
    ‖term d k A x‖ ≤ (2:ℝ)^k := by
  classical
  rw [term, indicator_apply]
  split
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (stationarySineGram_det_bounds x).1]
    exact mul_le_of_le_one_right (by positivity) (stationarySineGram_det_bounds x).2
  · rw [norm_zero]; positivity

private theorem avg_norm {k : ℕ} (m : ℕ) (d : ℝ) (x : Fin k → ℝ) :
    ‖avg m d k x‖ ≤ (2:ℝ)^k := by
  rw [avg, norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ => term_norm d A x).trans_eq ?_)
  simp [mul_comm]

private theorem term_integrable (q d : ℝ) (k : ℕ) (A : Finset ℕ) :
    IntegrableOn (term d k A) (box (Ioc 0 q) k) := by
  have hc : Continuous (fun x : Fin k → ℝ => (stationarySineGram x).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))
  have hm : MeasurableSet (box (oddSet d A) k) :=
    MeasurableSet.univ_pi fun _ => measurable_oddSet _ _
  refine (integrableOn_const (by simp [box, Real.volume_pi_Ioc]) :
    IntegrableOn (fun _ : Fin k → ℝ => (2:ℝ)^k) (box (Ioc 0 q) k)).mono' ?_
      (ae_of_all _ (term_norm d A))
  exact (measurable_const.mul hc.measurable).indicator hm |>.aestronglyMeasurable

private def mixed (m : ℕ) (d : ℝ) (k : ℕ) :=
  (∑ A ∈ (Finset.range m).powerset, (-2:ℝ)^k * coeff (oddSet d A) k) / (2:ℝ)^m

private theorem grid_subset {q : ℝ} (hq : 0 < q) {n : ℕ} {A : Finset ℕ}
    (hA : A ∈ (Finset.range (2 ^ n)).powerset) : oddSet (q / 2^n) A ⊆ Ioc 0 q := by
  have h := oddSet_subset (show 0 ≤ q / (2:ℝ)^n by positivity) (Finset.mem_powerset.mp hA)
  push_cast at h
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)] at h

private theorem mixed_integral {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    mixed (2^n) (q/2^n) k =
      (∫ x in box (Ioc 0 q) k, avg (2^n) (q/2^n) k x) / k.factorial := by
  let d := q / (2:ℝ)^n
  unfold avg mixed
  rw [integral_div, integral_finsetSum _ (fun A _ => term_integrable _ _ _ _),
    div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hsub : box (oddSet d A) k ⊆ box (Ioc 0 q) k :=
    fun _ hx i hi => grid_subset hq hA (hx i hi)
  have hm : MeasurableSet (box (oddSet d A) k) :=
    MeasurableSet.univ_pi fun _ => measurable_oddSet _ _
  rw [term, setIntegral_indicator hm, inter_eq_self_of_subset_right hsub, integral_const_mul,
    coeff, mul_div_assoc]
  rfl

private theorem mixed_tendsto {q : ℝ} (hq : 0 < q) (k : ℕ) :
    Tendsto (fun n : ℕ => mixed (2^n) (q/2^n) k) atTop
      (𝓝 ((-1:ℝ)^k * sineWindowCoefficient q k)) := by
  simp_rw [mixed_integral hq]
  rw [sineWindowCoefficient, ← mul_div_assoc, ← integral_const_mul]
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)^k)
  · intro n
    exact ((integrable_finsetSum _ fun A _ => term_integrable q (q/2^n) k A).div_const
      ((2:ℝ)^(2^n : ℕ))).aestronglyMeasurable
  · exact integrableOn_const (by simp [box, Real.volume_pi_Ioc])
  · exact fun n => ae_of_all _ fun _ => avg_norm _ _ _
  · filter_upwards [ae_restrict_mem (show MeasurableSet (box (Ioc 0 q) k) from
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
    exact tendsto_const_nhds.congr' ((avg_eventually hq hx).mono fun _ he => he.symm)

private theorem mixed_norm {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    ‖mixed (2^n) (q/2^n) k‖ ≤ (2*q)^k / k.factorial := by
  rw [mixed, norm_div, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm _ ((2:ℝ)^(2^n:ℕ))]
  have he : (2:ℝ)^(2^n:ℕ) * ((2*q)^k / k.factorial) =
      ∑ _A ∈ (Finset.range (2^n)).powerset, (2*q)^k / k.factorial := by simp
  rw [he]
  refine Finset.sum_le_sum fun A hA => ?_
  obtain ⟨hl,hu⟩ := coeff_bounds hq.le (grid_subset hq hA) k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg hl, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- The average of the Fredholm series with multiplier -2 on selected
prefix symmetric differences is a single absolutely convergent series. -/
private theorem grid_series {q : ℝ} (hq : 0 < q) (n : ℕ) :
    gridMass (2^n) (q/2^n) = 1 - ∑' k, mixed (2^n) (q/2^n) k := by
  have hs (A) (ha : A ∈ (Finset.range (2^n)).powerset) :=
    summable_coeff hq.le (grid_subset hq ha) (-2)
  unfold mixed gridMass
  rw [tsum_div_const, Summable.tsum_finsetSum hs, Finset.sum_sub_distrib, sub_div]
  simp [determinant]

/-- The analytic sine target, without a point-process realization. -/
theorem gridMass_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => gridMass (2^n) (q/2^n)) atTop
      (𝓝 (q - FixedRankContour.model 0 q)) := by
  simp_rw [grid_series hq]
  rw [← sine_occupation_eq_model hq, sineFredholmVoid]
  refine tendsto_const_nhds.sub (tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (2*q)).summable (mixed_tendsto hq) ?_)
  exact Eventually.of_forall (mixed_norm hq)

private theorem mixed_low {q : ℝ} (hq : 0 < q) (n k : ℕ) (hk : k ≤ 1) :
    mixed (2^n) (q/2^n) k = (-1:ℝ)^k * sineWindowCoefficient q k := by
  rw [mixed_integral hq, sineWindowCoefficient, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (box (Ioc 0 q) k) from
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
  have h (S : Finset (Fin k)) (hS : S.Nonempty) :
      ∃ j ∈ Finset.range (2^n), ∏ i ∈ S, bit (q/2^n) j (x i) = -1 := by
    obtain ⟨i, hi⟩ := hS
    have he : S = {i} := by
      ext b
      have : b = i := Fin.ext (by omega)
      simp [this,hi]
    have hpow : 0 < (2:ℕ)^n := by positivity
    refine ⟨2^n-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [he, Finset.prod_singleton, bit, Nat.sub_add_cancel hpow]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0), if_pos (hx i (mem_univ _))]
  unfold avg
  simp_rw [term_eq]
  rw [← Finset.sum_mul, mask_sum h]
  field_simp

/-- Every grid has the same linear term. No depth must be chosen as
a function of the width. This coarse uniform bound suffices at the origin. -/
theorem gridMass_linear {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (n : ℕ) :
    |gridMass (2^n) (q/2^n) - q| ≤ 4 * Real.exp 2 * q^2 := by
  let a := mixed (2^n) (q/2^n)
  have hs : Summable a :=
    (NormedSpace.expSeries_div_hasSum_exp (2*q)).summable.of_norm_bounded (mixed_norm hq n)
  have htail : Summable (fun k => a (k + 2)) := (summable_nat_add_iff 2).mpr hs
  have hg := (NormedSpace.expSeries_div_hasSum_exp (2:ℝ)).mul_left (4 * q^2)
  have hdom (k : ℕ) : ‖a (k+2)‖ ≤ (4*q^2) * (2^k / k.factorial) := by
    refine (mixed_norm hq n (k+2)).trans ?_
    have hp : (2*q)^(k+2) ≤ (4*q^2) * 2^k := by
      rw [pow_add, mul_pow 2 q k]
      have hk := pow_le_one₀ hq.le (n := k) hu
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hk)
        (sq_nonneg (2*q))).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hp (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ k + 2 by omega)))).trans_eq (by ring)
  have hb := (norm_tsum_le_tsum_norm htail.norm).trans
    (htail.norm.tsum_le_tsum hdom hg.summable)
  rw [hg.tsum_eq, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs] at hb
  have he : ∑ k ∈ Finset.range 2, a k = 1 - q := by
    simp [a, Finset.sum_range_succ, mixed_low hq n 0 (by decide),
      mixed_low hq n 1 le_rfl, sineWindowCoefficient_one hq.le, sub_eq_add_neg]
  rw [grid_series hq, ← hs.sum_add_tsum_nat_add 2, he,
    show 1 - (1 - q + ∑' k, a (k+2)) - q = -(∑' k, a (k+2)) by ring, abs_neg]
  exact hb.trans_eq (by ring)

/-- info: 'RiemannResearch.Analysis.SineParity.gridMass_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gridMass_tendsto

/-- info: 'RiemannResearch.Analysis.SineParity.gridMass_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gridMass_linear

end RiemannResearch.Analysis.SineParity
