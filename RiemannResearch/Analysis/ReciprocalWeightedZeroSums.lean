import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ZeroCountReciprocalSquareTail
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reciprocal-square sums over individual positive zeta-zero occurrences

Source: the supplied reciprocal-square sampling argument. The height count used below
is the repository's unconditional Riemann–von Mangoldt estimate. All cutoffs include
the upper endpoint and all copies at that endpoint.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ReciprocalWeightedZeros
open ActualZeroOrdinate

def height (c : PositiveCopies) : ℝ := c.1.1.im
def includeCopy (T : ℝ) : Copies T ↪ PositiveCopies where
  toFun c := ⟨⟨c.1.1, (mem_cutoff_iff_zeta.mp c.1.2).1, (mem_cutoff.mp c.1.2).2.1⟩, c.2⟩
  inj' := by
    rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
    obtain rfl : a = b := congrArg (fun c : PositiveCopies => c.1.1) h
    have h' := congrArg (fun c : PositiveCopies => c.2.val) h
    obtain rfl : i = j := Fin.ext h'
    rfl
def through (T : ℝ) : Finset PositiveCopies := Finset.univ.map (includeCopy T)
theorem mem_through {T : ℝ} {c : PositiveCopies} : c ∈ through T ↔ height c ≤ T := by
  classical
  rcases c with ⟨⟨z, hz⟩, i⟩
  constructor
  · intro h
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h
    exact (congrArg height hb) ▸ (mem_cutoff.mp b.1.2).2.2
  · intro h
    exact Finset.mem_map.mpr
      ⟨⟨⟨z, mem_cutoff_iff_zeta.mpr ⟨hz.1, hz.2, h⟩⟩, i⟩, Finset.mem_univ _, rfl⟩

theorem height_pos (c : PositiveCopies) : 0 < height c := c.1.property.2

@[simp] theorem card_through (T : ℝ) : (through T).card = Ncount 0 T := by
  simp only [through, Finset.card_map, Finset.card_univ, card_copies]

theorem sum_through (T : ℝ) (f : ℂ → ℝ) :
    (∑ c ∈ through T, f c.1.1) = realSum T f := by
  rw [realSum_eq_copies, through, Finset.sum_map]
  rfl

def weight (c : PositiveCopies) : ℝ := 1 / height c ^ 2

theorem weight_pos (c : PositiveCopies) : 0 < weight c :=
  one_div_pos.mpr (sq_pos_of_pos (height_pos c))

theorem tendsto_through : Tendsto through atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  obtain ⟨B, hB⟩ := (s.image height).exists_le
  filter_upwards [eventually_ge_atTop B] with T ht c hc
  exact mem_through.mpr ((hB _ (Finset.mem_image_of_mem _ hc)).trans ht)

/-- Integrability across zero follows from the positive starting ordinate of the step. -/
private theorem step_intervalIntegrable {a b y : ℝ} (hab : a ≤ b) (hy : 0 < y) :
    IntervalIntegrable (tailStep y) volume a b := by
  let f := fun t : ℝ => 2 / (max y t) ^ 3
  have hf : Continuous f := continuous_const.div
    ((continuous_const.max continuous_id).pow 3)
    (fun t => pow_ne_zero _ (hy.trans_le (le_max_left _ _)).ne')
  have he : tailStep y = (Ioi y).indicator f := by
    funext t
    by_cases ht : y < t
    · simp [tailStep, Set.indicator, f, ht, max_eq_right ht.le]
    · simp [tailStep, Set.indicator, ht]
  rw [he, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.indicator
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf.intervalIntegrable a b))
    measurableSet_Ioi

/-- Finite Abel summation for arbitrary signed charges on the copies. -/
theorem finite_abel {a b : ℝ} (hab : a ≤ b) (s : Finset PositiveCopies)
    (h : ∀ c ∈ s, a ≤ height c ∧ height c ≤ b) (q : PositiveCopies → ℝ) :
    (∑ c ∈ s, q c * weight c) =
      (∑ c ∈ s, q c) / b ^ 2 +
      ∫ t in a..b, ∑ c ∈ s, q c * tailStep (height c) t := by
  rw [intervalIntegral.integral_finsetSum (fun c _ =>
    (step_intervalIntegrable hab (height_pos c)).const_mul (q c)), Finset.sum_div]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  rw [tailStep_integral (height_pos c) (h c hc).1 (h c hc).2]
  unfold weight
  ring

private def logPrimitive (t : ℝ) := -(2 * (Real.log t + 1) / t)

private theorem logPrimitive_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logPrimitive (2 * Real.log t / t ^ 2) t := by
  apply ((((hasDerivAt_const t (2 : ℝ)).mul ((Real.hasDerivAt_log ht.ne').add_const 1)).div
    (hasDerivAt_id t) ht.ne').neg).congr_deriv
  simp only [Pi.mul_apply, id_eq]
  field_simp [ht.ne']
  ring

/-- A finite tail bound uniform over all subsets, from an upper count alone. -/
theorem finite_tail_bound {T : ℝ} (hT : 1 ≤ T)
    (hc : ∀ t ≥ T, (Ncount 0 t : ℝ) ≤ t * Real.log t)
    (s : Finset PositiveCopies) (hs : ∀ c ∈ s, T < height c) :
    ∑ c ∈ s, weight c ≤ 2 * (Real.log T + 1) / T := by
  classical
  obtain ⟨B, hB⟩ := (s.image height).exists_le
  let R := max T B
  have hTR : T ≤ R := le_max_left _ _
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hr : 0 < R := ht.trans_le hTR
  have hR c (h : c ∈ s) : height c ≤ R :=
    (hB _ (Finset.mem_image_of_mem _ h)).trans (le_max_right _ _)
  have hcard : (s.card : ℝ) ≤ R * Real.log R := by
    have h := Finset.card_le_card (show s ⊆ through R from fun c h => mem_through.mpr (hR c h))
    rw [card_through] at h
    exact (Nat.cast_le.mpr h).trans (hc R hTR)
  have hstep t (h : t ∈ Icc T R) :
      (∑ c ∈ s, tailStep (height c) t) ≤ 2 * Real.log t / t ^ 2 := by
    let k := s.filter (fun c => height c < t)
    have hk : (k.card : ℝ) ≤ t * Real.log t := by
      have hsub : k ⊆ through t := fun c hc' =>
        mem_through.mpr (Finset.mem_filter.mp hc').2.le
      have hb := Finset.card_le_card hsub
      rw [card_through] at hb
      exact (Nat.cast_le.mpr hb).trans (hc t h.1)
    have hsum : (∑ c ∈ s, tailStep (height c) t) = (k.card : ℝ) * (2 / t ^ 3) := by
      simp [k, tailStep, Set.indicator, ← Finset.sum_filter, nsmul_eq_mul]
    have ht' := ht.trans_le h.1
    rw [hsum]
    calc
      _ ≤ (t * Real.log t) * (2 / t ^ 3) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by field_simp [ht'.ne']
  have hI : IntervalIntegrable (fun t => 2 * Real.log t / t ^ 2) volume T R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTR]
    intro t h
    have hn := (ht.trans_le h.1).ne'
    exact ((continuousAt_const.mul (Real.continuousAt_log hn)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hn)).continuousWithinAt
  have hIS : IntervalIntegrable (fun t => ∑ c ∈ s, tailStep (height c) t) volume T R := by
    rw [show (fun t => ∑ c ∈ s, tailStep (height c) t) =
        ∑ c ∈ s, tailStep (height c) by funext t; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum s (fun c _ => step_intervalIntegrable hTR (height_pos c))
  have hInt := intervalIntegral.integral_mono_on hTR hIS hI hstep
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => logPrimitive_deriv
    (ht.trans_le (by rw [uIcc_of_le hTR] at h; exact h.1))) hI] at hInt
  have hEq := finite_abel hTR s (fun c h => ⟨(hs c h).le, hR c h⟩) (fun _ => (1:ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hEq
  have hlast : R * Real.log R / R ^ 2 + logPrimitive R = -(Real.log R + 2) / R := by
    unfold logPrimitive
    field_simp [hr.ne']
    ring
  have hend : R * Real.log R / R ^ 2 + logPrimitive R ≤ 0 := by
    rw [hlast]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_nonneg (hT.trans hTR)]) hr.le
  have hbase : -logPrimitive T = 2 * (Real.log T + 1) / T := by simp [logPrimitive]
  linarith [div_le_div_of_nonneg_right hcard (sq_nonneg R)]

private theorem eventual_upper_count :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ ∀ t ≥ T, (Ncount 0 t : ℝ) ≤ t * Real.log t := by
  have hpi : 1 / (2 * Real.pi) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_count_le_log_of_lt hpi)
  filter_upwards [eventually_ge_atTop (max 1 B)] with T h
  exact ⟨(le_max_left _ _).trans h, fun t ht => by
    simpa using hB t ((le_max_right _ _).trans (h.trans ht))⟩

theorem weight_summable : Summable weight := by
  classical
  obtain ⟨T, hT, hc⟩ := eventual_upper_count.exists
  apply summable_of_sum_le (fun c => (weight_pos c).le)
    (c := (∑ c ∈ through T, weight c) + 2 * (Real.log T + 1) / T)
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun c => height c ≤ T)]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun c h => mem_through.mpr (Finset.mem_filter.mp h).2) (fun c _ _ => (weight_pos c).le)
  · apply finite_tail_bound hT hc
    intro c h
    exact lt_of_not_ge (Finset.mem_filter.mp h).2

def W : ℝ := ∑' c, weight c

def tailMass (T : ℝ) : ℝ := ∑' c : PositiveCopies, if T < height c then weight c else 0

theorem tailMass_nonneg (T : ℝ) : 0 ≤ tailMass T :=
  tsum_nonneg fun c => by split <;> first | exact (weight_pos c).le | exact le_rfl

theorem eventually_tailMass_le :
    ∀ᶠ T : ℝ in atTop, tailMass T ≤ 2 * (Real.log T + 1) / T := by
  classical
  filter_upwards [eventual_upper_count] with T h
  apply (weight_summable.indicator {c | T < height c}).tsum_le_of_sum_le
  intro s
  simp only [Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter]
  exact finite_tail_bound h.1 h.2 _ (fun c hc => (Finset.mem_filter.mp hc).2)

theorem tailMass_isBigO :
    tailMass =O[atTop] (fun T : ℝ => Real.log T / T) := by
  apply Asymptotics.IsBigO.of_bound 4
  filter_upwards [eventually_tailMass_le, eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h ht hl
  rw [Real.norm_eq_abs, abs_of_nonneg (tailMass_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) ht.le)]
  apply h.trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- Exact finite mass and omitted mass for any summable observable. -/
theorem partition_sum {f : PositiveCopies → ℝ} (hf : Summable f) (T : ℝ) :
    (∑' c, f c) = (∑ c ∈ through T, f c) +
      ∑' c, if T < height c then f c else 0 := by
  classical
  let p : Set PositiveCopies := ↑(through T)
  have h := (hf.indicator p).tsum_add (hf.indicator pᶜ)
  have h1 : (∑' c, p.indicator f c) = ∑ c ∈ through T, f c :=
    (tsum_eq_sum (s := through T) (fun c hc => Set.indicator_of_notMem hc _)).trans
      (Finset.sum_congr rfl fun c hc => Set.indicator_of_mem hc _)
  have h2 : pᶜ.indicator f = fun c => if T < height c then f c else 0 := by
    funext c
    simp [Set.indicator, p, mem_through]
  rw [← h1, ← h2, ← h]
  congr 1
  funext c
  by_cases hc : c ∈ p <;> simp [Set.indicator, hc]

end RiemannResearch.Analysis.ReciprocalWeightedZeros
