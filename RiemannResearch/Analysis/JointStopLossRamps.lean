import RiemannResearch.Analysis.AriasRodgersPrimeRanks
import RiemannResearch.Analysis.PrimeGapBandLocalization

/-! # Recovering a joint lower orthant from products of put spreads

Each coordinate uses the increment of the put payoff between strikes q and q+h.
The products below test all coordinates of the same observation. The limiting
statement retains convergence of the empirical product means as a hypothesis.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology BoundedContinuousFunction

namespace RiemannResearch.Analysis.JointStopLossRamps
open ActualZeroOrdinate

def ramp (q h x : ℝ) : ℝ := (max (q + h - x) 0 - max (q - x) 0) / h

theorem ramp_nonneg (q x : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ ramp q h x := by
  unfold ramp
  apply div_nonneg _ hh.le
  exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

theorem ramp_le_one (q x : ℝ) {h : ℝ} (hh : 0 < h) :
    ramp q h x ≤ 1 := by
  unfold ramp
  apply (div_le_iff₀ hh).2
  rw [one_mul, sub_le_iff_le_add]
  apply max_le
  · linarith [le_max_left (q - x) (0 : ℝ)]
  · linarith [le_max_right (q - x) (0 : ℝ)]

theorem ramp_eq_one {q x h : ℝ} (hh : 0 < h) (hx : x ≤ q) :
    ramp q h x = 1 := by
  unfold ramp
  rw [max_eq_left (by linarith : 0 ≤ q + h - x), max_eq_left (sub_nonneg.mpr hx)]
  field_simp [hh.ne'] <;> ring

theorem ramp_eq_zero {q x h : ℝ} (hh : 0 < h) (hx : q + h ≤ x) :
    ramp q h x = 0 := by
  simp [ramp, max_eq_right (by linarith : q+h-x ≤ 0),
    max_eq_right (by linarith : q-x ≤ 0)]

variable {d : ℕ}

def shift (q : Fin d → ℝ) (h : ℝ) (i : Fin d) : ℝ := q i + h

def box (q x : Fin d → ℝ) : ℝ := by
  classical
  exact if ∀ i, x i ≤ q i then 1 else 0

def joint (q : Fin d → ℝ) (h : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, ramp (q i) h (x i)

theorem box_le_joint_le_box (q x : Fin d → ℝ) {h : ℝ} (hh : 0 < h) :
    box q x ≤ joint q h x ∧ joint q h x ≤ box (shift q h) x := by
  classical
  constructor
  · by_cases hin : ∀ i, x i ≤ q i
    · have he (i : Fin d) := ramp_eq_one hh (hin i)
      simp [box, joint, hin, he]
    · simp only [box, if_neg hin, joint]
      exact Finset.prod_nonneg (fun _ _ => ramp_nonneg _ _ hh)
  · by_cases hin : ∀ i, x i ≤ shift q h i
    · simp only [box, if_pos hin, joint]
      calc
        _ ≤ ∏ _i : Fin d, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => ramp_nonneg _ _ hh)
          (fun _ _ => ramp_le_one _ _ hh)
        _ = 1 := by simp
    · have ho := hin
      push Not at ho
      obtain ⟨i, hi⟩ := ho
      have he : ramp (q i) h (x i) = 0 := ramp_eq_zero hh (by simpa [shift] using hi.le)
      have hz : joint q h x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) he
      simp [box, hin, hz]

def average (N : ℕ) (X : ℕ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, f (X j)) / (N : ℝ)

theorem average_mono (N : ℕ) (X : ℕ → Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (h : ∀ x, f x ≤ g x) : average N X f ≤ average N X g := by
  unfold average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun j _ => h (X j)

theorem mean_sandwich (N : ℕ) (X : ℕ → Fin d → ℝ) (q : Fin d → ℝ)
    {h : ℝ} (hh : 0 < h) :
    average N X (joint (shift q (-h)) h) ≤ average N X (box q) ∧
      average N X (box q) ≤ average N X (joint q h) := by
  have back : shift (shift q (-h)) h = q := by
    funext i
    simp [shift]
  exact ⟨average_mono N X (fun x => by
      simpa only [back] using (box_le_joint_le_box (shift q (-h)) x hh).2),
    average_mono N X (fun x => (box_le_joint_le_box q x hh).1)⟩

/-- This diagonal continuity condition also applies when full continuity
of the candidate CDF has not been established away from the threshold q. -/
def DiagonalContinuity (F : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
    F q - ε < F (shift q (-h)) ∧ F (shift q h) < F q + ε

theorem diagonalContinuity_of_continuousAt {F : (Fin d → ℝ) → ℝ} {q : Fin d → ℝ}
    (hc : ContinuousAt F q) : DiagonalContinuity F q := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Metric.continuousAt_iff.mp hc) ε hε
  have bound (r : ℝ) : dist (shift q r) q ≤ |r| := by
    apply (dist_pi_le_iff (abs_nonneg r)).2
    intro i
    simp [Real.dist_eq, shift]
  have hp : 0 < δ/2 := by linarith
  have hl : dist (shift q (-(δ/2))) q < δ := by
    exact (bound _).trans_lt (by rw [abs_neg, abs_of_pos hp]; linarith)
  have hr : dist (shift q (δ/2)) q < δ := by
    exact (bound _).trans_lt (by rw [abs_of_pos hp]; linarith)
  have Hl := hd hl
  have Hr := hd hr
  rw [Real.dist_eq, abs_lt] at Hl Hr
  exact ⟨δ/2, hp, by linarith [Hl.1], by linarith [Hr.2]⟩

/-- If the put-spread products converge at every fixed strike and width,
they determine the joint lower-orthant probability at each continuity point.
The arithmetic convergence of those products is a separate premise. -/
theorem cdf_tendsto_of_joint_put_spreads (X : ℕ → ℕ → Fin d → ℝ)
    (F : (Fin d → ℝ) → ℝ) (S : (Fin d → ℝ) → ℝ → ℝ) (q : Fin d → ℝ)
    (hcompare : ∀ a h, 0 < h →
      Tendsto (fun N => average N (X N) (joint a h)) atTop (𝓝 (S a h)))
    (hmodel : ∀ a h, 0 < h → F a ≤ S a h ∧ S a h ≤ F (shift a h))
    (hc : DiagonalContinuity F q) :
    Tendsto (fun N => average N (X N) (box q)) atTop (𝓝 (F q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h, hh, hl, hr⟩ := hc ε hε
  have lo : F q - ε < S (shift q (-h)) h := hl.trans_le (hmodel _ _ hh).1
  have hi : S q h < F q + ε := (hmodel _ _ hh).2.trans_lt hr
  filter_upwards [(hcompare (shift q (-h)) h hh).eventually (lt_mem_nhds lo),
    (hcompare q h hh).eventually (gt_mem_nhds hi)] with N hNlo hNhi
  change F q - ε < average N (X N) (joint (shift q (-h)) h) at hNlo
  change average N (X N) (joint q h) < F q + ε at hNhi
  have hmid := mean_sandwich N (X N) q hh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hNlo, hmid.1], by linarith [hNhi, hmid.2]⟩

/-- Narrowing the normalized spread loses any uniform modulus at its strike.
The two test points are within an arbitrary prescribed positive distance. -/
theorem shrinking_spreads_lose_uniform_modulus (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧
      |ramp q h q - ramp q h (q+h)| = 1 := by
  have hp : 0 < δ/2 := half_pos hδ
  refine ⟨δ/2, hp, by linarith, ?_⟩
  rw [ramp_eq_one hp le_rfl, ramp_eq_zero hp le_rfl]
  norm_num

theorem joint_range (q x : Fin d → ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ joint q h x ∧ joint q h x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => ramp_nonneg _ _ hh),
    (box_le_joint_le_box q x hh).2.trans (by
      classical
      unfold box
      split <;> norm_num)⟩

def jointBCF (q : Fin d → ℝ) {h : ℝ} (hh : 0 < h) : (Fin d → ℝ) →ᵇ ℝ where
  toFun := joint q h
  continuous_toFun := by unfold joint ramp; fun_prop
  map_bounded' := by
    refine ⟨1, fun x y => ?_⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(joint_range q x hh).1,(joint_range q x hh).2,
      (joint_range q y hh).1,(joint_range q y hh).2]

/-- The condition-(iv) put spreads take every coordinate from the same
uniform inverse-count rank and retain all successors of the last root. -/
theorem mean_joint_contour_of_conditionIV {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {P : ProbabilityMeasure (ℕ → ℝ)}
    (hIV : AriasRodgersSpacing.ConditionIV P) (k : ℕ)
    (q : Fin (k+1) → ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun N => average (N+1) (AriasRodgersPrimeRanks.contourBlock A k) (joint q h))
      atTop (𝓝 (∫ y, joint q h (ThreePrimeFirstGap.projectBlock k y) ∂P)) := by
  have ht := (hIV k (jointBCF q hh)).comp (tendsto_add_atTop_nat 1)
  apply ht.congr
  intro N
  rw [Function.comp_apply, AriasRodgersSpacing.testMean_succ]
  have he : AriasRodgersPrimeRanks.contourBlock A k = fun j i => ThreePrimeFirstGap.positions j i.val :=
    funext (AriasRodgersPrimeRanks.contourBlock_eq hA hb k)
  rw [he]
  let B := fun j (i : Fin (k+1)) => ThreePrimeFirstGap.positions j i.val
  change (∫ v, joint q h v ∂(ThreePrimeFirstGap.labelLaw N B)) =
      (∑ j ∈ Finset.range (N+1), joint q h (B j)) / ((N + 1 : ℕ) : ℝ)
  simpa only [UniformLabels.law, Nat.add_sub_cancel] using
    UniformLabels.integral_law (N+1) (Nat.zero_lt_succ N) B (joint q h)
      (jointBCF q hh).continuous.measurable

/-- Put-spread weights stay bounded by one even when strikes and widths
vary with height. Removing the Ingham exterior and long starts therefore
costs a vanishing *normalized* error. No rate at one-pair precision is asserted. -/
theorem joint_deletion_tendsto (k : ℕ) (g R h : ℝ → ℝ) (q : ℝ → Fin d → ℝ)
    (X : ℝ → ℕ → Fin d → ℝ) (hg : ∀ᶠ T in atTop, 0 ≤ g T)
    (hR : Tendsto R atTop atTop) (hh : ∀ᶠ T in atTop, 0 < h T) :
    Tendsto (fun T => ActualInfinitePrimeTorus.originalGapTestAverage T k
        (fun j => (joint (q T) (h T) (X T j) : ℂ)) -
      ActualInfinitePrimeTorus.retainedGapTestAverage T k (g T) (R T)
        (fun j => (joint (q T) (h T) (X T j) : ℂ))) atTop (𝓝 0) := by
  apply ActualInfinitePrimeTorus.boundedGapTest_deletion_tendsto k g R hg hR _ 1
  filter_upwards [hh] with T hT
  intro j _
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (joint_range _ _ hT).1] using
    (joint_range (q T) (X T j) hT).2

#print axioms mean_joint_contour_of_conditionIV
#print axioms cdf_tendsto_of_joint_put_spreads
#print axioms joint_deletion_tendsto

end RiemannResearch.Analysis.JointStopLossRamps
