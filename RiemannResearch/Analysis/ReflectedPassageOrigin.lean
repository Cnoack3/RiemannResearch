import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# A cumulative reflected passage criterion at one endpoint

One admissible path spends the whole interval [0,1] in a specified row.
The reflected step at a zero with displacement d has amplitude cosh(d log p).
A row of positive prime cosines on sufficiently large primes then yields an
arbitrarily large raw passage divided by the square root of the mesh count
when d is nonzero. The necessary row-visibility input is an explicit
hypothesis of the cumulative criterion. The critical-line bound is uniform
on every nonempty array, independently of any distributional limit.

Source: the reflected array in SharedPrimeArrayBounds, and the single-row
observation in the Prime Phases and Airy Sheet research discussion. The
endpoint 0,0 of the edge field corresponds to physical endpoints 0,1.
-/

noncomputable section
open Set Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- One legal partition spends the entire duration in row i. -/
theorem row_increment_le_passage {n : ℕ} (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, Continuous (w i)) (a b : ℝ) (i : Fin n) :
    w i b - w i a ≤ passage w a b := by
  let s : Fin (n+1) → unitInterval := fun k => if k.val ≤ i.val then 0 else 1
  have hs : s ∈ cuts n := by
    refine ⟨?_, ?_, ?_⟩
    · simp [s]
    · simp [s, not_le.mpr i.isLt]
    · intro k l hkl
      by_cases hk : k.val ≤ i.val
      · simp [s, hk]
      · have hl : ¬ l.val ≤ i.val := fun h => hk ((show k.val ≤ l.val from hkl).trans h)
        simp [s, hk, hl]
  have he : score w a b s = w i b - w i a := by
    unfold score
    rw [Finset.sum_eq_single i]
    · simp [s, cutTime]
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hj : j.val ≤ i.val
      · have hk : j.val + 1 ≤ i.val := by omega
        simp [s, hj, hk]
      · have hk : ¬ j.val + 1 ≤ i.val := by omega
        simp [s, hj, hk]
    · simp
  obtain ⟨t, _, hmax, ht⟩ := exists_max_score (Nat.zero_lt_of_lt i.isLt) w hw a b
  rw [hmax, ← he]
  exact ht s hs

private def overlap (r : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t-r))

private theorem overlap_mono (r : ℕ) : Monotone (overlap r) := by
  intro x y hxy
  unfold overlap
  gcongr

private theorem overlap_sum (N : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.range N, overlap r t = max 0 t - max 0 (t-N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ, overlap]
    grind

private theorem overlap_total (m : ℕ) :
    ∑ r ∈ Finset.range (3*m), (overlap r ((m:ℝ)*(1+1)) - overlap r ((m:ℝ)*(0+1))) = m := by
  rw [Finset.sum_sub_distrib, overlap_sum, overlap_sum]
  push_cast
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  rw [max_eq_right (show 0 ≤ (m:ℝ)*(1+1) by positivity),
    max_eq_left (show (m:ℝ)*(1+1) - 3*m ≤ 0 by linarith),
    max_eq_right (show 0 ≤ (m:ℝ)*(0+1) by positivity),
    max_eq_left (show (m:ℝ)*(0+1) - 3*m ≤ 0 by linarith)]
  ring

private theorem row_eq_sum (m j : ℕ) (d γ t : ℝ) :
    row .pareto m d γ j t =
      (∑ r ∈ Finset.range (3*m), step .pareto m j r d γ * overlap r ((m:ℝ)*(t+1))) /
        Real.sqrt m := rfl

private theorem row_continuous (m j : ℕ) (d γ : ℝ) : Continuous (row .pareto m d γ j) := by
  have h : row .pareto m d γ j = fun t =>
      (∑ r ∈ Finset.range (3*m), step .pareto m j r d γ * overlap r ((m:ℝ)*(t+1))) /
        Real.sqrt m := rfl
  rw [h]
  unfold overlap
  fun_prop

private theorem row_incr (m j : ℕ) (d γ a b : ℝ) :
    row .pareto m d γ j b - row .pareto m d γ j a =
      (∑ r ∈ Finset.range (3*m), step .pareto m j r d γ *
        (overlap r ((m:ℝ)*(b+1)) - overlap r ((m:ℝ)*(a+1)))) / Real.sqrt m := by
  simp only [row_eq_sum, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Raw reflected passage between physical endpoints 0 and 1, divided by √m.
The deterministic edge centering and the multiplier n^(1/6) are absent. -/
def reflectedOrigin (order : RowOrder) (n m : ℕ) (d γ : ℝ) : ℝ :=
  passage (fun i : Fin n => row .pareto m d γ (order.index i)) 0 1 / Real.sqrt m

/-- Exact relation to the centered edge field at its origin. -/
theorem field_origin_reflected (order : RowOrder) (n m : ℕ) (hm : 0 < m) (d γ : ℝ) :
    field .pareto order n m d γ 0 0 =
      (n:ℝ)^(1/6:ℝ) * (reflectedOrigin order n m d γ * Real.sqrt m - 2*Real.sqrt n) := by
  have hs : Real.sqrt (m:ℝ) ≠ 0 := by positivity
  simp [field, left, right, reflectedOrigin, hs]

private theorem critical_increment_bound {m : ℕ} (hm : 0 < m) (j : ℕ) (γ a b : ℝ) (hab : a ≤ b) :
    |row .pareto m 0 γ j b - row .pareto m 0 γ j a| ≤ Real.sqrt 2 * Real.sqrt m * (b-a) := by
  let A := (m:ℝ)*(a+1)
  let B := (m:ℝ)*(b+1)
  have hAB : A ≤ B := by dsimp [A,B]; gcongr
  have hs : 0 < Real.sqrt (m:ℝ) := by positivity
  have hsum : ∑ r ∈ Finset.range (3*m), (overlap r B - overlap r A) ≤ (m:ℝ)*(b-a) := calc
    _ ≤ B-A := sum_clipped_increment_le _ hAB
    _ = _ := by dsimp [A,B]; ring
  have hstep (r : ℕ) : |step .pareto m j r 0 γ| ≤ Real.sqrt 2 := by
    simp only [step, View.amplitude, zero_mul, Real.cosh_zero, one_mul, primeStep, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
  rw [row_incr, abs_div, abs_of_nonneg hs.le]
  apply (div_le_iff₀ hs).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (3*m), Real.sqrt 2 * (overlap r B - overlap r A) := by
      apply Finset.sum_le_sum
      intro r _
      have hdiff := sub_nonneg.mpr (overlap_mono r hAB)
      rw [abs_mul, abs_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_right (hstep r) hdiff
    _ ≤ Real.sqrt 2 * ((m:ℝ)*(b-a)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      linear_combination (Real.sqrt 2*(b-a)) * (Real.sq_sqrt (Nat.cast_nonneg m)).symm

theorem reflectedOrigin_critical (order : RowOrder) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (γ : ℝ) :
    |reflectedOrigin order n m 0 γ| ≤ Real.sqrt 2 := by
  let w := fun i : Fin n => row .pareto m 0 γ (order.index i)
  let z := fun (_ : Fin n) (_ : ℝ) => (0 : ℝ)
  have hw : ∀ i, Continuous (w i) := fun i => row_continuous m _ 0 γ
  have hz : ∀ i, Continuous (z i) := fun _ => continuous_const
  obtain ⟨_, _, he, _⟩ := exists_max_score hn z hz 0 1
  have hz0 : passage z 0 1 = 0 := by rw [he]; simp [score,z]
  have hb := passage_stability_of_increment_bound hn w z hw hz (a := 0) (b := 1)
    (ε := Real.sqrt 2 * Real.sqrt m) zero_le_one (fun i a b _ hab _ => by
      simpa only [w, z, sub_zero] using critical_increment_bound hm (order.index i) γ a b hab)
  simp only [hz0,sub_zero,mul_one] at hb
  have hs : 0 < Real.sqrt (m:ℝ) := by positivity
  rw [reflectedOrigin, abs_div, abs_of_nonneg hs.le]
  exact (div_le_iff₀ hs).mpr hb

/-- A lower bound on every step of one row gives the same lower bound for
normalized passage. All other rows can be crossed at zero duration. -/
theorem le_reflectedOrigin_of_row (order : RowOrder) {n m : ℕ} (hm : 0 < m) (d γ B : ℝ)
    (j : Fin n) (hrow : ∀ r < 3*m, B ≤ step .pareto m j r d γ) :
    B ≤ reflectedOrigin order n m d γ := by
  have hs : 0 < Real.sqrt (m:ℝ) := by positivity
  let w := fun i : Fin n => row .pareto m d γ (order.index i)
  have hw : ∀ i, Continuous (w i) := fun i => row_continuous m _ d γ
  have hi : order.index (order.index j) = j := by cases order <;> simp [RowOrder.index]
  have hp := row_increment_le_passage w hw 0 1 (order.index j)
  dsimp only [w] at hp
  rw [hi] at hp
  unfold reflectedOrigin
  apply (le_div_iff₀ hs).mpr
  apply le_trans _ hp
  rw [row_incr]
  apply (le_div_iff₀ hs).mpr
  calc
    _ = B*(m:ℝ) := by rw [mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg m)]
    _ = ∑ r ∈ Finset.range (3*m),
        B * (overlap r ((m:ℝ)*(1+1)) - overlap r ((m:ℝ)*(0+1))) := by
          rw [← Finset.mul_sum, overlap_total]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right (hrow r (Finset.mem_range.mp hr))
      exact sub_nonneg.mpr (overlap_mono _ (by gcongr <;> norm_num))

/-- A prime band with a positive cosine forces exponential growth in the
product of its least log-prime and the zero's absolute displacement. -/
theorem reflectedOrigin_visible_row (order : RowOrder) {n m : ℕ} (hm : 0 < m) (d γ L : ℝ)
    (j : Fin n)
    (hrow : ∀ r < 3*m, L ≤ logCell m j r ∧ (1/2:ℝ) ≤ Real.cos (γ * logCell m j r)) :
    Real.exp (|d| * L)/4 ≤ reflectedOrigin order n m d γ := by
  apply le_reflectedOrigin_of_row order hm d γ _ j
  intro r hr
  let l := logCell m j r
  obtain ⟨hl, hc⟩ := hrow r hr
  have hel : Real.exp (|d| * L) ≤ Real.exp (|d| * l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  have ha : Real.exp (|d| * l) / 2 ≤ Real.cosh (d*l) := by
    rw [Real.cosh_eq]
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
      linarith [Real.exp_pos (-(d*l))]
    · rw [abs_of_nonpos hd, neg_mul]
      linarith [Real.exp_pos (d*l)]
  have hu : 1 ≤ Real.sqrt (2:ℝ) := by norm_num
  have hv : (1/2:ℝ) ≤ Real.sqrt 2 * Real.cos (γ*l) := calc
    _ = (1:ℝ)*(1/2:ℝ) := by ring
    _ ≤ _ := mul_le_mul hu hc (by norm_num) (Real.sqrt_nonneg _)
  change _ ≤ Real.cosh (d*l) * (Real.sqrt 2 * Real.cos (γ*l))
  calc
    _ = (Real.exp (|d| * L) / 2) * (1/2:ℝ) := by ring
    _ ≤ _ := mul_le_mul ((div_le_div_of_nonneg_right hel (by norm_num)).trans ha)
      hv (by norm_num) (by linarith [Real.one_le_cosh (d*l)])

/-- Arithmetic row condition. It only asks for visibility of each fixed
positive ordinate beyond every fixed log-prime threshold. -/
def ReflectedRowVisibility : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ L : ℝ, ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, ∀ r < 3*n^3,
    L ≤ logCell (n^3) j r ∧ (1/2:ℝ) ≤ Real.cos (γ * logCell (n^3) j r)

theorem reflectedOrigin_diverges (hvis : ReflectedRowVisibility) (order : RowOrder)
    {d γ : ℝ} (hd : d ≠ 0) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => reflectedOrigin order n (n^3) d γ) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let L := 4*B / |d|
  have he : |d| * L = 4*B := by unfold L; field_simp
  have hexp : B ≤ Real.exp (|d| * L)/4 := by rw [he]; linarith [Real.add_one_le_exp (4*B)]
  filter_upwards [hvis γ hγ L, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  obtain ⟨j,hj⟩ := hn
  exact hexp.trans (reflectedOrigin_visible_row order (by positivity) d γ L j hj)

/-- A single absolute upper bound on the entire positive-height zero prefix
at arbitrarily large cutoffs. Absolute here means a constant independent of T.
The quantity inside the comparison is a signed raw maximum. -/
def CofinalReflectedOriginBound (order : RowOrder) : Prop :=
  ∃ B : ℝ, ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ ∀ ρ ∈ ActualZeroOrdinate.cutoff T,
    reflectedOrigin order (rows T) (mesh T) (ρ.re-1/2) ρ.im ≤ B

private theorem all_on_line : (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
  MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

theorem cofinalReflectedOriginBound_of_RH (order : RowOrder) (h : RiemannHypothesis) :
    CofinalReflectedOriginBound order := by
  refine ⟨Real.sqrt 2, fun H => ?_⟩
  obtain ⟨T, hn, hT⟩ := ((cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0).and
    (eventually_ge_atTop H)).exists
  refine ⟨T, hT, ?_⟩
  intro ρ hρ
  rw [all_on_line.mpr h T ρ hρ,sub_self]
  exact (le_abs_self _).trans (reflectedOrigin_critical order hn (by unfold mesh; positivity) _)

/-- With the arithmetic visibility of each fixed ordinate, a cumulative
boundedness criterion for one endpoint is equivalent to RH. The hypothesis
is about prime phases and assumes no zero statistics. -/
theorem cofinalReflectedOriginBound_iff_RH_of_visibility (hvis : ReflectedRowVisibility)
    (order : RowOrder) : CofinalReflectedOriginBound order ↔ RiemannHypothesis := by
  refine ⟨?_,cofinalReflectedOriginBound_of_RH order⟩
  rintro ⟨B,hB⟩
  apply all_on_line.mp
  intro H ρ hρ
  obtain ⟨hz,hpos,hheight⟩ := mem_cutoff.mp hρ
  by_contra hne
  have hd := (reflectedOrigin_diverges hvis order (sub_ne_zero.mpr hne) hpos).comp
    cubic_schedule_limits.rows_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hd.eventually_gt_atTop B)
  obtain ⟨T,hT,hu⟩ := hB (max A H)
  have he : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hpos,hheight.trans ((le_max_right _ _).trans hT)⟩
  exact (not_lt.mpr (hu ρ he)) (hA T ((le_max_left _ _).trans hT))

#print axioms cofinalReflectedOriginBound_iff_RH_of_visibility

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
