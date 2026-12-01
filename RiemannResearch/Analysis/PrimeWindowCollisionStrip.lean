import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import RiemannResearch.Analysis.SelbergShortWindowFourthMoment
import RiemannResearch.Analysis.ZeroDPPWindowLattice

/-!
# Linear size and logarithmic localization of actual ordinate collisions

Goldston, *Notes on pair correlation of zeros and prime numbers*, Theorem 8
(10.5), supplies the unshifted Selberg fourth moment. Conrey's density family
and Lamzouri, *The distribution of small gaps between zeros of the Riemann zeta
function*, Lemma 2.3, supply the horizontal density and microscopic row
moment inputs. Their analytic statements are named premises here.

The conclusions apply to actual occurrence labels, including repeated zeros
and reflected pairs. The full ES1 limit still requires a central-strip estimate.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open OrdinateCollisionCertificate MontgomeryPositiveGap ActualMontgomeryExceptionalPairs

private theorem actual_square_le_fourth (T h t : ℝ) :
    actualWindowCount T h t ^ 2 ≤ actualWindowCount T h t ^ 4 := by
  rw [ZeroDPPCorrelation.actualWindowCount_eq_card]
  let n := ZeroDPPCorrelation.translatedWindowCard T h t
  change (n : ℝ)^2 ≤ (n : ℝ)^4
  by_cases hz : n = 0
  · simp [hz]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
    exact pow_le_pow_right₀ hn (by norm_num)

/-- The actual ordered tie excess is O(N), from Selberg at a fixed unfolded
width and the arithmetic zero-count asymptotic. The source moment is explicit. -/
theorem collision_excess_linear_of_selberg (hs : UnshiftedSelbergFourthMoment) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      (occurrenceExcess (copyOrdinate T) : ℝ) ≤ B * (Ncount 0 T : ℝ) := by
  obtain ⟨A,hA,_,hbase⟩ := exists_empty_lower_landau_cutoff
  obtain ⟨C,hC,hbound⟩ := boundedRankWindowMoment_of_unshifted_fourth (r := 1) zero_le_one hs
  refine ⟨8*C, by positivity, ?_⟩
  filter_upwards [hbound,eventually_count_ge_log,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi/A)] with T hm hN hT hlog
  let h := 1 / (Real.log T / (2*Real.pi))
  have hl := Real.log_pos hT
  have hp : 0 < T := zero_lt_one.trans hT
  have hh : 0 < h := by dsimp [h]; positivity
  have hEq : h = 2*Real.pi / Real.log T := by dsimp [h]; field_simp
  have hcut : h ≤ A := by
    rw [hEq, div_le_iff₀ hl]
    exact ((div_le_iff₀ hA).mp hlog).trans_eq (mul_comm _ _)
  have hi := actualWindow_square_split (T := T) hbase hh.le hcut
  have hs2 : Integrable (fun t : ℝ => actualWindowCount T h t ^ 2) :=
    windowCount_sq_integrable _ _ _ _
  have hs4 : Integrable (fun t : ℝ => actualWindowCount T h t ^ 4) :=
    MicroscopicRankCover.actual_window_pow_add_two_integrable T h 2
  have h24 := integral_mono hs2 hs4 (actual_square_le_fourth T h)
  change (∫ t : ℝ, actualWindowCount T h t ^ 4) / T ≤ C at hm
  have h4 := (div_le_iff₀ hp).mp hm
  have hTN : T ≤ 8 * h * (Ncount 0 T : ℝ) := by
    have he : 8 * h * ((1/(16*Real.pi))*T*Real.log T) = T := by
      rw [hEq]
      field_simp [hl.ne', Real.pi_ne_zero] <;> ring
    calc
      T = 8 * h * ((1/(16*Real.pi))*T*Real.log T) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  refine le_of_mul_le_mul_left ?_ hh
  calc
    h * (occurrenceExcess (copyOrdinate T) : ℝ) ≤ (∫ t : ℝ, actualWindowCount T h t ^ 2) := by
      rw [hi]
      nlinarith only [mul_nonneg hh.le (Nat.cast_nonneg (Ncount 0 T) : (0:ℝ) ≤ _),
        unequalTriangle_nonneg T h]
    _ ≤ C*T := h24.trans h4
    _ ≤ C*(8*h*(Ncount 0 T : ℝ)) := mul_le_mul_of_nonneg_left hTN hC
    _ = _ := by ring

open scoped Classical in
def tieWeight (T : ℝ) (e : Copies T × Copies T) : ℝ :=
  if e.1 ≠ e.2 ∧ copyOrdinate T e.1 = copyOrdinate T e.2 then (Ncount 0 T : ℝ)⁻¹ else 0

def normalizedTiesOn (T : ℝ) (s : Finset (Copies T)) : ℝ :=
  ∑ e ∈ s ×ˢ s, tieWeight T e

open scoped Classical in
def centralStrip (T x : ℝ) : Finset (Copies T) :=
  Finset.univ.filter (fun i => mark T i ≤ x)

/-- The complement of a central strip counts every strictly exterior occurrence. -/
theorem horizontal_strip_outside_card {T : ℝ} (hT : 1 < T) (d : ℝ) :
    ((Finset.univ \ centralStrip T (Real.log T * d)).card : ℝ) = strictTail T d := by
  classical
  have hbad : Finset.univ \ centralStrip T (Real.log T*d) =
      Finset.univ.filter (fun i : Copies T => d < copyDisplacement T i) := by
    ext i
    simp [centralStrip,mark,Real.log_pos hT]
  rw [hbad, strictTail, FiniteStrictTail.tail, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_one]

theorem normalizedTiesOn_univ (T : ℝ) : normalizedTiesOn T Finset.univ =
    (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  rw [normalizedTiesOn, Finset.sum_product, occurrenceExcess]
  push_cast
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j <;> simp [tieWeight, he, one_div]

/-- Ties touching a label with horizontal displacement greater than x/log T
contribute at most B exp(-c x) after division by the actual occurrence count. -/
theorem eventually_ties_outside_strip_le (hd : ConreyBaluyotDensityHypothesis)
    (hr : FujiiMicroscopicRowMoments) {c : ℝ} (hc : 0 < c) (hc' : c < 8/7) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T x)| ≤ B * Real.exp (-(c*x)) := by
  classical
  let θ := (8/7-c)/4
  have ht : 0 < θ := by dsimp [θ]; linarith
  have hgap : c < 8/7-2*θ := by dsimp [θ]; linarith
  obtain ⟨B,hB,H⟩ := eventually_signed_strip_deletion_le hd hr ht hc hgap (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨B,hB,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with T H hT
  intro x hx
  let E := Finset.univ \ centralStrip T x
  have hE : ∀ i ∈ E, x ≤ mark T i := by
    intro i hi
    have hn := (Finset.mem_sdiff.mp hi).2
    simp [centralStrip] at hn
    exact hn.le
  have hcomp : Finset.univ \ E = centralStrip T x := by ext i; simp [E]
  let F := fun e : Copies T × Copies T => (tieWeight T e : ℂ)
  have hm (i : Copies T) : 0 ≤ mark T i := by
    unfold mark copyDisplacement
    exact mul_nonneg (Real.log_pos hT).le (abs_nonneg _)
  have h := H x hx E hE F (by
    intro e _
    dsimp [F]
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hties : e.1 ≠ e.2 ∧ copyOrdinate T e.1 = copyOrdinate T e.2
    · have he : e.1.1.1.im = e.2.1.1.im := hties.2
      have hw : gapWeight T e.1 e.2 = 1 := by simp [gapWeight,he]
      have hN : 0 ≤ (Ncount 0 T : ℝ)⁻¹ := by positivity
      simp only [tieWeight, if_pos hties, hw, one_mul, mul_one, abs_of_nonneg hN]
      exact le_mul_of_one_le_right hN
        (Real.one_le_exp (mul_nonneg ht.le (add_nonneg (hm _) (hm _))))
    · simp only [tieWeight, if_neg hties, abs_zero, one_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (gapWeight_nonneg _ _ _)) (Real.exp_pos _).le)
  rw [hcomp] at h
  have hs (s : Finset (Copies T)) : (∑ e ∈ s ×ˢ s, F e) = (normalizedTiesOn T s : ℂ) := by
    simp [F,normalizedTiesOn]
  rw [hs,hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, normalizedTiesOn_univ] at h
  exact h

/-- For any x(T) tending to infinity, ES1 is equivalent to ES1 inside the
shrinking strip whenever x(T)=o(log T). The equivalence itself needs only x(T)→∞. -/
theorem collision_density_iff_central_strip (hd : ConreyBaluyotDensityHypothesis)
    (hr : FujiiMicroscopicRowMoments) {x : ℝ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ Tendsto (fun T => normalizedTiesOn T (centralStrip T (x T))) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := eventually_ties_outside_strip_le hd hr
    (c := 1) (by norm_num) (by norm_num)
  have hz : Tendsto (fun T => B * Real.exp (-(1 * x T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)).const_mul B
  have he : Tendsto (fun T => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
      normalizedTiesOn T (centralStrip T (x T))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [hb,hx.eventually_ge_atTop 0] with T hT hpos
    simpa only [Real.norm_eq_abs] using hT (x T) hpos
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h

open scoped Classical in
/-- Number of *other* occurrence labels at the height of a given label. -/
def tiedNeighbors (T : ℝ) (i : Copies T) : ℕ :=
  ∑ j : Copies T, if i ≠ j ∧ copyOrdinate T i = copyOrdinate T j then 1 else 0

open scoped Classical in
/-- Fraction of occurrence labels belonging to heights of multiplicity at least two. -/
def repeatedLabelFraction (T : ℝ) : ℝ :=
  (∑ i : Copies T, if tiedNeighbors T i = 0 then (0 : ℝ) else 1) / (Ncount 0 T : ℝ)

theorem excess_eq_sum_tiedNeighbors (T : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ) = ∑ i : Copies T, (tiedNeighbors T i : ℝ) := by
  classical
  simp [occurrenceExcess,tiedNeighbors]

private theorem tiedNeighbors_le_rowMass (T : ℝ) (i : Copies T) :
    (tiedNeighbors T i : ℝ) ≤ MontgomeryExceptionalPairs.rowMass Finset.univ (gapWeight T) i := by
  classical
  simp only [tiedNeighbors, Nat.cast_sum, MontgomeryExceptionalPairs.rowMass]
  apply Finset.sum_le_sum
  intro j _
  by_cases ht : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j
  · have he : i.1.1.im = j.1.1.im := ht.2
    simp [ht,gapWeight,he]
  · simpa [ht] using gapWeight_nonneg T i j

theorem repeatedLabelFraction_le_excess (T : ℝ) :
    repeatedLabelFraction T ≤ (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  rw [repeatedLabelFraction,excess_eq_sum_tiedNeighbors]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : tiedNeighbors T i = 0
  · simp [hi]
  · simpa [hi] using (show (1:ℝ) ≤ tiedNeighbors T i by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)

/-- Finite Cauchy–Schwarz with the exact, unweighted fraction of repeated labels. -/
theorem excess_sq_le_repeatedFraction_mul_tieMoment (T : ℝ) :
    ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) ^ 2 ≤
      repeatedLabelFraction T *
        ((∑ i : Copies T, (tiedNeighbors T i : ℝ) ^ 2) / (Ncount 0 T : ℝ)) := by
  classical
  let d (i : Copies T) : ℝ := tiedNeighbors T i
  let v (i : Copies T) : ℝ := if tiedNeighbors T i = 0 then 0 else 1
  let n : ℝ := Ncount 0 T
  have hprod (i : Copies T) : v i * d i = d i := by
    by_cases hi : tiedNeighbors T i = 0 <;> simp [v,d,hi]
  have hsq (i : Copies T) : v i ^ 2 = v i := by dsimp [v]; split_ifs <;> norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Copies T)) v d
  simp only [hprod,hsq] at hcs
  rw [excess_eq_sum_tiedNeighbors]
  change ((∑ i, d i) / n)^2 ≤ ((∑ i, v i) / n) * ((∑ i, d i^2) / n)
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg n)

theorem repeatedLabelFraction_nonneg (T : ℝ) : 0 ≤ repeatedLabelFraction T := by
  classical
  unfold repeatedLabelFraction
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

/-- A small set of repeated labels cannot carry a positive normalized tie mass
under the published second microscopic row moment. -/
theorem eventually_excess_sq_le_repeatedFraction (hr : FujiiMicroscopicRowMoments) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) ^ 2 ≤
        repeatedLabelFraction T * C := by
  classical
  obtain ⟨C,hC,hrows⟩ := hr 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hrows] with T hc
  apply (excess_sq_le_repeatedFraction_mul_tieMoment T).trans
  apply mul_le_mul_of_nonneg_left _ (repeatedLabelFraction_nonneg T)
  rw [div_eq_inv_mul, Finset.mul_sum]
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (tiedNeighbors_le_rowMass T i) 2) (by positivity)

/-- A uniform quantitative repeated-label bound implies the density equivalence. -/
theorem collision_density_iff_repeatedLabelFraction_of_bound
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) ^ 2 ≤
        repeatedLabelFraction T * C) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ Tendsto repeatedLabelFraction atTop (𝓝 0) := by
  constructor
  · intro h
    apply squeeze_zero_norm' _ h
    filter_upwards with T
    simpa [Real.norm_eq_abs,abs_of_nonneg (repeatedLabelFraction_nonneg T)] using
      repeatedLabelFraction_le_excess T
  · intro h
    obtain ⟨C,_,hb⟩ := hbound
    have hz := (Real.continuous_sqrt.tendsto 0).comp
      (show Tendsto (fun T => repeatedLabelFraction T * C) atTop (𝓝 0) by
        simpa using h.mul_const C)
    apply squeeze_zero_norm' _ (by simpa [Function.comp_def] using hz)
    filter_upwards [hb] with T ht
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ht

/-- Under the published row moments, ES1 is equivalent to a density-zero
fraction of repeated labels. -/
theorem collision_density_iff_repeatedLabelFraction (hr : FujiiMicroscopicRowMoments) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ Tendsto repeatedLabelFraction atTop (𝓝 0) :=
  collision_density_iff_repeatedLabelFraction_of_bound (eventually_excess_sq_le_repeatedFraction hr)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_excess_linear_of_selberg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_excess_linear_of_selberg

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_ties_outside_strip_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_ties_outside_strip_le

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_density_iff_central_strip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_iff_central_strip

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_density_iff_repeatedLabelFraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_iff_repeatedLabelFraction

end RiemannResearch.Analysis.PrimeCountingWindow
