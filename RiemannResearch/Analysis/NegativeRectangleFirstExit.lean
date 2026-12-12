import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.PrimeContourCells
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First exit from a strip via a single signed rectangle

Use the actual rectangle at negative frequency with its right Euler edge
truncated at 4. At the first height outside a proposed strip, the growing
residues at that height have identical phase, even in the presence of ties.
All earlier residues have strictly smaller exponential order than the
witness. The same obstruction holds throughout an open interval of regular
upper endpoints. There is no need to find that interval or to assume any
spacing estimate when stating the test.

The contour conventions and the exact omitted tail are those of
`FiniteMarkedPrimePrefix`. The test retains both horizontal edges and the
left vertical edge. It does not give an unconditional bound on their sum.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ZeroOrdinate PrimeContourCells MontgomeryFormFactor

/-- The height and the index can both depend on the interval, slope and lower
index. In particular there is no common subsequence or regularity assumption. -/
def NegativeRectangleUpper (u : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a < b → ∀ c : ℝ, θ < c → ∀ N : ℕ,
    ∃ n ≥ N, ∃ t ∈ Ioo a b, ‖truncatedPrimeRectangle 4 1 t (-(u n))‖ ≤ Real.exp (u n * c)

/-- Exact signed projection at a negative frequency, without reflection or
a subtraction of the ordinary ordinate count. -/
theorem negative_landau_projection (T u v : ℝ) :
    (phase (-u) (-v) * landauSum T (-u)).re =
      ∑ z ∈ cutoff T, (zeroMult z : ℝ) * Real.exp (u * (1 / 2 - z.re)) *
        Real.cos (-u * (z.im - v)) := by
  let w : ℂ → ℝ := fun z => (zeroMult z : ℝ) * Real.exp (u * (1 / 2 - z.re))
  have he : landauSum T (-u) = ∑ z ∈ cutoff T, (w z : ℂ) * phase (-u) z.im := by
    unfold landauSum sum
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    rw [exp_centered_eq, show -u * (z.re - 1 / 2) = u * (1 / 2 - z.re) by ring]
    dsimp [w]
    push_cast
    ring
  rw [he]
  exact project_weighted_sum _ w v (-u)

/-- One residue at the first crossing of the left boundary is enough.
The count in the error term can include the entire final fiber. -/
theorem first_exit_landau_floor {ρ : ℂ} (hρ : ρ ∈ cutoff ρ.im) {θ u : ℝ}
    (hearly : ∀ z ∈ cutoff ρ.im, z.im < ρ.im → 1 / 2 - z.re ≤ θ) (hu : 0 ≤ u) :
    Real.exp (u * (1 / 2 - ρ.re)) ≤
      ‖landauSum ρ.im (-u)‖ + (Ncount 0 ρ.im : ℝ) * Real.exp (u * θ) := by
  classical
  let w : ℂ → ℝ := fun z => (zeroMult z : ℝ) * Real.exp (u * (1 / 2 - z.re))
  let f : ℂ → ℝ := fun z => w z * Real.cos (-u * (z.im - ρ.im)) +
    (zeroMult z : ℝ) * Real.exp (u * θ)
  have hpos (z : ℂ) : 0 ≤ w z := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hf : ∀ z ∈ cutoff ρ.im, 0 ≤ f z := by
    intro z hz
    dsimp only [f]
    rcases (mem_cutoff.mp hz).2.2.eq_or_lt with he | hl
    · rw [he, sub_self, mul_zero, Real.cos_zero, mul_one]
      exact add_nonneg (hpos z) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    · have hw : w z ≤ (zeroMult z : ℝ) * Real.exp (u * θ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hearly z hz hl) hu)) (Nat.cast_nonneg _)
      linarith only [hw, mul_le_mul_of_nonneg_left
        (Real.neg_one_le_cos (-u * (z.im - ρ.im))) (hpos z)]
  have hm : (1 : ℝ) ≤ zeroMult ρ := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  have hs : (∑ z ∈ cutoff ρ.im, f z) =
      (phase (-u) (-ρ.im) * landauSum ρ.im (-u)).re +
        (Ncount 0 ρ.im : ℝ) * Real.exp (u * θ) := by
    simp only [f, w, Finset.sum_add_distrib, negative_landau_projection,
      count_eq_sum, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ w ρ := le_mul_of_one_le_left (Real.exp_pos _).le hm
    _ ≤ f ρ := by
      dsimp only [f]
      rw [sub_self, mul_zero, Real.cos_zero, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ ≤ ∑ z ∈ cutoff ρ.im, f z := Finset.single_le_sum hf hρ
    _ ≤ _ := by
      rw [hs]
      refine add_le_add ?_ le_rfl
      simpa only [norm_mul, phase_norm, one_mul] using
        (le_abs_self _).trans (Complex.abs_re_le_norm (phase (-u) (-ρ.im) * landauSum ρ.im (-u)))

private theorem negative_landau_upper {T θ u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ z ∈ cutoff T, 1 / 2 - z.re ≤ θ) :
    ‖landauSum T (-u)‖ ≤ (Ncount 0 T : ℝ) * Real.exp (u * θ) := by
  unfold landauSum
  apply (ActualZeroOrdinate.norm_sum_le _ _).trans
  calc
    _ ≤ realSum T (fun _ => 1 * Real.exp (u * θ)) := by
      apply realSum_mono
      intro z hz
      rw [exp_centered_eq, norm_mul, phase_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), show -u * (z.re - 1 / 2) = u * (1 / 2 - z.re) by ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hs z hz) hu)) zero_le_one
    _ = _ := by rw [realSum_mul_const T (fun _ => 1), realSum_one]

private theorem rectangle_comparison {t u : ℝ} (ht : 1 ≤ t)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) (hu : 0 ≤ u) :
    ‖landauSum t (-u) - truncatedPrimeRectangle 4 1 t (-u)‖ ≤ markedPrefixRadius 2 := by
  have hb : cutoff 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzero, hp, hle⟩ := mem_cutoff.mp hz
    exact (not_lt_of_ge hle) (one_lt_im_of_positive_zero hzero hp)
  have hu' : -u ≤ Real.log (2 : ℕ) :=
    (neg_nonpos.mpr hu).trans (Real.log_nonneg (by norm_num))
  have h := norm_markedPrimePrefix_sub_finite (q := 2) le_rfl hu' zero_lt_one hb t
  rw [markedPrimePrefix_eq_landauSum zero_lt_one hb,
    finiteMarkedPrimePrefix_eq_rectangle (q := 2) le_rfl le_rfl hu' zero_lt_one hb ht hreg] at h
  exact h

private theorem split_norm (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x - y) y

private theorem exponential_margin {u c d M : ℝ} (hcd : c < d) (hu : M / (d - c) ≤ u) :
    M * Real.exp (u * c) < Real.exp (u * d) := by
  have hx : M < Real.exp (u * (d - c)) := by
    linarith only [(div_le_iff₀ (sub_pos.mpr hcd)).mp hu, Real.add_one_le_exp (u * (d - c))]
  calc
    _ < Real.exp (u * (d - c)) * Real.exp (u * c) := mul_lt_mul_of_pos_right hx (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Failure of the strip bound gives an entire open interval of endpoints
where every sufficiently large frequency breaks the proposed estimate. -/
theorem negative_rectangle_first_exit {T θ : ℝ} (hθ : 0 ≤ θ)
    {z : ℂ} (hz : z ∈ cutoff T) (hbad : θ < 1 / 2 - z.re) :
    ∃ a b c U : ℝ, 1 < a ∧ a < b ∧ θ < c ∧ ∀ u ≥ U, ∀ t ∈ Ioo a b,
      Real.exp (u * c) < ‖truncatedPrimeRectangle 4 1 t (-u)‖ := by
  classical
  let s := (cutoff T).filter (fun w => θ < 1 / 2 - w.re)
  have hs : s.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hbad⟩⟩
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image s Complex.im hs
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hρ
  obtain ⟨hzero, hp, hle⟩ := mem_cutoff.mp hm
  have hr : ρ ∈ cutoff ρ.im := mem_cutoff.mpr ⟨hzero, hp, le_rfl⟩
  have hearly : ∀ w ∈ cutoff ρ.im, w.im < ρ.im → 1 / 2 - w.re ≤ θ := by
    intro w hw hlt
    apply le_of_not_gt
    intro hwbad
    exact (not_lt_of_ge (hmin w (Finset.mem_filter.mpr
      ⟨ActualZeroCoshMass.cutoff_subset_of_le hle hw, hwbad⟩))) hlt
  have h1 := one_lt_im_of_positive_zero hzero hp
  obtain ⟨b, hb, hgap⟩ := exists_right_gap ρ.im
  obtain ⟨c, hc, hcd⟩ := exists_between hd
  let M := 1 + markedPrefixRadius 2 + (Ncount 0 ρ.im : ℝ)
  refine ⟨ρ.im, b, c, max 0 (M / (1 / 2 - ρ.re - c)), h1, hb, hc, ?_⟩
  intro u hu t ht
  obtain ⟨hu0, huM⟩ := max_le_iff.mp hu
  obtain ⟨hcut, hreg⟩ := hgap t ht
  have hgt := h1.trans ht.1
  have hcomp := rectangle_comparison hgt.le (hreg (zero_lt_one.trans hgt)) hu0
  have he : landauSum t (-u) = landauSum ρ.im (-u) := by
    simp only [landauSum, sum, hcut]
  rw [he] at hcomp
  have hnorm := split_norm (landauSum ρ.im (-u)) (truncatedPrimeRectangle 4 1 t (-u))
  have hlow := first_exit_landau_floor hr hearly hu0
  have hcount := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.le hu0))
    (Nat.cast_nonneg (Ncount 0 ρ.im) : 0 ≤ (Ncount 0 ρ.im : ℝ))
  have hrad := le_mul_of_one_le_right (markedPrefixRadius_nonneg (q := 2) le_rfl)
    (Real.one_le_exp (mul_nonneg hu0 (hθ.trans hc.le)))
  have hhigh := exponential_margin hcd huM
  dsimp only [M] at hhigh
  linarith only [hcomp, hnorm, hlow, hcount, hrad, hhigh]

/-- Exact support theorem at every nonnegative slope, for any one prescribed
frequency schedule tending to infinity. -/
theorem negativeRectangleUpper_iff_strip {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    NegativeRectangleUpper u θ ↔ ∀ T : ℝ, ∀ z ∈ cutoff T, |z.re - 1 / 2| ≤ θ := by
  constructor
  · intro h
    have hleft (T : ℝ) (z : ℂ) (hz : z ∈ cutoff T) : 1 / 2 - z.re ≤ θ := by
      apply le_of_not_gt
      intro hbad
      obtain ⟨a,b,c,U,ha,hb,hc,hfail⟩ := negative_rectangle_first_exit hθ hz hbad
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (eventually_ge_atTop U))
      obtain ⟨n,hn,t,ht,hs⟩ := h a b ha.le hb c hc N
      exact (not_lt_of_ge hs) (hfail (u n) (hN n hn) t ht)
    intro T z hz
    have hl := hleft T z hz
    have hr := hleft T _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h a b ha hab c hc N
    obtain ⟨d, hd, hgap⟩ := exists_right_gap a
    obtain ⟨t, hat, ht⟩ := exists_between (lt_min_iff.mpr ⟨hab, hd⟩)
    have htb := ht.trans_le (min_le_left _ _)
    have htd := ht.trans_le (min_le_right _ _)
    have h1 := ha.trans hat.le
    have hreg := (hgap t ⟨hat, htd⟩).2 (zero_lt_one.trans_le h1)
    let M := (Ncount 0 t : ℝ) + markedPrefixRadius 2
    obtain ⟨n,hn,hu0,huM⟩ := ((eventually_ge_atTop N).and
      ((hu.eventually (eventually_ge_atTop 0)).and
        (hu.eventually (eventually_ge_atTop (M / (c - θ)))))).exists
    refine ⟨n,hn,t,⟨hat,htb⟩,?_⟩
    have hcomp := rectangle_comparison h1 hreg hu0
    rw [norm_sub_rev] at hcomp
    have hnorm := split_norm (truncatedPrimeRectangle 4 1 t (-(u n))) (landauSum t (-(u n)))
    have hupper := negative_landau_upper (T := t) (θ := θ) hu0 (fun z hz => by
      linarith only [(abs_le.mp (h t z hz)).1])
    have hrad := le_mul_of_one_le_right (markedPrefixRadius_nonneg (q := 2) le_rfl)
      (Real.one_le_exp (mul_nonneg hu0 hθ))
    have hhigh := exponential_margin hc huM
    dsimp only [M] at hhigh
    linarith only [hcomp, hnorm, hupper, hrad, hhigh]

theorem negativeRectangleUpper_iff_RH {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    NegativeRectangleUpper u 0 ↔ RiemannHypothesis := by
  rw [negativeRectangleUpper_iff_strip hu le_rfl]
  have hrh := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hrh.mp
    intro T z hz
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h T z hz) (abs_nonneg _)))
  · intro h T z hz
    rw [hrh.mpr h T z hz, sub_self, abs_zero]

#print axioms negativeRectangleUpper_iff_strip
#print axioms negativeRectangleUpper_iff_RH

end RiemannResearch.Analysis.PrimeCountingWindow
