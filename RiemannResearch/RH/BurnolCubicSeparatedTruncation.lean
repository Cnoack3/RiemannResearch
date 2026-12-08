import RiemannResearch.RH.BurnolCubicRowTruncation
import RiemannResearch.RH.BurnolCubicRowCorrelations
import RiemannResearch.RH.CanonicalMobiusErrorEnergy
import RiemannResearch.RH.BurnolCubicMellinObstruction

/-!
# Truncating the signed pairs of the cubic Möbius trial

The upper cutoff moment and the unconditional single-row Möbius estimate
control both mixed blocks in the signed Gram sum. The error is additive
and uniform in the separation width, even when the retained sum grows.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

/-- Signed contribution of ordered separated pairs in two specified row sets. -/
def separatedSumOn (N h : ℕ) (Y Z : Finset ℕ) : ℝ :=
  ∑ y ∈ Y, ∑ z ∈ Z, if y ≤ z + h ∧ z ≤ y + h then 0
    else inner ℝ (weightedResidual N y) (weightedResidual N z)

private theorem abs_separatedSumOn_le (N h : ℕ) (Y Z : Finset ℕ) :
    |separatedSumOn N h Y Z| ≤
      (∑ y ∈ Y, ‖weightedResidual N y‖) * ∑ z ∈ Z, ‖weightedResidual N z‖ := by
  unfold separatedSumOn
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  split
  · rw [abs_zero]
    positivity
  · exact abs_real_inner_le_norm _ _

private theorem sum_rows_split {N R : ℕ} (hl : N ≤ R) (hu : R ≤ N ^ 2) (f : ℕ → ℝ) :
    ∑ y ∈ rowCutoffs N, f y = (∑ y ∈ Finset.Ico N R, f y) + ∑ y ∈ upperRows N R, f y := by
  rw [rowCutoffs, upperRows, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    ← Finset.sum_Ico_consecutive (f := f) hl hu]
  abel

/-- The two discarded terms cover an upper second row with a lower first row,
and an upper first row with any second row. Each ordered pair appears once. -/
theorem separatedSum_row_partition {N R : ℕ} (hl : N ≤ R) (hu : R ≤ N ^ 2) (h : ℕ) :
    separatedSum N h =
      separatedSumOn N h (Finset.Ico N R) (Finset.Ico N R) +
      separatedSumOn N h (Finset.Ico N R) (upperRows N R) +
      separatedSumOn N h (upperRows N R) (rowCutoffs N) := by
  have left (Z : Finset ℕ) : separatedSumOn N h (rowCutoffs N) Z =
      separatedSumOn N h (Finset.Ico N R) Z + separatedSumOn N h (upperRows N R) Z :=
    sum_rows_split hl hu _
  have right (Y : Finset ℕ) : separatedSumOn N h Y (rowCutoffs N) =
      separatedSumOn N h Y (Finset.Ico N R) + separatedSumOn N h Y (upperRows N R) := by
    unfold separatedSumOn
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => sum_rows_split hl hu _)
  change separatedSumOn N h (rowCutoffs N) (rowCutoffs N) = _
  rw [left, right (Finset.Ico N R)]

private theorem norm_mass_bounds {N R : ℕ} (hN : 0 < N) (hl : N ≤ R) (hu : R ≤ N ^ 2)
    (hscale : N ^ 5 ≤ R ^ 3) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ y ∈ rowCutoffs N, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ a ^ 2 * y) :
    (∑ y ∈ rowCutoffs N, ‖weightedResidual N y‖) ≤ 2 * a * Real.sqrt N ∧
    Real.sqrt N * (∑ y ∈ upperRows N R, ‖weightedResidual N y‖) ≤ 4 * a := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (hN.trans_le hl)
  have hm {r : ℕ} (h₁ : N ≤ r) (h₂ : r ≤ N ^ 2) :=
    upperRows_sqrt_mul_sum_norm_le_moment hN h₁ h₂ ha
      (fun y hy => he y (mem_rowCutoffs_and_ge_of_mem_upperRows h₁ h₂ hy).1)
  have hnn := hl.trans hu
  constructor
  · have h := hm (le_refl N) hnn
    rw [upper_first_moment hN hnn] at h
    have hb : 2 * ((N : ℝ) * (N + 1)) / (N + 1) = 2 * N := by
      field_simp
    rw [hb] at h
    change (∑ y ∈ upperRows N N, ‖weightedResidual N y‖) ≤ _
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hn)).mp
    calc
      _ ≤ a * (2 * N) := h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) ha)
      _ = Real.sqrt N * (2 * a * Real.sqrt N) := by
        rw [show Real.sqrt (N : ℝ) * (2 * a * Real.sqrt N) = 2 * a * (Real.sqrt N) ^ 2 by ring,
          Real.sq_sqrt hn.le]
        ring
  · have h := hm hl hu
    rw [upper_first_moment (hN.trans_le hl) hu] at h
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hnum : 2 * ((N : ℝ) * (N + 1)) ≤ 4 * (N : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr h1)]
    have hmoment : 2 * ((N : ℝ) * (N + 1)) / (R + 1) ≤ 4 * (N : ℝ) ^ 2 / R := by
      calc
        _ ≤ 2 * ((N : ℝ) * (N + 1)) / R :=
          div_le_div_of_nonneg_left (by positivity) hr (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right hnum hr.le
    have hbound := h.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by positivity)).trans hmoment) ha)
    have hscale' : (N : ℝ) ^ 5 ≤ (R : ℝ) ^ 3 := by exact_mod_cast hscale
    have hs : Real.sqrt N * (N : ℝ) ^ 2 ≤ (R : ℝ) * Real.sqrt R := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hr.le]
      nlinarith only [hscale']
    let U := ∑ y ∈ upperRows N R, ‖weightedResidual N y‖
    have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
    change Real.sqrt R * U ≤ _ at hbound
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
    calc
      (N : ℝ) ^ 2 * (Real.sqrt N * U) = (Real.sqrt N * (N : ℝ) ^ 2) * U := by ring
      _ ≤ ((R : ℝ) * Real.sqrt R) * U := mul_le_mul_of_nonneg_right hs hU
      _ = (Real.sqrt R * U) * R := by ring
      _ ≤ (a * (4 * (N : ℝ) ^ 2 / R)) * R := mul_le_mul_of_nonneg_right hbound hr.le
      _ = (N : ℝ) ^ 2 * (4 * a) := by field_simp

/-- A uniform row envelope bounds the additive error at every separation width. -/
theorem abs_separatedSum_sub_lower_le {N R : ℕ} (hN : 0 < N) (hl : N ≤ R) (hu : R ≤ N ^ 2)
    (hscale : N ^ 5 ≤ R ^ 3) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ y ∈ rowCutoffs N, ‖hilbertOne - canonicalMobiusHilbert y‖ ^ 2 ≤ a ^ 2 * y) (h : ℕ) :
    |separatedSum N h - separatedSumOn N h (Finset.Ico N R) (Finset.Ico N R)| ≤ 16 * a ^ 2 := by
  let F := ∑ y ∈ rowCutoffs N, ‖weightedResidual N y‖
  let L := ∑ y ∈ Finset.Ico N R, ‖weightedResidual N y‖
  let U := ∑ y ∈ upperRows N R, ‖weightedResidual N y‖
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have heq : F = L + U := sum_rows_split hl hu _
  have hLF : L ≤ F := by linarith only [heq,hU]
  obtain ⟨hF,hupper⟩ := norm_mass_bounds hN hl hu hscale ha he
  have hprod : F * U ≤ 8 * a ^ 2 := calc
    _ ≤ (2 * a * Real.sqrt N) * U := mul_le_mul_of_nonneg_right hF hU
    _ = (2 * a) * (Real.sqrt N * U) := by ring
    _ ≤ (2 * a) * (4 * a) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by ring
  rw [separatedSum_row_partition hl hu h,
    show ∀ x y z : ℝ, x + y + z - x = y + z by intros; ring]
  apply (abs_add_le _ _).trans
  have hpair := add_le_add
    (abs_separatedSumOn_le N h (Finset.Ico N R) (upperRows N R))
    (abs_separatedSumOn_le N h (upperRows N R) (rowCutoffs N))
  change _ ≤ L * U + U * F at hpair
  linarith only [hpair, mul_le_mul_of_nonneg_right hLF hU, hprod, mul_comm U F]

theorem eventually_separatedSum_truncation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, N ≤ R → R ≤ N ^ 2 → N ^ 5 ≤ R ^ 3 → ∀ h : ℕ,
      |separatedSum N h - separatedSumOn N h (Finset.Ico N R) (Finset.Ico N R)| < ε := by
  let a := Real.sqrt ε / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : 16 * a ^ 2 < ε := by
    dsimp [a]
    nlinarith only [Real.sq_sqrt hε.le, hε]
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp canonicalMobiusHilbert_error_sublinear
    (a ^ 2) (sq_pos_of_pos ha)
  filter_upwards [eventually_ge_atTop (max 1 n)] with N hN
  have hN1 : 0 < N := (le_max_left 1 n).trans hN
  intro R hl hu hscale h
  refine lt_of_le_of_lt (abs_separatedSum_sub_lower_le hN1 hl hu hscale ha.le ?_ h) haε
  intro y hy
  have hNy := (mem_rowCutoffs_and_ge_of_mem_upperRows (le_refl N) (hl.trans hu) hy).2
  have hyr : 0 < (y : ℝ) := Nat.cast_pos.mpr (hN1.trans_le hNy)
  have hrow := hn y (((le_max_right 1 n).trans hN).trans hNy)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hyr.le)] at hrow
  exact ((div_lt_iff₀ hyr).mp hrow).le

private theorem square_qualifies (N : ℕ) : N ≤ N ^ 2 ∧ N ^ 5 ≤ (N ^ 2) ^ 3 := by
  cases N with
  | zero => decide
  | succ n =>
    rw [← pow_mul]
    refine ⟨?_, Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)⟩
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 2 by decide)

/-- Least cutoff at which the row moment controls all discarded pairs. -/
def separatedRowCutoff (N : ℕ) : ℕ :=
  Nat.find (show ∃ R : ℕ, N ≤ R ∧ N ^ 5 ≤ R ^ 3 from ⟨N ^ 2, square_qualifies N⟩)

theorem separatedRowCutoff_spec (N : ℕ) :
    N ≤ separatedRowCutoff N ∧ separatedRowCutoff N ≤ N ^ 2 ∧
      N ^ 5 ≤ (separatedRowCutoff N) ^ 3 := by
  let hw : ∃ R : ℕ, N ≤ R ∧ N ^ 5 ≤ R ^ 3 := ⟨N ^ 2, square_qualifies N⟩
  have hs := Nat.find_spec hw
  exact ⟨hs.1, Nat.find_min' hw (square_qualifies N), hs.2⟩

/-- Actual signed sum with both row cutoffs strictly below the moment cutoff. -/
def retainedSeparatedSum (N : ℕ) : ℝ :=
  let I := Finset.Ico N (separatedRowCutoff N)
  separatedSumOn N (bandWidth N) I I

theorem interior_sub_retainedSeparated_tendsto_zero :
    Tendsto (fun N => interior N - retainedSeparatedSum N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => separatedSum N (bandWidth N) - retainedSeparatedSum N)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_separatedSum_truncation hε] with N hN
    obtain ⟨hl, hu, hs⟩ := separatedRowCutoff_spec N
    simpa only [Real.dist_eq, sub_zero, retainedSeparatedSum] using hN _ hl hu hs (bandWidth N)
  have hab := interior_sub_separated_tendsto_zero.add ht
  rw [zero_add] at hab
  exact hab.congr' (Filter.Eventually.of_forall fun N => by dsimp only; ring)

theorem exists_interior_subsequence_iff_cofinal_retained_upper :
    (∃ ν : ℕ → ℕ, Tendsto ν atTop atTop ∧
      Tendsto (fun k => interior (ν k)) atTop (𝓝 0)) ↔
      ∀ k : ℕ, ∃ N ≥ k, retainedSeparatedSum N ≤ 1 / ((k : ℝ) + 1) :=
  exists_interior_subsequence_iff_cofinal_upper_of_approx
    interior_sub_retainedSeparated_tendsto_zero

/-- Even a fixed one-sided bound on arbitrarily late retained sums excludes
every zero to the right of the critical line. -/
theorem riemannHypothesis_of_frequently_bounded_retained {B : ℝ}
    (hb : ∃ᶠ N : ℕ in atTop, retainedSeparatedSum N ≤ B) : RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mpr
  intro s hs hright hz
  have hs1 : s ≠ 1 := by intro e; norm_num [e] at hright
  have hi := (interior_atTop_of_right_zero hs hs1 hz).eventually (eventually_gt_atTop (B + 1))
  have hd := interior_sub_retainedSeparated_tendsto_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hbounded, hlarge, hsmall⟩ := (hb.and_eventually (hi.and hd)).exists
  change B + 1 < interior N at hlarge
  change interior N - retainedSeparatedSum N < 1 at hsmall
  linarith only [hbounded, hlarge, hsmall]

#print axioms riemannHypothesis_of_frequently_bounded_retained
#print axioms eventually_separatedSum_truncation
#print axioms exists_interior_subsequence_iff_cofinal_retained_upper

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
