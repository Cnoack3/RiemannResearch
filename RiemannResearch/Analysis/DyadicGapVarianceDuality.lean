import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.DyadicPrimeGapEdgeDecomposition

/-! # Sliding-window variance and the dyadic factorial gap measure

Reflection of the uniform starting height preserves the interval endpoint convention
for the actual zero count. Exact clipping keeps zeros just above the dyadic block.
For the block itself, the right slope of the unfolded triangle gives the closed
symmetric gap count, including ties between different occurrence labels. The
unconditional mesoscopic variance asymptotic of Fujii is used only as an explicit
external input to the limit transfer. See Rodgers, arXiv:1205.0303, Theorem 1.1, and
Maples and Rodgers, arXiv:1404.3080. -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate OrdinateWindowVariance DyadicPrimeGapZeroMode

/-- Occurrences through the greatest possible upper endpoint of the forward window. -/
def labels (T h : ℝ) := Finset.range (Ncount 0 (2 * T + h))

/-- Reflected coordinates convert the half-open forward count exactly to window pulses. -/
def coord (T h : ℝ) (i : ℕ) := 2 * T + h - cutoffOrdinate (2 * T + h) i

/-- The start is `2 * T - v`. Lebesgue measure on `(0,T]` is extended by zero. -/
def count (T h : ℝ) : ℝ → ℝ :=
  (Ioc 0 T).indicator (fun v => (Ncount (2 * T - v) (2 * T - v + h) : ℝ))

theorem prefix_sum {C b : ℝ} (hb : b ≤ C) :
    (∑ i ∈ Finset.range (Ncount 0 C),
      if cutoffOrdinate C i ≤ b then (1 : ℝ) else 0) = (Ncount 0 b : ℝ) := by
  rw [← Finset.sum_filter]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, min_eq_right hb] using
    congrArg ((↑) : ℕ → ℝ) (cutoffPrefixCount_eq C b)

theorem reflected_pulse {A U h y v : ℝ} (hv : v ∈ Ioc 0 U) (hh : 0 ≤ h) :
    windowPulse U h (A + h - y) v =
      (if y ≤ A - v + h then (1 : ℝ) else 0) - (if y ≤ A - v then (1 : ℝ) else 0) := by
  have hl : A + h - y - h < v ↔ A - v < y := by constructor <;> intro H <;> linarith
  have hu : v ≤ A + h - y ↔ y ≤ A - v + h := by constructor <;> intro H <;> linarith
  simp only [windowPulse, pulse, Set.indicator, mem_Ioc, max_lt_iff, le_min_iff,
    hv.1, hv.2, true_and, hl, hu]
  by_cases hy : y ≤ A - v
  · have hy' : y ≤ A - v + h := by linarith
    simp [hy, hy', not_lt.mpr hy]
  · simp [hy, lt_of_not_ge hy]

/-- Pointwise identity for the actual zeta count, including starts or ends at zeros. -/
theorem count_eq_window {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (v : ℝ) :
    count T h v = windowCount (labels T h) (coord T h) T h v := by
  classical
  by_cases hv : v ∈ Ioc 0 T
  · obtain ⟨hp, hle⟩ := hv
    have hw (i : ℕ) := reflected_pulse (A := 2 * T) (y := cutoffOrdinate (2 * T + h) i)
      (show v ∈ Ioc 0 T from ⟨hp, hle⟩) hh
    rw [count, Set.indicator_of_mem (show v ∈ Ioc 0 T from ⟨hp, hle⟩),
      windowCount]
    simp_rw [coord, hw]
    rw [Finset.sum_sub_distrib, labels, prefix_sum (by linarith : 2 * T - v + h ≤ 2 * T + h),
      prefix_sum (by linarith : 2 * T - v ≤ 2 * T + h)]
    have ha := congrArg ((↑) : ℕ → ℝ)
      (Ncount_add (a := 0) (b := 2 * T - v) (c := 2 * T - v + h)
        (by linarith only [hT, hle]) (by linarith only [hh]))
    push_cast at ha
    linarith
  · rw [count, Set.indicator_of_notMem hv, windowCount]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro hi
    apply hv
    exact ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans (min_le_left _ _)⟩

def mean (T h : ℝ) := (∫ v : ℝ, count T h v) / T

/-- Exact variance with the observed mean, using the reflected uniform parameter. -/
def variance (T h : ℝ) :=
  (∫ v : ℝ, (count T h v - mean T h * pulse 0 T v) ^ 2) / T

/-- Length of the common set of allowed starts for two reflected coordinates. -/
def overlap (T h x y : ℝ) :=
  max (min (min T x) (min T y) - max (max 0 (x - h)) (max 0 (y - h))) 0

/-- The clipped overlap per unit starting-height length, over distinct occurrence labels. -/
def clippedPairs (T h : ℝ) :=
  (∑ i ∈ labels T h, ∑ j ∈ (labels T h).erase i, overlap T h (coord T h i) (coord T h j)) / T

/-- Exact dyadic variance expressed using the clipped off-diagonal pairs and the true mean. -/
theorem variance_eq_clippedPairs {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h) :
    variance T h = clippedPairs T h + mean T h - (mean T h) ^ 2 := by
  classical
  let s := labels T h
  let x := coord T h
  have hm : (∫ v : ℝ, windowCount s x T h v) = T * mean T h := by
    unfold mean
    simp_rw [count_eq_window hT.le hh]
    field_simp [hT.ne']
    rfl
  have hc : (∫ v : ℝ, windowCount s x T h v ^ 2) =
      (∑ i ∈ s, ∑ j ∈ s.erase i, overlap T h (x i) (x j)) +
        (∫ v : ℝ, windowCount s x T h v) := by
    rw [integral_windowCount_sq, integral_windowCount, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [overlap, min_self, max_self] using
      (Finset.sum_erase_add s (fun j => overlap T h (x i) (x j)) hi).symm
  unfold variance
  simp_rw [count_eq_window hT.le hh]
  change (∫ v : ℝ, centeredCount s x T h (mean T h) v ^ 2) / T = _
  rw [integral_centeredCount_sq, hc, hm, max_eq_left hT.le]
  change _ = (∑ i ∈ s, ∑ j ∈ s.erase i, overlap T h (x i) (x j)) / T + _ - _
  field_simp [hT.ne']
  ring

/-- Any mesoscopic variance theorem for these actual counts transfers to the centered
ordered overlap. No fixed - width estimate is supplied by this implication. -/
theorem fujii_transfer (T h d : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 < T n) (hh : ∀ᶠ n in atTop, 0 ≤ h n)
    (hf : Tendsto (fun n => variance (T n) (h n) / Real.log (d n)) atTop
      (𝓝 (1 / Real.pi ^ 2))) :
    Tendsto (fun n => (clippedPairs (T n) (h n) + mean (T n) (h n) -
      (mean (T n) (h n)) ^ 2) / Real.log (d n)) atTop (𝓝 (1 / Real.pi ^ 2)) := by
  apply hf.congr'
  filter_upwards [ht, hh] with n hn hn'
  rw [variance_eq_clippedPairs hn hn']

/-- Positive part of the gap triangle. The second input is the unsigned gap. -/
def tent (r d : ℝ) := max (r - d) 0

private theorem eventual_tent (r d : ℝ) :
    ∀ᶠ t in 𝓝[>] r, tent t d = tent r d + (t - r) * (if d ≤ r then (1 : ℝ) else 0) := by
  by_cases hd : d ≤ r
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htr : r < t := ht
    simp only [tent, if_pos hd, mul_one, max_eq_left (sub_nonneg.mpr hd),
      max_eq_left (sub_nonneg.mpr (hd.trans htr.le))]
    ring
  · filter_upwards [(eventually_lt_nhds (lt_of_not_ge hd)).filter_mono nhdsWithin_le_nhds]
      with t ht
    simp [tent, hd, max_eq_right (sub_nonpos.mpr ht.le),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hd))]

/-- Exact triangle transform of the actual dyadic factorial gap measure. -/
def triangle (T r : ℝ) :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, tent r
    |scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)|) / ((ranks T).card : ℝ)

/-- Count only occurrences in the dyadic block, allowing all starts whose forward
interval can meet the block. The reflected parameter runs from zero to `T + h`. -/
def blockCount (T h : ℝ) :=
  windowCount (ranks T) (fun i => 2 * T + h - cutoffOrdinate (2 * T) i) (T + h) h

/-- The unfolded dyadic triangle is exactly the integral of the second factorial
count of the block over all possible starts. The extra strip of starting heights
is present explicitly. -/
theorem triangle_eq_block_factorial {T h : ℝ} (ht : 2 * Real.pi < T) (hh : 0 ≤ h) :
    triangle T (scale T * h) =
      scale T * (∫ v : ℝ, (blockCount T h v ^ 2 - blockCount T h v)) /
        ((ranks T).card : ℝ) := by
  classical
  let s := ranks T
  let x := fun i => 2 * T + h - cutoffOrdinate (2 * T) i
  have ht0 : 0 ≤ T := by linarith [Real.pi_gt_three]
  have hx : ∀ i ∈ s, h ≤ x i ∧ x i ≤ T + h := by
    intro i hi
    dsimp [x]
    have hlo := ((mem_ranks_iff ht0).mp hi).2
    have hhi := cutoffOrdinate_le (2 * T) i
    constructor <;> linarith
  have hm : (∫ v : ℝ, (blockCount T h v ^ 2 - blockCount T h v)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, max (h - |x i - x j|) 0 := by
    change (∫ v : ℝ, (windowCount s x (T + h) h v ^ 2 - windowCount s x (T + h) h v)) = _
    rw [integral_sub (windowCount_sq_integrable s x (T + h) h)
        (windowCount_integrable s x (T + h) h),
      integral_windowCount_sq_of_supported _ _ _ _ hx,
      integral_windowCount_of_supported _ _ _ _ hh hx]
    apply sub_eq_iff_eq_add.mpr
    rw [show (s.card : ℝ) * h = ∑ _i ∈ s, h by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [sub_self, abs_zero, sub_zero, max_eq_left hh] using
      (Finset.sum_erase_add s (fun j => max (h - |x i - x j|) 0) hi).symm
  rw [hm, triangle, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : x i - x j = cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i := by
    dsimp [x]
    ring
  rw [tent, he, abs_mul, abs_of_pos (scale_pos ht), ← mul_sub,
    mul_max_of_nonneg _ _ (scale_pos ht).le, mul_zero]

private theorem block_prefix {T y : ℝ} (hl : T ≤ y) (hr : y ≤ 2 * T) :
    (∑ i ∈ ranks T, if cutoffOrdinate (2 * T) i ≤ y then (1 : ℝ) else 0) =
      (Ncount 0 y : ℝ) - (Ncount 0 T : ℝ) := by
  classical
  have h₁ : Ncount 0 T ≤ Ncount 0 y := Ncount_mono le_rfl hl
  have h₂ : Ncount 0 y ≤ Ncount 0 (2 * T) := Ncount_mono le_rfl hr
  have hs : (ranks T).filter (fun i => cutoffOrdinate (2 * T) i ≤ y) =
      Finset.Ico (Ncount 0 T) (Ncount 0 y) := by
    ext i
    simp only [Finset.mem_filter, ranks, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi, hi'⟩, hy⟩
      exact ⟨hi, by simpa only [min_eq_right hr] using
        (cutoffOrdinate_le_iff_lt_Ncount (b := y) hi').mp hy⟩
    · rintro ⟨hi, hy⟩
      have hi' := hy.trans_le h₂
      exact ⟨⟨hi, hi'⟩, (cutoffOrdinate_le_iff_lt_Ncount (b := y) hi').mpr
        (by rwa [min_eq_right hr])⟩
  rw [← Finset.sum_filter, hs]
  simp [Nat.cast_sub h₁]

private theorem block_eq_count_interior {T h v : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (hv : v ∈ Ioc 0 T) (hv' : h ≤ v) : blockCount T h v = count T h v := by
  have hh' : v ∈ Ioc 0 (T + h) := ⟨hv.1, by linarith [hv.2]⟩
  unfold blockCount windowCount
  simp_rw [reflected_pulse hh' hh]
  rw [Finset.sum_sub_distrib, block_prefix (by linarith [hv.2] : T ≤ 2 * T - v + h)
    (by linarith : 2 * T - v + h ≤ 2 * T),
    block_prefix (by linarith [hv.2] : T ≤ 2 * T - v) (by linarith [hv.1] : 2 * T - v ≤ 2 * T),
    count, Set.indicator_of_mem hv]
  have ha := congrArg ((↑) : ℕ → ℝ)
    (Ncount_add (a := 0) (b := 2 * T - v) (c := 2 * T - v + h) (by linarith [hv.2]) (by linarith))
  push_cast at ha
  linarith

/-- Only starts within one physical width of either dyadic endpoint can change
the comparison between the full count and the count restricted to the block. -/
theorem count_eq_block_off_ends {T h v : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (he : v ∉ Ioc 0 h ∪ Ioc T (T + h)) : count T h v = blockCount T h v := by
  by_cases hv : v ∈ Ioc 0 T
  · apply (block_eq_count_interior ht hh hv _).symm
    by_contra! hb
    exact he (Or.inl ⟨hv.1, hb.le⟩)
  · have hv' : v ∉ Ioc 0 (T + h) := by
      intro hm
      apply he
      exact Or.inr ⟨lt_of_not_ge (fun hle => hv ⟨hm.1, hle⟩), hm.2⟩
    rw [count, Set.indicator_of_notMem hv, blockCount, windowCount]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro hi
    exact hv' ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans (min_le_left _ _)⟩

/-- Signed endpoint contribution to the second factorial count per unit starting-height length. -/
def endpointTerm (T h : ℝ) :=
  (∫ v : ℝ, (Ioc 0 h ∪ Ioc T (T + h)).indicator
    (fun t => (count T h t ^ 2 - count T h t) -
      (blockCount T h t ^ 2 - blockCount T h t)) v) / T

private theorem clipped_eq_integral {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    clippedPairs T h = (∫ v : ℝ, (count T h v ^ 2 - count T h v)) / T := by
  simp_rw [count_eq_window ht.le hh]
  rw [integral_sub (windowCount_sq_integrable _ _ _ _) (windowCount_integrable _ _ _ _),
    integral_windowCount_sq, integral_windowCount]
  unfold clippedPairs
  congr 1
  apply eq_sub_iff_add_eq.mpr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [overlap, min_self, max_self] using
    Finset.sum_erase_add (labels T h) (fun j => overlap T h (coord T h i) (coord T h j)) hi

/-- The triangle of actual unfolded block gaps and the true dyadic count variance,
with the entire finite discrepancy confined to the two endpoint strips. -/
theorem variance_triangle_endpoints {T h : ℝ} (ht : 2 * Real.pi < T) (hh : 0 ≤ h) :
    triangle T (scale T * h) =
      scale T * T * (variance T h + (mean T h) ^ 2 - mean T h - endpointTerm T h) /
        ((ranks T).card : ℝ) := by
  have ht0 : 0 < T := by linarith [Real.pi_gt_three]
  let f := fun v => count T h v ^ 2 - count T h v
  let b := fun v => blockCount T h v ^ 2 - blockCount T h v
  have hf : Integrable f := by
    dsimp only [f]
    simp_rw [count_eq_window ht0.le hh]
    exact (windowCount_sq_integrable _ _ _ _).sub (windowCount_integrable _ _ _ _)
  have hb : Integrable b :=
    (windowCount_sq_integrable _ _ _ _).sub (windowCount_integrable _ _ _ _)
  have he : endpointTerm T h = ((∫ t, f t) - ∫ t, b t) / T := by
    rw [← integral_sub hf hb]
    unfold endpointTerm
    congr 1
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ Ioc 0 h ∪ Ioc T (T + h)
    · exact Set.indicator_of_mem hv _
    · rw [Set.indicator_of_notMem hv]
      simp only [f, b, count_eq_block_off_ends ht0.le hh hv, sub_self]
  rw [triangle_eq_block_factorial ht hh, variance_eq_clippedPairs ht0 hh,
    clipped_eq_integral ht0 hh, he]
  change scale T * (∫ t, b t) / _ = scale T * T *
    ((∫ t, f t) / T + _ - _ + _ - _ - (((∫ t, f t) - ∫ t, b t) / T)) / _
  congr 1
  field_simp [ht0.ne']
  ring

private theorem eventual_sum {ι : Type*} (s : Finset ι) (r : ℝ)
    (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (he : ∀ i ∈ s, ∀ᶠ t in 𝓝[>] r, f i t = a i + (t - r) * b i) :
    ∀ᶠ t in 𝓝[>] r, (∑ i ∈ s, f i t) = (∑ i ∈ s, a i) + (t - r) * ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    filter_upwards [he i (Finset.mem_insert_self _ _),
      ih (fun j hj => he j (Finset.mem_insert_of_mem hj))] with t hit hst
    simp only [Finset.sum_insert hi, hit, hst]
    ring

/-- For sufficiently small positive steps at each finite height, the secant slope
equals the closed symmetric gap count exactly. At zero this detects tied partners. -/
theorem triangle_right_increment (T r : ℝ) :
    ∀ᶠ t in 𝓝[>] r, triangle T t =
      triangle T r + (t - r) * actualIntervalMean T (-r) r := by
  let d := fun (i j : ℕ) => |scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)|
  have hi (i j : ℕ) : (if d i j ≤ r then (1 : ℝ) else 0) = weight T (-r) r i j := by
    simp only [d, abs_le, weight]
  have he (i j : ℕ) : ∀ᶠ t in 𝓝[>] r,
      tent t (d i j) = tent r (d i j) + (t - r) * weight T (-r) r i j := by
    simpa only [hi] using eventual_tent r (d i j)
  have each (i : ℕ) := eventual_sum ((ranks T).erase i) r
    (fun j t => tent t (d i j)) (fun j => tent r (d i j))
    (weight T (-r) r i) (fun j _ => he i j)
  have both := eventual_sum (ranks T) r
    (fun i t => ∑ j ∈ (ranks T).erase i, tent t (d i j))
    (fun i => ∑ j ∈ (ranks T).erase i, tent r (d i j))
    (fun i => ∑ j ∈ (ranks T).erase i, weight T (-r) r i j) (fun i _ => each i)
  filter_upwards [both] with t ht
  unfold triangle actualIntervalMean
  rw [← mul_div_assoc, ← add_div, ← ht]

/-- The same right slope reads the signed horizontal and smooth increments of the full
contour, with the self-label removed. -/
theorem triangle_contour_slope {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hne : (signedRanks T).Nonempty) :
    ∀ᶠ t in 𝓝[>] r, (triangle T t - triangle T r) / (t - r) =
      horizontalMean T (-r) r + smoothEdgeMean T (-r) r - selfWeight (-r) r := by
  rw [← actual_zeroMode_edge_split ht (by linarith : -r ≤ r) hne]
  filter_upwards [triangle_right_increment T r, self_mem_nhdsWithin] with t he htr
  have hpos : r < t := htr
  rw [he]
  field_simp [sub_ne_zero.mpr hpos.ne']
  ring

/-- At Euler cutoff two the omitted right-edge term must be subtracted from the
unrounded contour value to recover the actual slope. -/
theorem triangle_cutoff_two {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hne : (signedRanks T).Nonempty) :
    ∀ᶠ t in 𝓝[>] r, (triangle T t - triangle T r) / (t - r) =
      truncatedIntervalMean 2 T (-r) r - cutoffTwoTail T (-r) r := by
  rw [cutoffTwo_edge_split ht (by linarith : -r ≤ r) hne]
  filter_upwards [triangle_contour_slope ht hr hne] with t he
  linarith only [he]

/-- Layer-cake identity for the triangle, including equal-height labels. The
integration variable runs backwards from the outer radius to zero. -/
theorem triangle_eq_integrated_counts (T R : ℝ) :
    triangle T R = ∫ v : ℝ, (Ioc 0 R).indicator
      (fun z => actualIntervalMean T (-(R - z)) (R - z)) v := by
  classical
  let gap := fun (i j : ℕ) => scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)
  let P := fun (i j : ℕ) => pulse 0 (R - |gap i j|)
  have he (v : ℝ) : (Ioc 0 R).indicator (fun z => actualIntervalMean T (-(R - z)) (R - z)) v =
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, P i j v) / ((ranks T).card : ℝ) := by
    by_cases hv : v ∈ Ioc 0 R
    · rw [Set.indicator_of_mem hv, actualIntervalMean]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hiff : v ≤ R - |gap i j| ↔ -(R - v) ≤ gap i j ∧ gap i j ≤ R - v := by
        rw [← abs_le]
        constructor <;> intro H <;> linarith
      simp only [weight, P, pulse, Set.indicator, mem_Ioc, hv.1, true_and, hiff, gap]
    · rw [Set.indicator_of_notMem hv]
      have hz (i j : ℕ) : P i j v = 0 := by
        apply Set.indicator_of_notMem
        intro H
        exact hv ⟨H.1, H.2.trans (sub_le_self _ (abs_nonneg _))⟩
      simp only [hz, Finset.sum_const_zero, zero_div]
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    pulse_integrable 0 (R - |gap i j|)))]
  have hj (i : ℕ) : (∫ v, ∑ j ∈ (ranks T).erase i, P i j v) =
      ∑ j ∈ (ranks T).erase i, tent R |gap i j| := by
    rw [integral_finsetSum _ (fun j _ => pulse_integrable 0 (R - |gap i j|))]
    simp only [integral_pulse, sub_zero, tent]
  unfold triangle
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (hj i).symm

/-- Exact integral of the signed cutoff-two values, including the omitted Euler
tail at every radius. This is a single triangular average over all smaller radii. -/
theorem triangle_eq_integrated_contour {T : ℝ} (ht : 2 * Real.pi < T) (R : ℝ)
    (hne : (signedRanks T).Nonempty) :
    triangle T R = ∫ v : ℝ, (Ioc 0 R).indicator
      (fun z => truncatedIntervalMean 2 T (-(R - z)) (R - z) -
        cutoffTwoTail T (-(R - z)) (R - z)) v := by
  rw [triangle_eq_integrated_counts]
  apply integral_congr_ae
  filter_upwards with v
  by_cases H : v ∈ Ioc 0 R
  · simp only [Set.indicator_of_mem H]
    have hl : -(R - v) ≤ R - v := by linarith [H.2]
    rw [actual_zeroMode_edge_split ht hl hne, cutoffTwo_edge_split ht hl hne]
    ring
  · simp only [Set.indicator_of_notMem H]

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.variance_eq_clippedPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_eq_clippedPairs

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.triangle_contour_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_contour_slope

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.variance_triangle_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_triangle_endpoints

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.triangle_eq_integrated_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_eq_integrated_contour

end RiemannResearch.Analysis.DyadicGapVarianceDuality
