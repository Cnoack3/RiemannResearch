import RiemannResearch.Analysis.DyadicTieHeightAverage
import RiemannResearch.Analysis.PrimeMellinSlidingEnergy
import RiemannResearch.Analysis.FujiiThirdMomentConsequences
import RiemannResearch.Analysis.InghamBandTieDensity
import RiemannResearch.Analysis.ActualZeroSelbergDensity

/-!
# Sliding the signed occurrence detector through a whole height block

The zeroth jump of the actual signed contour gives the full order at each
occupied ordinate. For every finite block, the factorial second moment over
all real window starts attains its minimum at every sufficiently small
positive width. This minimum counts precisely the ordered distinct-label ties.
Its normalized dyadic limit is an exact criterion for horizontal multiplicity.
The window triangle is the overlap identity used by Goldston, Lee, Schettler
and Suriajaya, §5, <https://arxiv.org/abs/2503.15449>. Fujii’s third
translated-count moment at width 2/log U, as stated by Arias de Reyna
and Rodgers, Corollary 35, <https://arxiv.org/abs/2311.13441>, supplies
a uniform square bound by the lost occupied coverage.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open PrimeMellinJumps PrimeMellinSlidingEnergy DyadicHMHContour
open DyadicAnchoredSinePairs DyadicPrimeGapZeroMode

/-- Actual contour jump, with no horizontal mark, below the observation cutoff. -/
theorem zeroModeJump_eq_heightOrder {A U t : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (ht : t ≤ U) :
    jumpMoment A t 0 0 = (actualOrdinateMultiplicity U t : ℝ) := by
  classical
  have hf : ordinateFiber t = (cutoff U).filter (fun z => z.im = t) := by
    ext z
    simp only [ordinateFiber, Finset.mem_filter, mem_cutoff]
    constructor
    · rintro ⟨⟨hz, hp, hzt⟩, he⟩
      exact ⟨⟨hz, hp, hzt.trans ht⟩, he⟩
    · rintro ⟨⟨hz, hp, _⟩, he⟩
      exact ⟨⟨hz, hp, he.le⟩, he⟩
  rw [jumpMoment_eq hA hb, hf, actualOrdinateMultiplicity_eq_height_sum, Finset.sum_filter]
  simp only [pow_zero, mul_one, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : z.im = t <;> simp [he]

/-- Each occupied height is included once. The jump supplies all its orders. -/
def heights (l r : ℝ) : Finset ℝ :=
  (actualOrdinateSupport r).filter (fun t => l < t ∧ t ≤ r)

/-- The signed contour count in the moving window, restricted to (l,r]. -/
def count (A l r h t : ℝ) : ℝ :=
  slidingJump (heights l r) (fun x => jumpMoment A x 0 0) h t

/-- Unnormalized ordered-pair count averaged across every real starting height. -/
def factorialScan (A l r h : ℝ) : ℝ :=
  (∫ t : ℝ, (count A l r h t)^2 - count A l r h t) / h

private theorem integral_sliding (s : Finset ℝ) (d : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t : ℝ, slidingJump s d h t) = h * ∑ x ∈ s, d x := by
  classical
  have hi (x : ℝ) : Integrable ((Ico (x-h) x).indicator (fun _ : ℝ => d x)) := by
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  unfold slidingJump
  rw [integral_finsetSum s (fun x _ => hi x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
    sub_sub_cancel, max_eq_left hh, smul_eq_mul]

/-- The full scan subtracts exactly the self-label mass from the square energy. -/
theorem factorialScan_eq_energy_sub (A l r : ℝ) {h : ℝ} (hh : 0 < h) :
    factorialScan A l r h =
      slidingEnergy (heights l r) (fun x => jumpMoment A x 0 0) h -
        ∑ x ∈ heights l r, jumpMoment A x 0 0 := by
  unfold factorialScan count slidingEnergy
  rw [integral_sub (slidingJump_sq_integrable _ _ _) (slidingJump_integrable _ _ _),
    sub_div, integral_sliding _ _ hh.le]
  field_simp [hh.ne']

/-- All sufficiently small physical widths give the exact diagonal simultaneously
for every system of real weights on this finite set of distinct heights. -/
theorem exists_exact_diagonal_width (s : Finset ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (d : ℝ → ℝ) (h : ℝ), 0 < h → h ≤ r →
      slidingEnergy s d h = ∑ x ∈ s, (d x)^2 := by
  classical
  let gaps := ((s.product s).image (fun p : ℝ × ℝ => |p.1-p.2|)).filter (fun v => 0 < v)
  let candidates := insert (1 : ℝ) gaps
  have hn : candidates.Nonempty := Finset.insert_nonempty _ _
  let r := candidates.min' hn
  have hr : 0 < r := by
    rcases Finset.mem_insert.mp (Finset.min'_mem candidates hn) with he | he
    · change 0 < candidates.min' hn
      rw [he]
      exact zero_lt_one
    · exact (Finset.mem_filter.mp he).2
  refine ⟨r, hr, ?_⟩
  intro d h hh hhr
  rw [slidingEnergy_eq s d hh]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single x]
  · simp [pow_two]
  · intro y hy hyx
    have hm : |x-y| ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,
        abs_pos.mpr (sub_ne_zero.mpr hyx.symm)⟩
    have hg : r ≤ |x-y| := Finset.min'_le candidates _ (Finset.mem_insert_of_mem hm)
    have hz := sub_nonpos.mpr ((one_le_div hh).mpr (hhr.trans hg))
    simp [max_eq_right hz]
  · exact fun hn' => (hn' hx).elim

private theorem diagonal_sub_eq {A l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hlr : l ≤ r) :
    (∑ x ∈ heights l r, (jumpMoment A x 0 0)^2) -
        ∑ x ∈ heights l r, jumpMoment A x 0 0 = prefixTies r - prefixTies l := by
  classical
  rw [← Finset.sum_sub_distrib, prefixTies_sub_eq_sum hlr le_rfl, ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
  have hd : (actualOrdinateMultiplicity r x : ℝ)^2 = (actualOrdinateMultiplicity r x : ℝ) +
      ((actualOrdinateMultiplicity r x * (actualOrdinateMultiplicity r x - 1) : ℕ) : ℝ) := by
    exact_mod_cast multiplicity_square_decomposition (actualOrdinateMultiplicity r x)
  linarith only [hd]

/-- For every positive width the ordered tie mass is a lower bound for the
full scan. There is a positive range of widths on which equality holds. -/
theorem scan_bounds_and_attains {A l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hlr : l ≤ r) :
    (∀ h : ℝ, 0 < h → prefixTies r - prefixTies l ≤ factorialScan A l r h) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h ≤ η →
      factorialScan A l r h = prefixTies r - prefixTies l) := by
  constructor
  · intro h hh
    rw [factorialScan_eq_energy_sub _ _ _ hh, ← diagonal_sub_eq hA hb hlr]
    apply sub_le_sub_right
    apply diagonal_le_slidingEnergy _ _ _ hh
    intro x hx
    rw [zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
    exact Nat.cast_nonneg _
  · obtain ⟨η, hη, hdiag⟩ := exists_exact_diagonal_width (heights l r)
    refine ⟨η, hη, ?_⟩
    intro h hh hle
    rw [factorialScan_eq_energy_sub _ _ _ hh, hdiag _ h hh hle, diagonal_sub_eq hA hb hlr]

/-- Optimizing over any positive physical width recovers the complete tie count
at finite height, including ties on the critical line. -/
theorem infimum_scan_eq {A l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hlr : l ≤ r) :
    sInf ((fun h => factorialScan A l r h) '' Ioi (0 : ℝ)) =
      prefixTies r - prefixTies l := by
  obtain ⟨hlow, η, hη, hsmall⟩ := scan_bounds_and_attains hA hb hlr
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨η, hη, hsmall η hη le_rfl⟩
  · rintro y ⟨h, hh, rfl⟩
    exact hlow h hh

private theorem eventually_minimum_ratio {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    ∀ᶠ T : ℝ in atTop, sInf ((fun h => factorialScan A T (2*T) h) '' Ioi (0 : ℝ)) /
      mass (block T) = horizontalMean T 0 0 - 1 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_jump_difference, block_mass_pos]
    with T ht hdiff hm
  rw [infimum_scan_eq hA hb (by linarith : T ≤ 2*T), ← hdiff,
    mul_div_cancel_right₀ _ hm.ne']

/-- Horizontal multiplicity is equivalent to vanishing of the optimal
normalized whole-height scan on dyadic blocks. -/
theorem hmh_iff_minimum_scan {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    ((fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun T : ℝ => sInf ((fun h => factorialScan A T (2*T) h) '' Ioi (0 : ℝ)) /
        mass (block T)) atTop (𝓝 0) := by
  rw [hmh_iff_signed_jump]
  have he := eventually_minimum_ratio hA hb
  constructor
  · intro hj
    have hs := hj.sub_const 1
    rw [sub_self] at hs
    exact hs.congr' (he.mono fun _ h => h.symm)
  · intro hs
    have hj := (hs.congr' he).add_const 1
    simpa only [sub_add_cancel, zero_add] using hj

/-- Any positive choice of widths whose measured factorial excess is small
gives density one of simple critical-line zeros, cumulatively and dyadically. -/
theorem simpleCritical_density_of_sliding_scan {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (w : ℝ → ℝ) (hw : ∀ᶠ T : ℝ in atTop, 0 < w T)
    (hscan : Tendsto (fun T : ℝ => factorialScan A T (2*T) (w T) / mass (block T))
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  apply simpleCritical_of_dyadic_ties
  have both : ∀ᶠ T : ℝ in atTop, 0 ≤ tieMean T ∧
      tieMean T ≤ factorialScan A T (2*T) (w T) / mass (block T) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ), block_mass_pos,
      eventually_minimum_ratio hA hb, eventually_ties_eq_horizontal] with T hp ht hm he htie
    have hle : T ≤ 2*T := by linarith
    rw [infimum_scan_eq hA hb hle] at he
    rw [htie, ← he]
    exact ⟨div_nonneg (sub_nonneg.mpr (monotone_prefix_ties hle)) hm.le,
      div_le_div_of_nonneg_right ((scan_bounds_and_attains hA hb hle).1 (w T) hp) hm.le⟩
  exact squeeze_zero' (both.mono fun _ h => h.1) (both.mono fun _ h => h.2) hscan

open GLSSHorizontalThirdMoment

/-- Total lost detector coverage in units of one window width. A start with
k occurrences contributes the excess above a single occupied window. -/
def coverageLoss (A l r h : ℝ) : ℝ :=
  (∫ t : ℝ, max (count A l r h t - 1) 0) / h

private theorem jump_one_le {A l r x : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hx : x ∈ heights l r) : 1 ≤ jumpMoment A x 0 0 := by
  rw [zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  have hcard : 0 < actualOrdinateMultiplicity r x := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact_mod_cast (show 1 ≤ actualOrdinateMultiplicity r x from hcard)

private theorem lost_integrable {A l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (h : ℝ) :
    Integrable (fun t : ℝ => max (count A l r h t - 1) 0) := by
  have hi : Integrable (count A l r h) := slidingJump_integrable _ _ _
  have hf : Continuous (fun v : ℝ => max (v-1) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  apply hi.mono' (hf.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le (by linarith)
  rw [count, slidingJump_eq]
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact zero_le_one.trans (jump_one_le hA hb hx)
  · exact le_rfl

private theorem sliding_lost_at_start (s : Finset ℝ) (d : ℝ → ℝ) (h t : ℝ) :
    slidingJump s (fun x => d x - 1) h t ≤ max (slidingJump s d h t - 1) 0 := by
  classical
  rw [slidingJump_eq, slidingJump_eq, ← Finset.sum_filter, ← Finset.sum_filter]
  let S := s.filter (fun x => t < x ∧ x ≤ t+h)
  change (∑ x ∈ S, (d x-1)) ≤ max ((∑ x ∈ S, d x)-1) 0
  by_cases he : S.Nonempty
  · have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr he)
    calc
      (∑ x ∈ S, (d x-1)) = (∑ x ∈ S, d x) - S.card := by simp [Finset.sum_sub_distrib]
      _ ≤ (∑ x ∈ S, d x)-1 := sub_le_sub_left hcard _
      _ ≤ _ := le_max_left _ _
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Every adjacent tie consumes a full width of detector coverage, at any
bandwidth. Positive gaps can consume additional coverage. -/
theorem adjacent_mass_le_coverageLoss {A l r h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 < h) :
    (∑ x ∈ heights l r, (jumpMoment A x 0 0 - 1)) ≤ coverageLoss A l r h := by
  unfold coverageLoss
  apply (le_div_iff₀ hh).2
  calc
    _ = ∫ t : ℝ, slidingJump (heights l r) (fun x => jumpMoment A x 0 0 - 1) h t := by
      rw [integral_sliding _ _ hh.le, mul_comm]
    _ ≤ _ := integral_mono (slidingJump_integrable _ _ _) (lost_integrable hA hb h)
      (sliding_lost_at_start _ _ h)

private theorem coverageLoss_nonneg (A l r : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ coverageLoss A l r h :=
  div_nonneg (integral_nonneg fun t => le_max_right _ _) hh

/-- Finite Cauchy--Schwarz for the signed detector, with the complete horizontal
third moment at the upper cutoff as its majorant. -/
theorem tie_square_le_coverage_third {A l r h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hlr : l ≤ r) (hh : 0 < h) :
    (prefixTies r - prefixTies l)^2 ≤ coverageLoss A l r h * horizontalThird r := by
  classical
  let s := heights l r
  let m := fun x : ℝ => jumpMoment A x 0 0
  have hp (x : ℝ) (hx : x ∈ s) : 1 ≤ m x := jump_one_le hA hb hx
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) s
    (r := fun x => m x ^ 2 - m x) (f := fun x => m x - 1) (g := fun x => m x ^ 3)
    (fun x hx => sub_nonneg.mpr (hp x hx))
    (fun x hx => pow_nonneg (zero_le_one.trans (hp x hx)) 3)
    (fun x hx => by nlinarith only [mul_nonneg (sq_nonneg (m x)) (sub_nonneg.mpr (hp x hx))])
  have he : (∑ x ∈ s, (m x^2-m x)) = prefixTies r - prefixTies l := by
    rw [Finset.sum_sub_distrib]
    exact diagonal_sub_eq hA hb hlr
  have h3 : (∑ x ∈ s, m x^3) ≤ horizontalThird r := by
    calc
      _ = ∑ x ∈ s, (actualOrdinateMultiplicity r x : ℝ)^3 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show m x = (actualOrdinateMultiplicity r x : ℝ) from
          zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
      _ ≤ horizontalThird r := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => pow_nonneg (Nat.cast_nonneg _) 3)
  rw [he] at hs
  exact hs.trans (mul_le_mul (adjacent_mass_le_coverageLoss hA hb hh) h3
    (Finset.sum_nonneg fun x hx => pow_nonneg (zero_le_one.trans (hp x hx)) 3)
    (coverageLoss_nonneg _ _ _ hh.le))

/-- Fujii at physical width 2/log U gives one constant for every detector width
on every sufficiently high dyadic block. Both sides use the same block mass. -/
theorem fujii_dyadic_coverage_bound {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hF : FujiiThirdMomentAt 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h →
      ((prefixTies (2*T) - prefixTies T) / mass (block T))^2 ≤
        C * (coverageLoss A T (2*T) h / mass (block T)) := by
  obtain ⟨B, hB, hcubic⟩ := cubicUpper_of_fujii_dyadic hF
  have hd : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
    fun b => (eventually_ge_atTop (b/2)).mono fun _ hb' => by linarith
  have hratio := total_count_div_dyadic_count.eventually_lt_const (by norm_num : (2:ℝ) < 3)
  refine ⟨3*B, by positivity, ?_⟩
  filter_upwards [hd.eventually hcubic, hratio, eventually_ge_atTop (0 : ℝ), block_mass_pos]
    with T h3 hratioT ht hm
  change (Ncount 0 (2*T) : ℝ) / (Ncount T (2*T) : ℝ) < 3 at hratioT
  rw [← block_mass ht] at hratioT
  have hN := ((div_lt_iff₀ hm).mp hratioT).le
  have hM : horizontalThird (2*T) ≤ (3*B)*mass (block T) := calc
    _ ≤ B * (Ncount 0 (2*T) : ℝ) := h3
    _ ≤ B * (3*mass (block T)) := mul_le_mul_of_nonneg_left hN hB.le
    _ = _ := by ring
  intro h hh
  have hscore := tie_square_le_coverage_third hA hb (by linarith : T ≤ 2*T) hh
  have hup := hscore.trans (mul_le_mul_of_nonneg_left hM (coverageLoss_nonneg _ _ _ hh.le))
  rw [div_pow]
  calc
    _ ≤ (coverageLoss A T (2*T) h * ((3*B)*mass (block T))) / mass (block T)^2 :=
      div_le_div_of_nonneg_right hup (sq_nonneg _)
    _ = _ := by field_simp [hm.ne'] <;> ring

/-- Near-full occupied coverage for one positive choice of widths gives both
horizontal multiplicity and density one of simple critical-line zeros. -/
theorem hmh_and_density_of_fujii_coverage {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hF : FujiiThirdMomentAt 2) (w : ℝ → ℝ) (hw : ∀ᶠ T : ℝ in atTop, 0 < w T)
    (hcov : Tendsto (fun T : ℝ => coverageLoss A T (2*T) (w T) / mass (block T))
      atTop (𝓝 0)) :
    ((fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
       ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := fujii_dyadic_coverage_bound hA hb hF
  have hz : Tendsto tieMean atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall := hcov.eventually_lt_const (div_pos (sq_pos_of_pos hε) hC)
    filter_upwards [hw, hsmall, hbound, eventually_ge_atTop (0 : ℝ), block_mass_pos,
      eventually_minimum_ratio hA hb, eventually_ties_eq_horizontal]
      with T hp hsmallT hboundT ht hm he htie
    have hle : T ≤ 2*T := by linarith
    rw [infimum_scan_eq hA hb hle] at he
    have hpos := div_nonneg (sub_nonneg.mpr (monotone_prefix_ties hle)) hm.le
    rw [Real.dist_eq, sub_zero, htie, ← he, abs_of_nonneg hpos]
    have hsq := hboundT _ hp
    have hlt := (lt_div_iff₀ hC).mp hsmallT
    by_contra! hge
    have hge2 := pow_le_pow_left₀ hε.le hge 2
    nlinarith only [hsq, hlt, hge2]
  refine ⟨hmh_iff_signed_jump.mpr ?_, simpleCritical_of_dyadic_ties hz⟩
  have hj := hz.add_const 1
  rw [zero_add] at hj
  apply hj.congr'
  filter_upwards [eventually_ties_eq_horizontal] with T he
  simp [he]

#print axioms fujii_dyadic_coverage_bound
#print axioms hmh_and_density_of_fujii_coverage

#print axioms infimum_scan_eq
#print axioms hmh_iff_minimum_scan
#print axioms simpleCritical_density_of_sliding_scan

open scoped Classical

/-- The integrated stop loss of the signed scan after deleting the selected
occurrence labels. Deletion acts on multiplicities, even at shared heights. -/
def restrictedCoverageLoss (A l r h : ℝ) (E : Finset (Copies r)) : ℝ :=
  (∫ t : ℝ, max
    (slidingJump (heights l r) (fun x => jumpMoment A x 0 0 -
      ((E.filter fun i => copyOrdinate r i = x).card : ℝ)) h t - 1) 0) / h

private theorem stopLoss_integrable (s : Finset ℝ) (d : ℝ → ℝ) (h : ℝ)
    (hd : ∀ x ∈ s, 0 ≤ d x) :
    Integrable (fun t : ℝ => max (slidingJump s d h t - 1) 0) := by
  have hi := slidingJump_integrable s d h
  have hf : Continuous (fun v : ℝ => max (v-1) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  apply hi.mono' (hf.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le (by linarith)
  rw [slidingJump_eq]
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact hd x hx
  · exact le_rfl

/-- A deleted occurrence can consume at most one width of occupied coverage.
Thus the loss difference is bounded by the number of deleted labels, with
constant one and no dependence on the window width. -/
theorem restrictedCoverageLoss_bounds {A l r h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 < h) (E : Finset (Copies r)) :
    0 ≤ coverageLoss A l r h - restrictedCoverageLoss A l r h E ∧
    coverageLoss A l r h - restrictedCoverageLoss A l r h E ≤ (E.card : ℝ) := by
  classical
  let s := heights l r
  let d := fun x => jumpMoment A x 0 0
  let e := fun x => ((E.filter fun i => copyOrdinate r i = x).card : ℝ)
  have he (x : ℝ) : 0 ≤ e x := Nat.cast_nonneg _
  have hde (x : ℝ) (hx : x ∈ s) : 0 ≤ d x - e x := by
    simp only [d, zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
    apply sub_nonneg.mpr
    have hsub : E.filter (fun i => copyOrdinate r i = x) ⊆
        Finset.univ.filter (fun i => copyOrdinate r i = x) :=
      Finset.filter_subset_filter _ (Finset.subset_univ E)
    change (↑((E.filter fun i => copyOrdinate r i = x).card) : ℝ) ≤
      (↑((Finset.univ.filter fun i => copyOrdinate r i = x).card) : ℝ)
    exact_mod_cast Finset.card_le_card hsub
  let F := fun t : ℝ => max (slidingJump s d h t - 1) 0
  let G := fun t : ℝ => max (slidingJump s (fun x => d x - e x) h t - 1) 0
  have hF : Integrable F := lost_integrable hA hb h
  have hG : Integrable G := stopLoss_integrable _ _ _ hde
  have hdif (t : ℝ) :
      slidingJump s d h t = slidingJump s (fun x => d x - e x) h t + slidingJump s e h t := by
    rw [slidingJump_eq, slidingJump_eq, slidingJump_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> ring
  have hne (t : ℝ) : 0 ≤ slidingJump s e h t := by
    rw [slidingJump_eq]
    apply Finset.sum_nonneg
    intro x hx
    split_ifs
    · exact he x
    · exact le_rfl
  have hp (t : ℝ) : 0 ≤ F t - G t ∧ F t - G t ≤ slidingJump s e h t := by
    dsimp only [F, G]
    rw [hdif]
    have H := hne t
    constructor
    · apply sub_nonneg.mpr
      apply max_le_max _ le_rfl
      linarith
    · have h1 := le_max_left (slidingJump s (fun x => d x - e x) h t - 1) (0 : ℝ)
      have h2 := le_max_right (slidingJump s (fun x => d x - e x) h t - 1) (0 : ℝ)
      have ht : max (slidingJump s (fun x => d x - e x) h t + slidingJump s e h t - 1) 0 ≤
          max (slidingJump s (fun x => d x - e x) h t - 1) 0 + slidingJump s e h t :=
        max_le (by linarith only [h1]) (by linarith only [H, h2])
      linarith only [ht]
  have hmass : (∑ x ∈ s, e x) ≤ E.card := by
    simp only [e, ← Nat.cast_sum]
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter E s (copyOrdinate r)).trans_le
      (Finset.card_le_card (Finset.filter_subset _ _))
  change 0 ≤ (∫ t, F t) / h - (∫ t, G t) / h ∧
    (∫ t, F t) / h - (∫ t, G t) / h ≤ _
  rw [← sub_div, ← integral_sub hF hG]
  refine ⟨div_nonneg (integral_nonneg fun t => (hp t).1) hh.le, (div_le_iff₀ hh).mpr ?_⟩
  calc
    _ ≤ ∫ t, slidingJump s e h t :=
      integral_mono (hF.sub hG) (slidingJump_integrable _ _ _) (fun t => (hp t).2)
    _ = h * ∑ x ∈ s, e x := integral_sliding _ _ hh.le
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmass hh.le

/-- The stop-loss contribution of exterior labels vanishes uniformly over
all positive widths when their mass is of smaller order than the total count. -/
theorem normalizedCoverageLoss_sub_restricted_tendsto {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (E : (T : ℝ) → Finset (Copies (2*T))) (w : ℝ → ℝ)
    (hw : ∀ᶠ T : ℝ in atTop, 0 < w T)
    (hE : Tendsto (fun T => ((E T).card : ℝ) / (Ncount 0 (2*T) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T => (coverageLoss A T (2*T) (w T) -
      restrictedCoverageLoss A T (2*T) (w T) (E T)) / mass (block T)) atTop (𝓝 0) := by
  have hupper := hE.mul (tendsto_const_nhds (x := (3:ℝ)))
  simp only [zero_mul] at hupper
  have h2 : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
    fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith
  have hrel := total_count_div_dyadic_count.eventually_lt_const (by norm_num : (2:ℝ) < 3)
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hw, block_mass_pos] with T hp hm
    exact div_nonneg (restrictedCoverageLoss_bounds hA hb hp (E T)).1 hm.le
  · filter_upwards [hw, block_mass_pos, eventually_ge_atTop (0 : ℝ),
      hrel, h2.eventually eventually_count_pos] with T hp hm hT hr hNp
    have hN : 0 < (Ncount 0 (2*T) : ℝ) := by exact_mod_cast hNp
    rw [← block_mass hT] at hr
    calc
      _ ≤ ((E T).card : ℝ) / mass (block T) :=
        div_le_div_of_nonneg_right (restrictedCoverageLoss_bounds hA hb hp (E T)).2 hm.le
      _ = (((E T).card : ℝ) / (Ncount 0 (2*T) : ℝ)) *
          ((Ncount 0 (2*T) : ℝ) / mass (block T)) := by
        field_simp [hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (div_nonneg (Nat.cast_nonneg _) hN.le)

/-- Ingham's moving band removes a vanishing fraction of the normalized
stop loss. The same physical width is used for the two scans. -/
theorem ingham_restrictedCoverageLoss_tendsto_iff {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (g w : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) (hw : ∀ᶠ T : ℝ in atTop, 0 < w T) :
    Tendsto (fun T => coverageLoss A T (2*T) (w T) / mass (block T)) atTop (𝓝 0) ↔
    Tendsto (fun T => restrictedCoverageLoss A T (2*T) (w T)
      (Finset.univ \ MontgomeryPositiveGap.wideInghamPairBand (2*T) (g (2*T))) /
        mass (block T)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
    fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith
  have hE := (ActualInfinitePrimeTorus.wideIngham_exterior_fraction_zero g hg).comp h2
  have hdiff := normalizedCoverageLoss_sub_restricted_tendsto hA hb _ w hw hE
  simp only [sub_div] at hdiff
  constructor
  · intro h
    simpa using h.sub hdiff
  · intro h
    simpa using hdiff.add h

#print axioms restrictedCoverageLoss_bounds
#print axioms ingham_restrictedCoverageLoss_tendsto_iff

/-- On any shrinking strip with a growing logarithmically rescaled width,
the classical Selberg type premise removes only a vanishing proportion
of occurrence labels. -/
theorem selberg_exterior_ratio_tendsto {a : ℝ}
    (ha : 0 < a) (hD : UniformSelbergDensity a) (δ : ℝ → ℝ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ∈ Icc (0 : ℝ) (1 / 2))
    (hδlog : Tendsto (fun T => Real.log T * δ T) atTop atTop) :
    Tendsto (fun T => strictTail T (δ T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  have hm : Tendsto (fun T => a * (Real.log T * δ T)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hδlog.eventually_ge_atTop (b/a)] with T hT
    have hz := (div_le_iff₀ ha).mp hT
    simpa only [mul_comm a] using hz
  have hzero := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul C
  simp only [mul_zero] at hzero
  apply squeeze_zero' (Eventually.of_forall fun T =>
    div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _)) _ hzero
  filter_upwards [hbound, hδ] with T hT hδT
  exact (hT _ hδT).trans_eq (by
    change C * Real.exp (-(a * Real.log T) * δ T) =
      C * Real.exp (-(a * (Real.log T * δ T)))
    rw [show -(a * Real.log T) * δ T = -(a * (Real.log T * δ T)) by ring])

/-- The Selberg outer-strip bound preserves the normalized stop-loss test
at every positive physical width. -/
theorem selberg_restrictedCoverageLoss_tendsto_iff {A a : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (ha : 0 < a) (hD : UniformSelbergDensity a) (δ w : ℝ → ℝ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ∈ Icc (0 : ℝ) (1 / 2))
    (hδlog : Tendsto (fun T => Real.log T * δ T) atTop atTop)
    (hw : ∀ᶠ T : ℝ in atTop, 0 < w T) :
    Tendsto (fun T => coverageLoss A T (2*T) (w T) / mass (block T)) atTop (𝓝 0) ↔
    Tendsto (fun T => restrictedCoverageLoss A T (2*T) (w T)
      (Finset.univ.filter fun i => δ (2*T) < copyDisplacement (2*T) i) /
        mass (block T)) atTop (𝓝 0) := by
  classical
  have h2 : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
    fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith
  have hE := (selberg_exterior_ratio_tendsto ha hD δ hδ hδlog).comp h2
  have heq (T : ℝ) :
      strictTail T (δ T) =
        ((Finset.univ.filter fun i => δ T < copyDisplacement T i).card : ℝ) := by
    unfold strictTail FiniteStrictTail.tail
    rw [← Finset.sum_filter]
    simp
  have hdiff := normalizedCoverageLoss_sub_restricted_tendsto hA hb
    (fun T => Finset.univ.filter fun i => δ (2*T) < copyDisplacement (2*T) i) w hw
    (by simpa only [Function.comp_def, heq] using hE)
  simp only [sub_div] at hdiff
  constructor
  · intro h
    simpa using h.sub hdiff
  · intro h
    simpa using hdiff.add h

/-- Stop loss splits exactly into multiplicity at shared ordinates and the
overlap of the scan with one unit assigned to each distinct ordinate. -/
theorem coverageLoss_eq_adjacent_add_distinct {A l r h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hh : 0 < h) :
    coverageLoss A l r h = (∑ x ∈ heights l r, (jumpMoment A x 0 0 - 1)) +
      (∫ t : ℝ, max (slidingJump (heights l r) (fun _ => 1) h t - 1) 0) / h := by
  let s := heights l r
  let d := fun x => jumpMoment A x 0 0
  have hd (x : ℝ) (hx : x ∈ s) : 1 ≤ d x := jump_one_le hA hb hx
  have hp (t : ℝ) : max (slidingJump s d h t - 1) 0 =
      slidingJump s (fun x => d x - 1) h t + max (slidingJump s (fun _ => 1) h t - 1) 0 := by
    rw [slidingJump_eq, slidingJump_eq, slidingJump_eq,
      ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    let S := s.filter (fun x => t < x ∧ x ≤ t+h)
    change max ((∑ x ∈ S, d x) - 1) 0 =
      (∑ x ∈ S, (d x - 1)) + max ((∑ _x ∈ S, (1:ℝ)) - 1) 0
    by_cases hs : S.Nonempty
    · have hcard : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hs
      rw [Finset.sum_sub_distrib]
      have he : (∑ _x ∈ S, (1:ℝ)) = (S.card : ℝ) := by simp
      have hle : (S.card : ℝ) ≤ ∑ x ∈ S, d x := by
        rw [← he]
        exact Finset.sum_le_sum (fun x hx => hd x (Finset.mem_filter.mp hx).1)
      rw [he, max_eq_left (sub_nonneg.mpr (hcard.trans hle)),
        max_eq_left (sub_nonneg.mpr hcard)]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  unfold coverageLoss count
  change (∫ t, max (slidingJump s d h t - 1) 0) / h = _
  simp_rw [hp]
  rw [integral_add (slidingJump_integrable _ _ _)
    (stopLoss_integrable s (fun _ => 1) h (fun _ _ => zero_le_one)),
    integral_sliding _ _ hh.le]
  field_simp [hh.ne'] <;> ring

#print axioms selberg_restrictedCoverageLoss_tendsto_iff
#print axioms coverageLoss_eq_adjacent_add_distinct

/-- Widths below all distinct spacings attain the exact unavoidable
tie contribution of the signed stop loss. -/
theorem coverageLoss_eq_adjacent_of_separated {A l r h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hh : 0 < h)
    (hs : ∀ x ∈ heights l r, ∀ y ∈ heights l r, x ≠ y → h ≤ |x-y|) :
    coverageLoss A l r h = ∑ x ∈ heights l r, (jumpMoment A x 0 0 - 1) := by
  rw [coverageLoss_eq_adjacent_add_distinct hA hb hh]
  have he (t : ℝ) : max (slidingJump (heights l r) (fun _ => 1) h t - 1) 0 = 0 := by
    rw [slidingJump_eq, ← Finset.sum_filter]
    let s := (heights l r).filter (fun x => t < x ∧ x ≤ t+h)
    have hc : s.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx', htx, hxw⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy', hty, hyw⟩ := Finset.mem_filter.mp hy
      by_contra hn
      have hd := hs x hx' y hy' hn
      have hf : |x-y| < h := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact (not_lt_of_ge hd) hf
    have hc' : (s.card : ℝ) ≤ 1 := by exact_mod_cast hc
    change max ((∑ _ ∈ s, (1:ℝ)) - 1) 0 = 0
    simpa using max_eq_right (sub_nonpos.mpr hc')
  simp [he]

/-- The remaining Selberg-strip stop-loss estimate implies density one in
dyadic blocks, with the original count as denominator. -/
theorem dyadic_simpleCritical_of_selberg_stopLoss {A a : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hF : FujiiThirdMomentAt 2)
    (ha : 0 < a) (hD : UniformSelbergDensity a) (δ w : ℝ → ℝ)
    (hδ : ∀ᶠ T : ℝ in atTop, δ T ∈ Icc (0 : ℝ) (1 / 2))
    (hδlog : Tendsto (fun T => Real.log T * δ T) atTop atTop)
    (hw : ∀ᶠ T : ℝ in atTop, 0 < w T)
    (hc : Tendsto (fun T => restrictedCoverageLoss A T (2*T) (w T)
      (Finset.univ.filter fun i => δ (2*T) < copyDisplacement (2*T) i) /
        mass (block T)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) :=
  (hmh_and_density_of_fujii_coverage hA hb hF w hw
    ((selberg_restrictedCoverageLoss_tendsto_iff hA hb ha hD δ w hδ hδlog hw).mpr hc)).2.2

#print axioms coverageLoss_eq_adjacent_of_separated
#print axioms dyadic_simpleCritical_of_selberg_stopLoss

end RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
