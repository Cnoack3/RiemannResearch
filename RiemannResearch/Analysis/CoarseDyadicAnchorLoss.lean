/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CertifiedAnchorStopLoss
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualDistinctOrdinateProportion

/-!
# A single occurrence anchor on each coarse dyadic height block

Only the blocks (2^k,2^(k+1)] are tested. Their actual mass is used in
each denominator. The arithmetic probe heights inside a rank table may
depend on the rank. The mean call spread has a sharp infimum equal to
the probability of a tied forward gap seen from a uniform label in the
block. Any rank shift can be charged against the budget. Telescoping the
complete blocks and estimating the final incomplete block costs a bounded
ratio, by the unconditional counting estimates in
`ActualZeroCountUpper` and `DyadicZeroWassersteinLaws`.

The target is small loss for every sufficiently late block at every
positive tolerance. Equivalence and the finite certificate do not supply
this asymptotic estimate. An independent unconditional positive proportion
comes from the repository's Montgomery–Taylor constant in
`ActualDistinctOrdinateProportion`. See the sources there.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnchoredPrimeStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow ThreePrimeFirstGap
open OrdinateCollisionCertificate ZeroDPPCorrelation

def start (k : ℕ) := Ncount 0 ((2:ℝ)^k)
def size (k : ℕ) := Ncount ((2:ℝ)^k) ((2:ℝ)^(k+1))
def ties (k : ℕ) := block mark (start k) (size k)

private theorem pow_le_next (k : ℕ) : (2:ℝ)^k ≤ (2:ℝ)^(k+1) := by
  rw [pow_succ]
  linarith [show 0 ≤ (2:ℝ)^k by positivity]

theorem size_add_start (k : ℕ) : start (k+1) = start k + size k :=
  Ncount_add (by positivity) (pow_le_next k)

theorem dyadic_loss (k : ℕ) :
    block excess (start k) (size k) = ties k ∧
    zeroInteriorGapCount ((2:ℝ)^k) + ties k = zeroInteriorGapCount ((2:ℝ)^(k+1)) :=
  window_stop_loss (by positivity) (pow_le_next k)

/-- The first sum is the actual loss observed after a change of rank origin.
The addition of d accounts for the d boundary labels. -/
def CoarseProbeBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ d : ℕ, ∃ p : ProbeTable,
    p.valid (start k + d) (size k) ∧
      p.total (start k + d) (size k) + d ≤ ε * size k

def CoarseTieBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (ties k:ℝ) ≤ ε * size k

theorem coarse_probe_iff_ties : CoarseProbeBudget ↔ CoarseTieBudget := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨d,p,hv,hl⟩ := hk
    have ht := (block_reanchor mark mark_le_one (start k) d (size k)).2
    calc
      _ ≤ (block mark (start k + d) (size k) : ℝ) + d := by exact_mod_cast ht
      _ ≤ _ := by linarith [p.total_lower hv]
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨p,hv,hl⟩ := (table_budget_iff (start k) (size k) _).mpr hk
    exact ⟨0,p,hv,by simpa using hl⟩

private theorem geom_top : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem count_large (B : ℝ) : ∀ᶠ T : ℝ in atTop, B < (Ncount 0 T:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop (ordinate n)] with T hT
  exact hn.trans (by exact_mod_cast (AriasRodgersHeight.ordinate_le_iff_count n T).mp hT)

private theorem ratio_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, (Ncount 0 (2*T):ℝ) ≤ C * Ncount 0 T ∧
      (Ncount 0 (2*T):ℝ) ≤ C * Ncount T (2*T) := by
  obtain ⟨b,hb,hb'⟩ := exists_count_le_height_log
  obtain ⟨a,ha,ha'⟩ := exists_count_normalization
  obtain ⟨c,_,hc,_,hc'⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  refine ⟨4*b / min a c, by positivity, ?_⟩
  filter_upwards [ha',hc',eventually_ge_atTop (9:ℝ)] with T hat hct ht
  have ht0 : 0 < T := by linarith
  have hlo : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl : Real.log (2*T) ≤ 2*Real.log T := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤T)]
  have hbig : (Ncount 0 (2*T):ℝ) ≤ 4*b*T*Real.log T := calc
    _ ≤ b*(2*T)*Real.log (2*T) := by
      simpa only [mul_assoc] using hb' (2*T) (by linarith)
    _ ≤ b*(2*T)*(2*Real.log T) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring
  have hmul (d y : ℝ) (hd : min a c ≤ d) (hy : d*T*Real.log T ≤ y) :
      (Ncount 0 (2*T):ℝ) ≤ 4*b/min a c*y := calc
    _ ≤ 4*b*T*Real.log T := hbig
    _ = 4*b/min a c * (min a c*T*Real.log T) := by
      field_simp [(lt_min ha hc).ne']
    _ ≤ 4*b/min a c * y := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd ht0.le) hlo).trans hy)
      (by positivity)
  exact ⟨hmul _ _ (min_le_left _ _) hat, hmul _ _ (min_le_right _ _) hct.1⟩

/-- Loss after K is bounded by its initial value and the sum of the block budgets. -/
theorem telescope {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j ≥ K, (ties j:ℝ) ≤ ε * size j) (j : ℕ) (hj : K ≤ j) :
    (zeroInteriorGapCount ((2:ℝ)^j):ℝ) ≤
      zeroInteriorGapCount ((2:ℝ)^K) + ε * start j := by
  induction j, hj using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (mul_nonneg hε (Nat.cast_nonneg _))
  | succ j hj ih =>
    rw [← (dyadic_loss j).2, size_add_start, Nat.cast_add, Nat.cast_add, mul_add]
    linarith [h j hj]

private theorem upper_dyadic (K : ℕ) {T : ℝ} (hT : (2:ℝ)^K ≤ T) :
    ∃ j ≥ K, T ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*T := by
  have h : ∃ n : ℕ, T ≤ (2:ℝ)^(K+n) := by
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop K).and
      (geom_top.eventually (eventually_ge_atTop T))).exists
    exact ⟨j-K,by simpa [Nat.add_sub_of_le hj] using hj'⟩
  have hm := Nat.find_spec h
  refine ⟨K+Nat.find h,by omega,hm,?_⟩
  cases hn : Nat.find h with
  | zero =>
    simp only [Nat.add_zero]
    linarith [show 0 ≤ (2:ℝ)^K by positivity]
  | succ n =>
    have hp := Nat.find_min h (show n < Nat.find h by omega)
    rw [← Nat.add_assoc, pow_succ]
    linarith

theorem coarse_ties_iff_loss : CoarseTieBudget ↔ Tendsto anchoredLoss atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := ratio_bounds
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro y hy
      exact Eventually.of_forall (fun T => hy.trans_le (by rw [anchoredLoss_eq]; positivity))
    intro ε he
    let t := ε/(2*C)
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h t ht)
    let M : ℝ := zeroInteriorGapCount ((2:ℝ)^K)
    filter_upwards [hb, eventually_ge_atTop ((2:ℝ)^K), count_large (M/(ε/2)),
      count_large 0] with T hb hT hM hN
    obtain ⟨j,hj,hlo,hhi⟩ := upper_dyadic K hT
    have hpos : 0 ≤ T := (show 0 ≤ (2:ℝ)^K by positivity).trans hT
    have hjT := (window_stop_loss hpos hlo).2
    have hmono : (zeroInteriorGapCount T:ℝ) ≤ zeroInteriorGapCount ((2:ℝ)^j) := by
      exact_mod_cast (show zeroInteriorGapCount T ≤ zeroInteriorGapCount ((2:ℝ)^j) by omega)
    have hn : (start j:ℝ) ≤ Ncount 0 (2*T) := by
      exact Nat.cast_le.mpr (Ncount_mono (a:=0) (c:=0) le_rfl hhi)
    rw [anchoredLoss_eq, div_lt_iff₀ hN]
    calc
      _ ≤ M + t * start j := hmono.trans (telescope ht.le hK j hj)
      _ ≤ M + t * (C * Ncount 0 T) := by gcongr; exact hn.trans hb.1
      _ < ε * Ncount 0 T := by
        have h1 := (div_lt_iff₀ (half_pos he)).mp hM
        have h2 : t*C = ε/2 := by dsimp [t]; field_simp
        rw [← mul_assoc,h2]
        linarith
  · intro h ε he
    have hh := h.eventually (gt_mem_nhds (div_pos he hC))
    have htop : Tendsto (fun k : ℕ => (2:ℝ)^(k+1)) atTop atTop :=
      tendsto_atTop_mono pow_le_next geom_top
    filter_upwards [htop.eventually hh,htop.eventually (count_large 0),
      geom_top.eventually hb] with k hh hp hb
    rw [anchoredLoss_eq, div_lt_iff₀ hp] at hh
    have hbig : (Ncount 0 ((2:ℝ)^(k+1)):ℝ) ≤ C * size k := by
      simpa [size, pow_succ, mul_comm] using hb.2
    have hsmall : ties k ≤ zeroInteriorGapCount ((2:ℝ)^(k+1)) := by
      have := (dyadic_loss k).2
      omega
    calc
      _ ≤ (zeroInteriorGapCount ((2:ℝ)^(k+1)):ℝ) := by exact_mod_cast hsmall
      _ ≤ _ := hh.le
      _ ≤ (ε/C)*(C*size k) := mul_le_mul_of_nonneg_left hbig (div_pos he hC).le
      _ = _ := by field_simp

theorem coarse_probe_iff_simple : CoarseProbeBudget ↔
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  coarse_probe_iff_ties.trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

theorem coarse_probe_iff_band (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    CoarseProbeBudget ↔
      Tendsto (fun T : ℝ => (bandTies T (g T):ℝ) / Ncount 0 T) atTop (𝓝 0) :=
  coarse_probe_iff_ties.trans (coarse_ties_iff_loss.trans (anchoredLoss_zero_iff_band g hg))

open MeasureTheory
open scoped NNReal ENNReal

/-- Root at an actual occurrence in the dyadic block and observe the forward gap.
The unfolding can change with the block. The final anchor uses its true successor. -/
def gapAt (u : ℕ → ℝ → ℝ) (k i : ℕ) : ℝ :=
  u k (ordinate (i+1)) - u k (ordinate i)

def anchorLaw (u : ℕ → ℝ → ℝ) (k : ℕ) : FiniteMeasure ℝ :=
  ⟨(size k : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (size k),
    Measure.dirac (gapAt u k (start k+j)), inferInstance⟩

open scoped Classical in
theorem atom_mass (u : ℕ → ℝ → ℝ) (k : ℕ) :
    ((anchorLaw u k : Measure ℝ) {0}).toReal =
    (((Finset.range (size k)).filter (fun j => gapAt u k (start k+j) = 0)).card : ℝ) /
      size k := by
  classical
  simp only [anchorLaw, FiniteMeasure.toMeasure_mk, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ (measurableSet_singleton (0:ℝ)), Set.indicator_apply, Pi.one_apply,
    Set.mem_singleton_iff, Finset.sum_boole]
  change (↑((size k : ℝ≥0)⁻¹) * (↑(_ : ℕ) : ℝ≥0∞)).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast]
  simp [div_eq_mul_inv, mul_comm]

theorem zero_gap_of_skipped {i : ℕ} (hi : i+1 < endRank i) :
    ordinate (i+1) = ordinate i := by
  apply le_antisymm ((AriasRodgersHeight.ordinate_le_iff_count _ _).mpr hi)
  exact (AriasRodgersHeight.ordinate_le_iff_count _ _).mpr
    ((Nat.lt_succ_self i).trans (lt_endRank (i+1)))

open scoped Classical in
/-- Probability of any event in an observation of the rooted configuration.
For example the observation can be a block of arbitrarily many marked gaps. -/
def eventProb {α : Type*} (X : ℕ → α) (E : Set α) (k d : ℕ) : ℝ :=
  (block (fun j => if X j ∈ E then 1 else 0) (start k+d) (size k):ℝ) / size k

/-- The anchored observations at forward rank offset d and at offset zero
differ by at most d / M in total variation, uniformly in the event. -/
theorem anchor_event_shift {α : Type*} (X : ℕ → α) (E : Set α) (k d : ℕ) :
    |eventProb X E k d - eventProb X E k 0| ≤ (d:ℝ) / size k := by
  classical
  let f : ℕ → ℕ := fun j => if X j ∈ E then 1 else 0
  have hf (j : ℕ) : f j ≤ 1 := by unfold f; split_ifs <;> omega
  obtain ⟨h1,h2⟩ := block_reanchor f hf (start k) d (size k)
  let a := block f (start k+d) (size k)
  let b := block f (start k) (size k)
  have h1' : (a:ℝ) ≤ (b:ℝ) + d := by exact_mod_cast h1
  have h2' : (b:ℝ) ≤ (a:ℝ) + d := by exact_mod_cast h2
  change |(a:ℝ) / size k - (b:ℝ) / size k| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (size k) : (0:ℝ) ≤ ↑(size k))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem ties_le_atom (u : ℕ → ℝ → ℝ) (k : ℕ) :
    (ties k:ℝ) / size k ≤ ((anchorLaw u k : Measure ℝ) {0}).toReal := by
  classical
  rw [atom_mass]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [Finset.card_filter, ties, block]
  apply Finset.sum_le_sum
  intro j _
  rw [mark_eq]
  by_cases hi : start k+j+1 < endRank (start k+j)
  · simp only [if_pos hi, gapAt, zero_gap_of_skipped hi, sub_self, ↓reduceIte, le_refl]
  · rw [if_neg hi]
    exact Nat.zero_le _

/-- Only the first gap marginal on the coarse physical blocks is required.
The zero-atom condition is automatic for the forward gap of a simple
locally finite Palm configuration with a next point. -/
theorem coarse_probe_of_anchored_law {u : ℕ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    (hw : Tendsto (anchorLaw u) atTop (𝓝 μ)) (h0 : (μ : Measure ℝ) {0} = 0) :
    CoarseProbeBudget := by
  let a := fun k => (anchorLaw u k : Measure ℝ) {0}
  have hup : limsup a atTop ≤ (0 : ℝ≥0∞) := by
    simpa only [a, h0] using
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hw (isClosed_singleton (x := (0 : ℝ)))
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (show 0 ≤ liminf a atTop from bot_le) hup
  have hr := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp ha
  simp only [Function.comp_def, a, ENNReal.toReal_zero] at hr
  apply coarse_probe_iff_ties.mpr
  intro ε he
  filter_upwards [hr.eventually (gt_mem_nhds he)] with k hk
  by_cases h : size k = 0
  · simp [ties, block, h]
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mp
    ((ties_le_atom u k).trans hk.le)

private theorem support_eq (T : ℝ) : actualOrdinateSupport T = distinctOrdinates T := by
  classical
  change Finset.univ.image (copyOrdinate T) = (cutoff T).image Complex.im
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c.1.val,c.1.property,h⟩
  · rintro ⟨ρ,hρ,h⟩
    exact ⟨⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩,h⟩

private theorem distinct_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (distinctOrdinates a).card + N0star a b ≤ (distinctOrdinates b).card := by
  classical
  let s := (cutoff b).filter (fun z => a < z.im ∧ z.re = 1/2)
  have hs : (s : Set ℂ) = zerosIn a b ∩ {ρ : ℂ | ρ.re = 1/2} := by
    ext ρ
    simp only [s, Finset.mem_coe, Finset.mem_filter, mem_cutoff, Set.mem_inter_iff,
      zerosIn, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h,_,hhi⟩,hlo,hr⟩
      exact ⟨⟨h,hlo,hhi⟩,hr⟩
    · rintro ⟨⟨h,hlo,hhi⟩,hr⟩
      exact ⟨⟨h,ha.trans_lt hlo,hhi⟩,hlo,hr⟩
  have hinj : Set.InjOn Complex.im (s : Set ℂ) := by
    intro x hx y hy hxy
    rw [hs] at hx hy
    exact Complex.ext (hx.2.trans hy.2.symm) hxy
  have hd : Disjoint (distinctOrdinates a) (s.image Complex.im) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ht'
    have hgt : a < z.im := (Finset.mem_filter.mp hz).2.1
    exact hgt.not_ge (he ▸ (mem_cutoff.mp hρ).2.2)
  rw [N0star, ← hs, Set.ncard_coe_finset, ← Finset.card_image_of_injOn hinj,
    ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  refine Finset.union_subset (Finset.image_subset_image ?_)
    (Finset.image_subset_image (Finset.filter_subset _ _))
  intro z hz
  obtain ⟨h,hlo,hhi⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨h,hlo,hhi.trans hab⟩

theorem ties_add_critical_le_size (k : ℕ) :
    ties k + N0star ((2:ℝ)^k) ((2:ℝ)^(k+1)) ≤ size k := by
  have ha := distinct_add (a:=(2:ℝ)^k) (by positivity) (pow_le_next k)
  have h₁ := zeroInteriorGapCount_add_support ((2:ℝ)^k)
  have h₂ := zeroInteriorGapCount_add_support ((2:ℝ)^(k+1))
  rw [support_eq] at h₁ h₂
  have h := size_add_start k
  unfold start at h
  have hb := (dyadic_loss k).2
  omega

theorem eventual_dyadic_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (ties k:ℝ) ≤ (1-ThmD.HD 1+ε) * size k := by
  obtain ⟨T₀,h₀⟩ := ThmD.thmD₀ ε he
  filter_upwards [geom_top.eventually (eventually_ge_atTop T₀)] with k hk
  have hp := h₀ _ hk
  rw [show 2 * (2:ℝ)^k = (2:ℝ)^(k+1) by rw [pow_succ, mul_comm]] at hp
  have ht : (ties k:ℝ) + N0star ((2:ℝ)^k) ((2:ℝ)^(k+1)) ≤ size k :=
    by exact_mod_cast ties_add_critical_le_size k
  change (ThmD.HD 1 - ε) * (size k:ℝ) ≤ _ at hp
  linarith

/-- The unconditional constant inherited from the distinct critical proportion.
There is no vanishing assertion here. -/
theorem eventual_anchor_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, anchoredLoss T ≤ 1 - ThmD.HD 1 + ε := by
  obtain ⟨T₀,h₀⟩ := montgomeryTaylor_distinctCriticalProportion.distinct_ordinates ε hε
  filter_upwards [eventually_ge_atTop T₀, count_large 0] with T hT hN
  have hx := zeroInteriorGapCount_add_support T
  rw [support_eq] at hx
  have hs : (zeroInteriorGapCount T:ℝ) + (distinctOrdinates T).card = Ncount 0 T := by
    exact_mod_cast hx
  rw [anchoredLoss_eq, div_le_iff₀ hN]
  linarith [h₀ T hT]

theorem eventual_band_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ z, (bandTies T z:ℝ) / Ncount 0 T ≤ 1 - ThmD.HD 1 + ε := by
  filter_upwards [eventual_anchor_bound hε] with T hT z
  apply le_trans _ hT
  unfold anchoredLoss
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast bandTies_le_excess T z

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.dyadic_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_loss

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.coarse_probe_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_probe_iff_simple

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.coarse_probe_iff_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_probe_iff_band

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.eventual_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_band_bound

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.coarse_probe_of_anchored_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_probe_of_anchored_law

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.anchor_event_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchor_event_shift

end RiemannResearch.Analysis.AnchoredPrimeStopLoss
