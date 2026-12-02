/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.PrimeWindowCollisionStrip
import RiemannResearch.Analysis.ZeroDPPMontgomery

/-!
# Zero consecutive gaps in a moving horizontal band

A run of m occurrences at one ordinate contributes m−1 zero consecutive
gaps. The simple critical count counts a simple zero on the critical line
even when an off-line reflected pair occupies its ordinate. The finite
bounds below retain this distinction. The moving-band price comes from
the Gabriel–Littlewood density estimate in `ActualInghamMovingBand`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualMontgomeryExceptionalPairs
open OrdinateCollisionCertificate ZeroDPPCorrelation

open scoped Classical in
/-- The number of adjacent ties in the chronologically sorted retained labels. -/
def retainedZeroGapCount (T : ℝ) (s : Finset (Copies T)) : ℕ :=
  s.card - (s.image (copyOrdinate T)).card

/-- The zero-gap count on all occurrences recovers the chronological statistic. -/
theorem retainedZeroGapCount_univ (T : ℝ) :
    retainedZeroGapCount T Finset.univ = zeroInteriorGapCount T := by
  classical
  have h := zeroInteriorGapCount_add_support T
  change zeroInteriorGapCount T + (Finset.univ.image (copyOrdinate T)).card = _ at h
  rw [retainedZeroGapCount, Finset.card_univ, card_copies]
  omega

/-- Deleting K labels destroys at most K adjacent ties. -/
theorem retainedZeroGapCount_deletion (T : ℝ) (s : Finset (Copies T)) :
    retainedZeroGapCount T s ≤ zeroInteriorGapCount T ∧
    zeroInteriorGapCount T ≤ retainedZeroGapCount T s + (Finset.univ \ s).card := by
  classical
  let f := copyOrdinate T
  let e := (Finset.univ : Finset (Copies T)) \ s
  have hsc : e.card + s.card = Ncount 0 T := by
    rw [← card_copies, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hfull : actualOrdinateSupport T = s.image f ∪ e.image f := by
    change Finset.univ.image f = _
    rw [← Finset.image_union]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [e,hi]
  have hsup := zeroInteriorGapCount_add_support T
  have hlo : (s.image f).card ≤ (actualOrdinateSupport T).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
  have hhi : (actualOrdinateSupport T).card ≤ (s.image f).card + e.card := by
    rw [hfull]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hc : (s.image f).card ≤ s.card := Finset.card_image_le
  change s.card - (s.image f).card ≤ _ ∧ _ ≤ s.card - (s.image f).card + e.card
  omega

private theorem full_zeroGap_le_defect (T : ℝ) :
    zeroInteriorGapCount T ≤ Ncount 0 T - simpleCriticalCount T := by
  have h := (logarithmic_cutoffVacancy_sandwich T).1
  rw [RiemannResearch.Probability.DPP.ZeroOrdinateInfinite.logarithmic_cutoff_vacancy] at h
  have hle : simpleCriticalCount T ≤ (actualOrdinateSupport T).card := by
    exact_mod_cast (show (simpleCriticalCount T : ℝ) ≤ ((actualOrdinateSupport T).card : ℝ) by
      linarith)
  have he := zeroInteriorGapCount_add_support T
  omega

/-- Reflection and multiplicity provide a second retained label for each
exceptional zero in the symmetric band, including its boundary. -/
private theorem band_companion (T x : ℝ) (c : Copies T) (hc : c ∈ centralStrip T x)
    (hbad : c ∉ simpleCriticalCopies T) :
    ∃ d ∈ centralStrip T x, c ≠ d ∧ copyOrdinate T c = copyOrdinate T d := by
  classical
  have hmark : mark T c ≤ x := (Finset.mem_filter.mp hc).2
  by_cases hline : c.1.1.re = 1/2
  · have hpos := multiplicity_pos c.1.2
    have hm : zeroMult c.1.1 ≠ 1 := fun h =>
      hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hline, h⟩)
    have htwo : 1 < zeroMult c.1.1 := by omega
    by_cases hzero : c.2.val = 0
    · let d : Copies T := ⟨c.1, ⟨1, htwo⟩⟩
      refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmark⟩, ?_, rfl⟩
      intro he
      have hv := congrArg (fun i : Copies T => i.2.val) he
      change c.2.val = 1 at hv
      omega
    · let d : Copies T := ⟨c.1, ⟨0, hpos⟩⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmark⟩,
        fun he => hzero (congrArg (fun i : Copies T => i.2.val) he), rfl⟩
  · let d : Copies T :=
      ⟨⟨reflect c.1.1, reflect_mem c.1.2⟩, ⟨0, multiplicity_pos (reflect_mem c.1.2)⟩⟩
    have hd : mark T d = mark T c := by
      change Real.log T * |(reflect c.1.1).re - 1/2| = Real.log T * |c.1.1.re-1/2|
      rw [reflect_re, show 1 - c.1.1.re - 1/2 = -(c.1.1.re-1/2) by ring, abs_neg]
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans_le hmark⟩,
      ?_, (reflect_im _).symm⟩
    intro he
    have hr := congrArg (fun i : Copies T => i.1.1.re) he
    change c.1.1.re = (reflect c.1.1).re at hr
    rw [reflect_re] at hr
    exact hline (by linarith)

/-- Each occupied retained ordinate contributes at most twice its zero-gap
count to the exceptional labels when each exception has a retained companion. -/
private theorem exceptional_retained_le_twice_gaps (T : ℝ) (s : Finset (Copies T))
    (hp : ∀ c ∈ s, c ∉ simpleCriticalCopies T →
      ∃ d ∈ s, c ≠ d ∧ copyOrdinate T c = copyOrdinate T d) :
    (s \ simpleCriticalCopies T).card ≤ 2 * retainedZeroGapCount T s := by
  classical
  let f := copyOrdinate T
  let b := s \ simpleCriticalCopies T
  let I := s.image f
  let M (τ : ℝ) := (s.filter fun c => f c = τ).card
  let B (τ : ℝ) := (b.filter fun c => f c = τ).card
  have hsub : b ⊆ s := Finset.sdiff_subset
  have hb : b.card ≤ ∑ τ ∈ I, B τ := by
    apply (Finset.card_eq_sum_card_image f b).le.trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hsub) (by intros; omega)
  have hs : s.card = ∑ τ ∈ I, M τ := Finset.card_eq_sum_card_image f s
  have hrow (τ : ℝ) (hτ : τ ∈ I) : B τ + 2 ≤ 2 * M τ := by
    have hbm : B τ ≤ M τ := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp hτ
    have hpos : 0 < M τ := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hit⟩⟩
    by_cases hz : B τ = 0
    · omega
    · obtain ⟨c,hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      have hc' := Finset.mem_filter.mp hc
      have hcb := Finset.mem_sdiff.mp hc'.1
      obtain ⟨d,hd,hne,he⟩ := hp c hcb.1 hcb.2
      have hpair : ({c,d} : Finset (Copies T)) ⊆ s.filter (fun i => f i = τ) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_filter.mpr ⟨hcb.1,hc'.2⟩
        · obtain rfl := Finset.mem_singleton.mp hv
          exact Finset.mem_filter.mpr ⟨hd,he.symm.trans hc'.2⟩
      have htwo : 2 ≤ M τ := by simpa [M,hne] using Finset.card_le_card hpair
      omega
  have ha : b.card + 2*I.card ≤ 2*s.card := by
    calc
      _ ≤ (∑ τ ∈ I, B τ) + 2*I.card := Nat.add_le_add_right hb _
      _ = ∑ τ ∈ I, (B τ + 2) := by simp [Finset.sum_add_distrib,Nat.mul_comm]
      _ ≤ ∑ τ ∈ I, 2*M τ := Finset.sum_le_sum hrow
      _ = _ := by rw [← Finset.mul_sum,← hs]
  change b.card ≤ 2*(s.card-I.card)
  omega

/-- For the symmetric retained strip the upper bound pays once per removed
occurrence. D counts all off-line copies and all nonsimple critical copies. -/
theorem retainedZeroGapCount_defect_bounds (T x : ℝ) :
    retainedZeroGapCount T (centralStrip T x) ≤ Ncount 0 T - simpleCriticalCount T ∧
    Ncount 0 T - simpleCriticalCount T ≤ 2 * retainedZeroGapCount T (centralStrip T x) +
      (Finset.univ \ centralStrip T x).card := by
  classical
  let s := centralStrip T x
  let G := simpleCriticalCopies T
  let E := (Finset.univ : Finset (Copies T)) \ s
  have hB : (Finset.univ \ G).card + simpleCriticalCount T = Ncount 0 T := by
    rw [← card_copies, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hsub : (Finset.univ \ G) ⊆ (s \ G) ∪ E := by
    intro c hc
    by_cases hc' : c ∈ s
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc',(Finset.mem_sdiff.mp hc).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc'⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgood := exceptional_retained_le_twice_gaps T s (band_companion T x)
  refine ⟨(retainedZeroGapCount_deletion T s).1.trans (full_zeroGap_le_defect T), ?_⟩
  change _ ≤ 2*retainedZeroGapCount T s + E.card
  change (s \ G).card ≤ 2 * retainedZeroGapCount T s at hgood
  omega

private theorem normalized_retainedZeroGap_bounds (x : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop,
      (retainedZeroGapCount T (centralStrip T (x T)) : ℝ) / (Ncount 0 T : ℝ) ≤
        1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ) ∧
      1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ) ≤
        2*((retainedZeroGapCount T (centralStrip T (x T)) : ℝ) / (Ncount 0 T : ℝ)) +
        ((Finset.univ \ centralStrip T (x T)).card : ℝ) / (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_count_pos] with T ht
  have hN : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr ht
  have he := retainedZeroGapCount_defect_bounds T (x T)
  have hle := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
  have hl : (retainedZeroGapCount T (centralStrip T (x T)) : ℝ) ≤
    (Ncount 0 T : ℝ) - simpleCriticalCount T := by
    have hh := Nat.cast_le (α := ℝ).mpr he.1
    simpa only [Nat.cast_sub hle] using hh
  have hu : (Ncount 0 T : ℝ) - simpleCriticalCount T ≤
    2*(retainedZeroGapCount T (centralStrip T (x T)) : ℝ) + (Finset.univ \ centralStrip T (x T)).card := by
    have hh := Nat.cast_le (α := ℝ).mpr he.2
    simpa only [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh
  have h1 := div_le_div_of_nonneg_right hl hN.le
  have h2 := div_le_div_of_nonneg_right hu hN.le
  simp only [sub_div,div_self hN.ne',mul_div_assoc,add_div] at h1 h2
  exact ⟨h1,h2⟩

/-- Density one of simple critical zeros is equivalent to a vanishing number
of exact adjacent ties per occurrence inside the Ingham band, for every
diverging margin g. Horizontal boundary labels are retained. -/
theorem simpleCritical_density_iff_ingham_zeroGapCount (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ => (retainedZeroGapCount T
      (centralStrip T (Real.log T * (inghamDensityBandEdge T (g T)-1/2))) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  classical
  let x := fun T => Real.log T * (inghamDensityBandEdge T (g T)-1/2)
  let z := fun T => (retainedZeroGapCount T (centralStrip T (x T)) : ℝ) / (Ncount 0 T : ℝ)
  let k := fun T => ((Finset.univ \ centralStrip T (x T)).card : ℝ) / (Ncount 0 T : ℝ)
  let d := fun T => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)
  have hk : Tendsto k atTop (𝓝 0) := by
    have hbound := (tendsto_inclusiveFraction_inghamDensityBandEdge g hg).const_mul (2:ℝ)
    simp only [mul_zero] at hbound
    apply squeeze_zero' (Eventually.of_forall fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hbound
    filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hg.eventually_ge_atTop 0] with T ht hl hgT
    let r := inghamDensityBandEdge T (g T)-1/2
    have hr : 0 ≤ r := by
      dsimp [r,inghamDensityBandEdge]
      rw [add_sub_cancel_left]
      exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl))
        (mul_nonneg (by norm_num) hgT)) (Real.log_pos ht).le
    change ((Finset.univ \ centralStrip T (Real.log T * r)).card : ℝ) / _ ≤ _
    rw [horizontal_strip_outside_card ht r, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he : 1/2 + r = inghamDensityBandEdge T (g T) := by dsimp [r]; ring
    simpa only [he] using strictTail_le_twice_inclusive T r hr
  have hs : ∀ᶠ T : ℝ in atTop, z T ≤ d T ∧ d T ≤ 2*z T+k T := normalized_retainedZeroGap_bounds x
  constructor
  · intro h
    have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using (tendsto_const_nhds (x := (1:ℝ))).sub h
    exact squeeze_zero' (Eventually.of_forall fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hs.mono fun _ h => h.1) hd
  · intro hz
    change Tendsto z atTop (𝓝 0) at hz
    have hupper : Tendsto (fun T => 2*z T + k T) atTop (𝓝 0) := by simpa using (hz.const_mul (2:ℝ)).add hk
    have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hupper
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
    simpa [d] using (tendsto_const_nhds (x := (1:ℝ))).sub hd

/-- A uniform positive one-logarithm density slope reduces simple critical
density one to exact ties in every fixed microscopic band. The two limits
are taken in order: fix the band, then let the height tend to infinity. -/
theorem simpleCritical_density_iff_fixedSelberg_zeroGapCounts {a : ℝ} (ha : 0 < a)
    (hs : UniformSelbergDensity a) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∀ M : ℕ, 0 < M → Tendsto (fun T : ℝ =>
      (retainedZeroGapCount T (centralStrip T M) : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  classical
  constructor
  · intro h M _
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_self] at hd
    apply squeeze_zero' (Eventually.of_forall fun T =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((normalized_retainedZeroGap_bounds (fun _ => (M:ℝ))).mono fun _ h => h.1) hd
  · intro hb
    obtain ⟨C,_,hC⟩ := eventually_normalized_strictTail_of_uniformSelberg a hs
    have hdecay : Tendsto (fun M : ℕ => C * Real.exp (-(a*(M:ℝ)))) atTop (𝓝 0) := by
      have hn : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop ha)).const_mul C
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M,hM,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (hdecay.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
    filter_upwards [(hb M hM).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      normalized_retainedZeroGap_bounds (fun _ => (M:ℝ)), hC, eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (2*(M:ℝ))] with T hz hbounds htail hT hlog
    have hL : 0 < Real.log T := Real.log_pos hT
    let r := (M:ℝ)/Real.log T
    have hr : r ∈ Icc (0:ℝ) (1/2) :=
      ⟨div_nonneg (Nat.cast_nonneg _) hL.le, (div_le_iff₀ hL).mpr (by linarith)⟩
    have he : Real.log T * r = (M:ℝ) := by dsimp [r]; field_simp
    have hout := horizontal_strip_outside_card hT r
    rw [he] at hout
    have upper := htail r hr
    rw [show -(a*Real.log T)*r = -(a*(M:ℝ)) by dsimp [r]; field_simp] at upper
    rw [← hout] at upper
    have hzero : 0 ≤ (retainedZeroGapCount T (centralStrip T M) : ℝ)/(Ncount 0 T : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hzero,hbounds.1,hbounds.2,upper,hsmall,hz,hε]

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.simpleCritical_density_iff_fixedSelberg_zeroGapCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_density_iff_fixedSelberg_zeroGapCounts

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.retainedZeroGapCount_defect_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedZeroGapCount_defect_bounds

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.simpleCritical_density_iff_ingham_zeroGapCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_density_iff_ingham_zeroGapCount

end RiemannResearch.Analysis.PrimeCountingWindow
