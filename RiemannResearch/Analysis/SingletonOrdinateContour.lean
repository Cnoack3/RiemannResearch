import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.HMHAdjacentShortfall
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.Analysis.ProjectedOrdinateMultiplicity
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signed contour counts between consecutive singleton ordinates

At an occupied height the horizontal multiplicity includes analytic orders
and all reflected zeros. This is the convention of Goldston, Lee, Schettler
and Suriajaya, Part I, §7 (https://arxiv.org/abs/2503.15449).
We count the half-open interval (a,b]. Both end heights have multiplicity one.
There may be occupied heights strictly between them. The comparison of the
truncated contour increment with two is an open arithmetic estimate for a
general consecutive pair. Its right-edge truncation error is proved below
using the signed interval tail. All other contour edges remain exact.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Total horizontal multiplicity at a height, including every analytic copy. -/
abbrev heightMultiplicity (t : ℝ) : ℕ := actualOrdinateMultiplicity t t

/-- Increasing singleton heights with no *singleton* height strictly between. -/
structure ConsecutiveSingletonHeights (a b : ℝ) : Prop where
  lt : a < b
  left_one : heightMultiplicity a = 1
  right_one : heightMultiplicity b = 1
  interior_ne_one : ∀ t, a < t → t < b → heightMultiplicity t ≠ 1

/-- The occupied interior heights, excluding both endpoint heights. -/
def interiorHeights (a b : ℝ) : Finset ℝ :=
  (actualOrdinateSupport b).filter (fun t => a < t ∧ t < b)

private theorem in_support {T t : ℝ} :
    t ∈ actualOrdinateSupport T ↔ ∃ ρ ∈ cutoff T, ρ.im = t := by
  constructor
  · intro hm
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm
    exact ⟨c.1.1, c.1.2, hc⟩
  · rintro ⟨ρ, hm, ht⟩
    let c : Copies T := ⟨⟨ρ, hm⟩, ⟨0, multiplicity_pos hm⟩⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ht⟩

private theorem support_at_smaller {a b t : ℝ} (hab : a ≤ b) :
    t ∈ actualOrdinateSupport a ↔ t ∈ actualOrdinateSupport b ∧ t ≤ a := by
  constructor
  · intro hm
    obtain ⟨ρ, hz, rfl⟩ := in_support.mp hm
    obtain ⟨hzero, hpos, hle⟩ := mem_cutoff.mp hz
    exact ⟨in_support.mpr ⟨ρ, mem_cutoff.mpr ⟨hzero, hpos, hle.trans hab⟩, rfl⟩, hle⟩
  · rintro ⟨hm, ht⟩
    obtain ⟨ρ, hz, rfl⟩ := in_support.mp hm
    exact in_support.mpr ⟨ρ, mem_cutoff.mpr ⟨(mem_cutoff.mp hz).1, (mem_cutoff.mp hz).2.1, ht⟩, rfl⟩

private theorem multiplicity_at_height {T t : ℝ} (ht : t ≤ T) :
    actualOrdinateMultiplicity T t = heightMultiplicity t := by
  rw [heightMultiplicity, actualOrdinateMultiplicity_eq_height_sum,
    actualOrdinateMultiplicity_eq_height_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext ρ
  simp only [Finset.mem_filter, mem_cutoff]
  constructor
  · rintro ⟨⟨hz, hp, _⟩, he⟩
    exact ⟨⟨hz, hp, he.le⟩, he⟩
  · rintro ⟨⟨hz, hp, hl⟩, he⟩
    exact ⟨⟨hz, hp, hl.trans ht⟩, he⟩

private theorem support_iff_pos {T t : ℝ} :
    t ∈ actualOrdinateSupport T ↔ 0 < actualOrdinateMultiplicity T t := by
  simp only [actualOrdinateSupport, OrdinateCollisionCertificate.ordinateSupport,
    actualOrdinateMultiplicity, OrdinateCollisionCertificate.ordinateMultiplicity,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.card_pos, Finset.filter_nonempty_iff]

private theorem support_weight {T t : ℝ} (ht : t ∈ actualOrdinateSupport T) :
    actualOrdinateMultiplicity T t = heightMultiplicity t := by
  obtain ⟨ρ, hz, rfl⟩ := in_support.mp ht
  exact multiplicity_at_height (mem_cutoff.mp hz).2.2

private theorem count_as_heights (T : ℝ) :
    Ncount 0 T = ∑ t ∈ actualOrdinateSupport T, heightMultiplicity t := by
  rw [actualCount_eq_sum_ordinateMultiplicity]
  exact Finset.sum_congr rfl fun _ ht => support_weight ht

private theorem excess_as_heights (T : ℝ) :
    actualCollision T - Ncount 0 T =
      ∑ t ∈ actualOrdinateSupport T, heightMultiplicity t * (heightMultiplicity t - 1) := by
  rw [actualCollision_eq_count_add_excess, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ ht => by rw [support_weight ht]

private theorem split_heights {a b : ℝ} (h : ConsecutiveSingletonHeights a b) (f : ℝ → ℕ) :
    ∑ t ∈ actualOrdinateSupport b, f t =
      (∑ t ∈ actualOrdinateSupport a, f t) + f b + ∑ t ∈ interiorHeights a b, f t := by
  have hb : b ∈ actualOrdinateSupport b := support_iff_pos.mpr (by
    change 0 < heightMultiplicity b
    rw [h.right_one]
    decide)
  have hsub : actualOrdinateSupport a ⊆ actualOrdinateSupport b :=
    fun _ ht => ((support_at_smaller h.lt.le).mp ht).1
  have hset : actualOrdinateSupport b \ actualOrdinateSupport a =
      insert b (interiorHeights a b) := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_insert, interiorHeights, Finset.mem_filter,
      support_at_smaller (t := t) h.lt.le]
    constructor
    · rintro ⟨hm, hna⟩
      by_cases he : t = b
      · exact Or.inl he
      · obtain ⟨ρ, hz, heq⟩ := in_support.mp hm
        have hle : t ≤ b := heq ▸ (mem_cutoff.mp hz).2.2
        exact Or.inr ⟨hm, lt_of_not_ge (fun hh => hna ⟨hm, hh⟩), lt_of_le_of_ne hle he⟩
    · rintro (rfl | ⟨hm, hl, _⟩)
      · exact ⟨hb, fun hn => h.lt.not_ge hn.2⟩
      · exact ⟨hm, fun hn => hl.not_ge hn.2⟩
  have hn : b ∉ interiorHeights a b := by simp [interiorHeights]
  have hs := Finset.sum_sdiff (f := f) hsub
  rw [hset, Finset.sum_insert hn] at hs
  omega

/-- Exact inclusive count. The endpoint contributes one and the open interval
retains every other actual occurrence. -/
theorem singletonWindow_count {a b : ℝ} (ha : 0 ≤ a) (h : ConsecutiveSingletonHeights a b) :
    Ncount a b = 1 + ∑ t ∈ interiorHeights a b, heightMultiplicity t := by
  have hs := split_heights h heightMultiplicity
  rw [← count_as_heights, ← count_as_heights, h.right_one, Ncount_add ha h.lt.le] at hs
  omega

/-- Exact equal-height pair excess on (a,b]. Its endpoint contributes zero. -/
theorem singletonWindow_excess {a b : ℝ} (h : ConsecutiveSingletonHeights a b) :
    actualCollision b - Ncount 0 b = (actualCollision a - Ncount 0 a) +
      ∑ t ∈ interiorHeights a b, heightMultiplicity t * (heightMultiplicity t - 1) := by
  simpa only [← excess_as_heights, h.right_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using
    split_heights h (fun t => heightMultiplicity t * (heightMultiplicity t - 1))

private theorem two_le_interior {a b t : ℝ} (h : ConsecutiveSingletonHeights a b)
    (ht : t ∈ interiorHeights a b) : 2 ≤ heightMultiplicity t := by
  obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp ht
  have hp := support_iff_pos.mp hm
  rw [support_weight hm] at hp
  have hn := h.interior_ne_one t hl hr
  omega

/-- One occurrence or at least three. An interior point cannot raise the
inclusive count by only one since it is not a singleton. -/
theorem singletonWindow_count_alternative {a b : ℝ} (ha : 0 ≤ a)
    (h : ConsecutiveSingletonHeights a b) :
    Ncount a b = 1 ∨ 3 ≤ Ncount a b := by
  rw [singletonWindow_count ha h]
  rcases (interiorHeights a b).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · simp [he]
  · have hs := Finset.single_le_sum (f := heightMultiplicity) (fun i _ => Nat.zero_le _) ht
    have htwo := two_le_interior h ht
    omega

/-- One occurrence exactly when the cumulative ordered-pair excess is unchanged. -/
theorem singletonWindow_one_iff_excess_eq {a b : ℝ} (ha : 0 ≤ a)
    (h : ConsecutiveSingletonHeights a b) :
    Ncount a b = 1 ↔ actualCollision b - Ncount 0 b = actualCollision a - Ncount 0 a := by
  rw [singletonWindow_count ha h, singletonWindow_excess h]
  rcases (interiorHeights a b).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · simp [he]
  · have hn := Finset.single_le_sum (f := heightMultiplicity) (fun i _ => Nat.zero_le _) ht
    have hw := Finset.single_le_sum
      (f := fun i => heightMultiplicity i * (heightMultiplicity i - 1))
      (fun i _ => Nat.zero_le _) ht
    have htwo := two_le_interior h ht
    have hwpos := Nat.mul_pos (show 0 < heightMultiplicity t by omega)
      (show 0 < heightMultiplicity t - 1 by omega)
    omega

/-- At every prime cutoff X ≥ 1 the midpoint two separates the possible actual
counts, with all other contour edges retained. No complete spacing law is needed. -/
theorem singletonWindow_truncated_lt_two_iff_one {X : ℕ} (hX : 1 ≤ X)
    {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (ha : A ≤ a)
    (h : ConsecutiveSingletonHeights a b) :
    truncatedPrefix X A b - truncatedPrefix X A a < 2 ↔ Ncount a b = 1 := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpx : 1 < Real.pi * (X : ℝ) := calc
    1 < Real.pi := by linarith [Real.pi_gt_three]
    _ = Real.pi * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hsmall : 1 / (Real.pi * X) < 1 := (div_lt_one (by positivity)).mpr hpx
  have herr := abs_lt.mp ((truncatedPrefix_window_error hX hA hbase ha h.lt.le).trans_lt hsmall)
  constructor
  · intro hread
    rcases singletonWindow_count_alternative (hA.le.trans ha) h with he | he
    · exact he
    · have hn : (3 : ℝ) ≤ (Ncount a b : ℝ) := by exact_mod_cast he
      linarith
  · intro he
    rw [he, Nat.cast_one] at herr
    linarith

/-- A certified upper enclosure for the reading at b and lower enclosure at a
below three after adding the interval tail clears the window and its pair excess. -/
theorem singletonWindow_of_endpoint_bounds {X : ℕ} (hX : 1 ≤ X)
    {A a b l u : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (ha : A ≤ a)
    (h : ConsecutiveSingletonHeights a b)
    (hl : l ≤ truncatedPrefix X A a) (hu : truncatedPrefix X A b ≤ u)
    (hm : u - l + 1 / (Real.pi * X) < 3) :
    Ncount a b < 3 ∧ actualCollision b - Ncount 0 b = actualCollision a - Ncount 0 a := by
  have herr := (abs_le.mp (truncatedPrefix_window_error hX hA hbase ha h.lt.le)).1
  have hnear : (Ncount a b : ℝ) < 3 := by linarith
  have hnat : Ncount a b < 3 := by exact_mod_cast hnear
  rcases singletonWindow_count_alternative (hA.le.trans ha) h with he | he
  · exact ⟨hnat, (singletonWindow_one_iff_excess_eq (hA.le.trans ha) h).mp he⟩
  · omega


/-- A nonsingleton height strictly between two singleton heights lies strictly
inside a consecutive singleton interval. Only finite prefixes are searched. -/
theorem bracket_between_singletons {s t r : ℝ} (hs : heightMultiplicity s = 1)
    (hr : heightMultiplicity r = 1) (hst : s < t) (htr : t < r)
    (ht : heightMultiplicity t ≠ 1) :
    ∃ a b, s ≤ a ∧ a < t ∧ t < b ∧ b ≤ r ∧ ConsecutiveSingletonHeights a b := by
  let good := (actualOrdinateSupport r).filter (fun u => heightMultiplicity u = 1)
  have hmem {u : ℝ} (hu : u ≤ r) (h1 : heightMultiplicity u = 1) : u ∈ good := by
    have hu' : u ∈ actualOrdinateSupport u := support_iff_pos.mpr (by
      change 0 < heightMultiplicity u
      omega)
    exact Finset.mem_filter.mpr ⟨((support_at_smaller hu).mp hu').1, h1⟩
  let L := good.filter (· < t)
  let R := good.filter (t < ·)
  have hsL : s ∈ L := Finset.mem_filter.mpr ⟨hmem (hst.trans htr).le hs, hst⟩
  have hrR : r ∈ R := Finset.mem_filter.mpr ⟨hmem le_rfl hr, htr⟩
  have hlN : L.Nonempty := ⟨s, hsL⟩
  have hrN : R.Nonempty := ⟨r, hrR⟩
  let a := L.max' hlN
  let b := R.min' hrN
  have ham : a ∈ L := L.max'_mem hlN
  have hbm : b ∈ R := R.min'_mem hrN
  have ha' : a ∈ good ∧ a < t := Finset.mem_filter.mp ham
  have hb' : b ∈ good ∧ t < b := Finset.mem_filter.mp hbm
  have hbr : b ≤ r := Finset.min'_le R r hrR
  refine ⟨a, b, Finset.le_max' L s hsL, ha'.2, hb'.2, hbr, ha'.2.trans hb'.2,
    (Finset.mem_filter.mp ha'.1).2, (Finset.mem_filter.mp hb'.1).2, ?_⟩
  intro u hau hub h1
  have hum := hmem (hub.le.trans hbr) h1
  rcases lt_trichotomy u t with hlt | rfl | hgt
  · have hul : u ∈ L := Finset.mem_filter.mpr ⟨hum, hlt⟩
    exact hau.not_ge (Finset.le_max' L u hul)
  · exact ht h1
  · have hur : u ∈ R := Finset.mem_filter.mpr ⟨hum, hgt⟩
    exact hub.not_ge (Finset.min'_le R u hur)


/-- Any eventual simple-critical proportion greater than one third gives
arbitrarily large singleton ordinates. For the external numerical input see
Bui, Conrey and Young, Theorem 1.1, https://doi.org/10.4064/aa150-1-3. -/
theorem cofinal_singletons_of_simpleCritical_lower {q : ℝ} (hq : 1 / 3 < q)
    (hfrac : ∀ᶠ T : ℝ in Filter.atTop, q ≤ (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) :
    ∀ B : ℝ, ∃ r, B < r ∧ heightMultiplicity r = 1 := by
  intro B
  by_contra! h
  have hbound (T : ℝ) (hBT : B ≤ T) :
      singletonOrdinateCount T ≤ (actualOrdinateSupport B).card := by
    unfold singletonOrdinateCount
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hm, h1⟩ := Finset.mem_filter.mp ht
    rw [support_weight hm] at h1
    exact (support_at_smaller hBT).mpr ⟨hm, le_of_not_gt (fun hb => h t hb h1)⟩
  have hs := eventually_singletonOrdinate_proportion_lower hfrac
  have hp : 0 < (3 * q - 1) / 2 := by linarith
  have hz := (tendsto_inv_actualOccurrenceCount).const_mul ((actualOrdinateSupport B).card : ℝ)
  simp only [mul_zero] at hz
  have hm := hz.eventually (gt_mem_nhds hp)
  obtain ⟨T, hBT, hlo, hhi⟩ := ((Filter.eventually_ge_atTop B).and (hs.and hm)).exists
  have hc : (singletonOrdinateCount T : ℝ) ≤ ((actualOrdinateSupport B).card : ℝ) := by
    exact_mod_cast hbound T hBT
  have hh := div_le_div_of_nonneg_right hc (Nat.cast_nonneg (Ncount 0 T))
  simp only [div_eq_mul_inv] at hh hlo
  change ((actualOrdinateSupport B).card : ℝ) * (Ncount 0 T : ℝ)⁻¹ < (3 * q - 1) / 2 at hhi
  linarith

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.cofinal_singletons_of_simpleCritical_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_singletons_of_simpleCritical_lower

/-- Above a clean prefix with a singleton anchor, the uniform contour estimate
is equivalent to the absence of every repeated ordinate. The interval crossing
the verified boundary is included. Cofinality of the singleton heights is
explicit so that the interval statement cannot hold vacuously on a tail. -/
theorem uniform_singletonContour_iff {X : ℕ} (hX : 1 ≤ X) {A s V : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅) (hAs : A ≤ s) (hsV : s ≤ V)
    (hs : heightMultiplicity s = 1)
    (hverified : ∀ t, t ≤ V → heightMultiplicity t ≤ 1)
    (hcofinal : ∀ t : ℝ, ∃ r, t < r ∧ heightMultiplicity r = 1) :
    (∀ a b : ℝ, A ≤ a → V < b → ConsecutiveSingletonHeights a b →
      truncatedPrefix X A b - truncatedPrefix X A a < 2) ↔
      ∀ t : ℝ, heightMultiplicity t ≤ 1 := by
  constructor
  · intro hread t
    by_cases htV : t ≤ V
    · exact hverified t htV
    by_contra! hbad
    obtain ⟨r, hr, h1r⟩ := hcofinal t
    obtain ⟨a, b, hsa, hat, htb, _, hpair⟩ :=
      bracket_between_singletons hs h1r (hsV.trans_lt (lt_of_not_ge htV)) hr (by omega)
    have haa := hAs.trans hsa
    have hone := (singletonWindow_truncated_lt_two_iff_one hX hA hbase haa hpair).mp
      (hread a b haa ((lt_of_not_ge htV).trans htb) hpair)
    have htpos : t ∈ actualOrdinateSupport t := support_iff_pos.mpr (by
      change 0 < heightMultiplicity t
      omega)
    have hmem : t ∈ interiorHeights a b := Finset.mem_filter.mpr
      ⟨((support_at_smaller htb.le).mp htpos).1, hat, htb⟩
    have hsum := Finset.single_le_sum (f := heightMultiplicity) (fun i _ => Nat.zero_le _) hmem
    rw [singletonWindow_count (hA.le.trans haa) hpair] at hone
    omega
  · intro hall a b haa _ hpair
    apply (singletonWindow_truncated_lt_two_iff_one hX hA hbase haa hpair).mpr
    have hnone : interiorHeights a b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro t ht
      have hl := two_le_interior hpair ht
      have hu := hall t
      omega)
    simp [singletonWindow_count (hA.le.trans haa) hpair, hnone]


/-- Global horizontal multiplicity at most one is exactly RH together with
analytic simplicity at positive height. Conjugation supplies the negative half. -/
theorem heightMultiplicity_le_one_iff_RH_and_simple :
    (∀ t : ℝ, heightMultiplicity t ≤ 1) ↔
      RiemannHypothesis ∧ ∀ T : ℝ, ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  have hc : (∀ T : ℝ, ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  constructor
  · intro hall
    have hclean (T : ℝ) : actualCollision T = Ncount 0 T := by
      have he := excess_as_heights T
      have hzero : ∑ t ∈ actualOrdinateSupport T,
          heightMultiplicity t * (heightMultiplicity t - 1) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [Nat.sub_eq_zero_of_le (hall t)]
      have hsum := actualCollision_eq_count_add_excess T
      omega
    have hf T := (actualCollision_eq_count_iff T).mp (hclean T)
    exact ⟨hc.mp (fun T ρ hm => (hf T ρ hm).1), fun T ρ hm => (hf T ρ hm).2⟩
  · rintro ⟨hRH, hsimple⟩ t
    by_contra! hbad
    have hm : t ∈ actualOrdinateSupport t := support_iff_pos.mpr (by
      change 0 < heightMultiplicity t
      omega)
    have hw := Finset.single_le_sum
      (f := fun i => heightMultiplicity i * (heightMultiplicity i - 1))
      (fun i _ => Nat.zero_le _) hm
    have hpos := Nat.mul_pos (show 0 < heightMultiplicity t by omega)
      (show 0 < heightMultiplicity t - 1 by omega)
    have hzero := (actualCollision_eq_count_iff t).mpr
      (fun ρ hρ => ⟨hc.mpr hRH t ρ hρ, hsimple t ρ hρ⟩)
    have he := excess_as_heights t
    omega

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.heightMultiplicity_le_one_iff_RH_and_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heightMultiplicity_le_one_iff_RH_and_simple

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.uniform_singletonContour_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_singletonContour_iff

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_count
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_excess
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_truncated_lt_two_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_truncated_lt_two_iff_one
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_of_endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_of_endpoint_bounds

end RiemannResearch.Analysis.PrimeCountingWindow
