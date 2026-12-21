import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The multiplicity histogram from sliding vertical windows

Count all copies of actual nontrivial zeta zeros in (t,t+h], even when t+h
exceeds the cutoff on starts. For a fixed cutoff and small positive h, the
volume of any layer excluding zero is exactly h times a finite cardinality.
The global criterion uses conjugation and reflection via the actual collision
theorems. It does not assume pair correlation or any gap conjecture.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal

namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Window occupancies with analytic multiplicity, open on the left. -/
def delta (h t : ℝ) : ℕ := Ncount 0 (t + h) - Ncount 0 t

def layer (T h : ℝ) (P : ℕ → Prop) : Set ℝ := {t | t ∈ Icc 0 T ∧ P (delta h t)}

/-- Bad starts, including the possible start t = T. -/
def V (T h : ℝ) : Set ℝ := layer T h (2 ≤ ·)

def sites (T : ℝ) (P : ℕ → Prop) : Finset ℝ := by
  classical
  exact (actualOrdinateSupport T).filter fun y => P (actualOrdinateMultiplicity T y)

theorem mem_sites {T y : ℝ} {P : ℕ → Prop} :
    y ∈ sites T P ↔ y ∈ actualOrdinateSupport T ∧ P (actualOrdinateMultiplicity T y) := by
  classical
  simp only [sites, Finset.mem_filter]

/-- Count distinct bad ordinates once each, irrespective of their multiplicity. -/
def bad (T : ℝ) : ℕ := (sites T (2 ≤ ·)).card

theorem cutoff_mono {s t : ℝ} (hst : s ≤ t) : cutoff s ⊆ cutoff t := by
  intro z hz
  obtain ⟨hz, hp, hl⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨hz, hp, hl.trans hst⟩

theorem copies_count {U t : ℝ} (htu : cutoff t ⊆ cutoff U) :
    Ncount 0 t = (Finset.univ.filter (fun c : Copies U => copyOrdinate U c ≤ t)).card := by
  classical
  have he : cutoff t = (cutoff U).filter fun z => z.im ≤ t := by
    ext z
    rw [Finset.mem_filter]
    exact ⟨fun hz => ⟨htu hz, (mem_cutoff.mp hz).2.2⟩, fun ⟨hz, hl⟩ =>
      mem_cutoff.mpr ⟨(mem_cutoff.mp hz).1, (mem_cutoff.mp hz).2.1, hl⟩⟩
  rw [count_eq_sum, he, Finset.sum_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Copies, copyOrdinate, Fintype.sum_sigma, ← Finset.sum_attach (cutoff U)
    (fun z => if z.im ≤ t then zeroMult z else 0)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.val.im ≤ t <;> simp [hz]

theorem delta_eq_card {U h t : ℝ} (hh : 0 ≤ h) (hU : cutoff (t + h) ⊆ cutoff U) :
    delta h t = (Finset.univ.filter (fun c : Copies U =>
      t ∈ Ico (copyOrdinate U c - h) (copyOrdinate U c))).card := by
  classical
  have hs : (Finset.univ.filter fun c : Copies U => copyOrdinate U c ≤ t) ⊆
      Finset.univ.filter fun c : Copies U => copyOrdinate U c ≤ t + h := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.trans
      (le_add_of_nonneg_right hh)⟩
  rw [delta, copies_count hU, copies_count ((cutoff_mono (le_add_of_nonneg_right hh)).trans hU),
    ← Finset.card_sdiff_of_subset hs]
  congr 1
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
    mem_Ico, sub_le_iff_le_add]

theorem support_bounds {T y : ℝ} (hy : y ∈ actualOrdinateSupport T) : 0 < y ∧ y ≤ T := by
  classical
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
  exact (mem_cutoff.mp c.1.2).2

theorem multiplicity_pos_at {T y : ℝ} (hy : y ∈ actualOrdinateSupport T) :
    0 < actualOrdinateMultiplicity T y := by
  classical
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- The cutoff on starts has a right buffer, and distinct ordinates
through T are separated by at least the window width. -/
structure Fine (T h : ℝ) : Prop where
  pos : 0 < h
  buffer : cutoff (T + h) ⊆ cutoff T
  left : ∀ y ∈ actualOrdinateSupport T, h ≤ y
  gap : ∀ x ∈ actualOrdinateSupport T, ∀ y ∈ actualOrdinateSupport T, x < y → h ≤ y - x

theorem small {r : ℝ} (hr : 0 < r) : ∀ᶠ h : ℝ in 𝓝[>] 0, h < r :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)

theorem eventually_fine (T : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Fine T h := by
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ cutoff (T + 1), T < z.im → h < z.im - T := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases hz : T < z.im
    · exact (small (sub_pos.mpr hz)).mono fun _ hs _ => hs
    · exact Eventually.of_forall fun _ he => (hz he).elim
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ actualOrdinateSupport T, h ≤ y := by
    apply (eventually_all_finset _).mpr
    intro y hy
    exact (small (support_bounds hy).1).mono fun _ hs => hs.le
  have hg : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ actualOrdinateSupport T,
      ∀ y ∈ actualOrdinateSupport T, x < y → h ≤ y - x := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    by_cases hxy : x < y
    · exact (small (sub_pos.mpr hxy)).mono fun _ hs _ => hs.le
    · exact Eventually.of_forall fun _ he => (hxy he).elim
  filter_upwards [self_mem_nhdsWithin, small zero_lt_one, hb, hl, hg] with h hh h1 hbuf hl' hg'
  refine ⟨hh, ?_, hl', hg'⟩
  intro z hz
  obtain ⟨hz', hp, hu⟩ := mem_cutoff.mp hz
  refine mem_cutoff.mpr ⟨hz', hp, ?_⟩
  by_contra! he
  have h' := hbuf z (cutoff_mono (show T + h ≤ T + 1 by linarith) hz) he
  linarith

theorem Fine.unique {T h x y t : ℝ} (f : Fine T h)
    (hx : x ∈ actualOrdinateSupport T) (hy : y ∈ actualOrdinateSupport T)
    (hxt : t ∈ Ico (x - h) x) (hyt : t ∈ Ico (y - h) y) : x = y := by
  obtain ⟨h1,h2⟩ := hxt
  obtain ⟨h3,h4⟩ := hyt
  rcases lt_trichotomy x y with hxy|he|hyx
  · linarith [f.gap x hx y hy hxy]
  · exact he
  · linarith [f.gap y hy x hx hyx]

theorem Fine.delta_at {T h y t : ℝ} (f : Fine T h)
    (hy : y ∈ actualOrdinateSupport T) (ht : t ∈ Ico (y - h) y) :
    delta h t = actualOrdinateMultiplicity T y := by
  classical
  have hle := ht.2.le.trans (support_bounds hy).2
  rw [delta_eq_card f.pos.le ((cutoff_mono (add_le_add_left hle h)).trans f.buffer)]
  unfold actualOrdinateMultiplicity OrdinateCollisionCertificate.ordinateMultiplicity
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hc => f.unique (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩) hy hc ht
  · intro hc
    rwa [hc]

theorem Fine.layer_eq {T h : ℝ} (f : Fine T h) {P : ℕ → Prop} (hp : ¬ P 0) :
    layer T h P = ⋃ y ∈ sites T P, Ico (y - h) y := by
  classical
  ext t
  simp only [layer, mem_ofPred_eq, mem_iUnion, sites, Finset.mem_filter]
  constructor
  · rintro ⟨ht,hp'⟩
    have hpos : 0 < delta h t := Nat.pos_of_ne_zero fun he => hp (he ▸ hp')
    rw [delta_eq_card f.pos.le ((cutoff_mono (add_le_add_left ht.2 h)).trans f.buffer)] at hpos
    obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
    have hit := (Finset.mem_filter.mp hc).2
    have hy : copyOrdinate T c ∈ actualOrdinateSupport T :=
      Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    rw [f.delta_at hy hit] at hp'
    exact ⟨_, ⟨hy,hp'⟩, hit⟩
  · rintro ⟨y,⟨hy,hp'⟩,ht⟩
    rw [f.delta_at hy ht]
    exact ⟨⟨(sub_nonneg.mpr (f.left y hy)).trans ht.1,
      ht.2.le.trans (support_bounds hy).2⟩, hp'⟩

/-- The full histogram, with a common small-width range for all layers. -/
theorem Fine.volume_layer {T h : ℝ} (f : Fine T h) {P : ℕ → Prop} (hp : ¬ P 0) :
    volume.real (layer T h P) = (sites T P).card * h := by
  classical
  have hd : (↑(sites T P) : Set ℝ).PairwiseDisjoint (fun y => Ico (y - h) y) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro t hxt hyt
    exact hne (f.unique (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxt hyt)
  rw [measureReal_def, f.layer_eq hp, measure_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  simp [Real.volume_Ico, sub_sub_cancel, nsmul_eq_mul, ENNReal.toReal_mul, f.pos.le]

theorem volume_exact (T : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, volume.real (V T h) = (bad T : ℝ) * h :=
  (eventually_fine T).mono fun _ f => f.volume_layer (P := (2 ≤ ·)) (by decide)

theorem V_mono {S T : ℝ} (hst : S ≤ T) (h : ℝ) : V S h ⊆ V T h :=
  fun _ ht => ⟨⟨ht.1.1,ht.1.2.trans hst⟩,ht.2⟩

theorem V_finite (T h : ℝ) : volume (V T h) ≠ ∞ :=
  (measure_mono (show V T h ⊆ Icc 0 T from fun _ ht => ht.1)).trans_lt
    (by simp [Real.volume_Icc]) |>.ne

theorem bad_eq_zero_iff (T : ℝ) :
    bad T = 0 ↔ ∀ z ∈ cutoff T, z.re = 1 / 2 ∧ zeroMult z = 1 := by
  classical
  rw [← copyOrdinate_injective_iff, bad, Finset.card_eq_zero]
  constructor
  · intro he c d hcd
    by_contra hn
    have hd : 1 < actualOrdinateMultiplicity T (copyOrdinate T c) :=
      Finset.one_lt_card.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm⟩, hn⟩
    have hc : copyOrdinate T c ∈ sites T (2 ≤ ·) := mem_sites.mpr
      ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hd⟩
    simp [he] at hc
  · intro hi
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hm : 1 < actualOrdinateMultiplicity T y := (mem_sites.mp hy).2
    obtain ⟨c,hc,d,hd,hne⟩ := Finset.one_lt_card.mp hm
    exact hne (hi ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm))

theorem Fine.empty_of_zero {T h : ℝ} (f : Fine T h) (hz : bad T = 0) : V T h = ∅ := by
  have he : sites T (2 ≤ ·) = ∅ := Finset.card_eq_zero.mp hz
  rw [V, f.layer_eq (by decide), he]
  simp

theorem Fine.lt_iff {T h : ℝ} (f : Fine T h) :
    volume.real (V T h) < h ↔ bad T = 0 := by
  rw [V, f.volume_layer (by decide)]
  change (bad T : ℝ) * h < h ↔ _
  constructor
  · intro hu
    by_contra he
    have hn : (1 : ℝ) ≤ bad T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    exact (not_le.mpr hu) (le_mul_of_one_le_left f.pos.le hn)
  · intro he
    simpa [he] using f.pos

/-- Only one sequence of pairs (T,h) is needed. There is no uniform
lower bound on gaps in this formulation. -/
def Cofinal : Prop :=
  ∀ A ε : ℝ, 0 < ε → ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h < ε ∧ volume.real (V T h) < h

theorem cofinal_iff :
    Cofinal ↔ RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro hv A
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (show {h | Fine A h} ∈ 𝓝[>] (0:ℝ) from eventually_fine A)
    obtain ⟨T,h,ha,hp,hu,hv'⟩ := hv A ε hε
    have f : Fine A h := hsub ⟨Metric.mem_ball.mpr
      (by rwa [Real.dist_eq, sub_zero, abs_of_pos hp]), hp⟩
    exact (bad_eq_zero_iff A).mp (f.lt_iff.mp
      ((measureReal_mono (V_mono ha h) (V_finite T h)).trans_lt hv'))
  · intro hall A ε hε
    obtain ⟨h, f, hl⟩ := ((eventually_fine A).and (small hε)).exists
    exact ⟨A,h,le_rfl,f.pos,hl,f.lt_iff.mpr ((bad_eq_zero_iff A).mpr (hall A))⟩

/-- A priori spacing of all labelled copies is also a finite certificate.
A window of length exactly the spacing cannot contain both endpoints. -/
theorem empty_of_spacing {T U h : ℝ} (hh : 0 ≤ h) (hu : T + h ≤ U)
    (gap : ∀ c d : Copies U, c ≠ d → h ≤ |copyOrdinate U c - copyOrdinate U d|) :
    V T h = ∅ := by
  classical
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨ht,hd⟩
  rw [delta_eq_card hh (cutoff_mono ((add_le_add_left ht.2 h).trans hu))] at hd
  obtain ⟨c,hc,d,hd',hne⟩ := Finset.one_lt_card.mp hd
  obtain ⟨hc1,hc2⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨hd1,hd2⟩ := (Finset.mem_filter.mp hd').2
  exact (not_lt.mpr (gap c d hne)) (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- info: 'RiemannResearch.Analysis.VerticalWindows.Fine.volume_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fine.volume_layer

/-- info: 'RiemannResearch.Analysis.VerticalWindows.cofinal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_iff

/-- info: 'RiemannResearch.Analysis.VerticalWindows.empty_of_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_of_spacing

end RiemannResearch.Analysis.VerticalWindows
