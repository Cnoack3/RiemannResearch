import RiemannResearch.RH.ParetoGramProfile
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-!
# The horizontal doubling distribution on a compact interval

Source: user-provided argument for the width spectrum. This extends the interval
cover in ParetoGramWidth. An additive error in each radius also covers a peak
exactly equal to the threshold. No spacing assumption is used.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.GramTransport.Spectrum

variable {A B a c h : ℝ}

/-- Both endpoints are retained. The slightly enlarged lower cutoff in
`zerosIn` avoids dropping a zero at the left endpoint. -/
def sites (A B : ℝ) : Finset ℝ :=
  (((zerosIn_finite (A-1) B).toFinset).image Complex.im).filter
    fun t => t ∈ Icc A B ∧ 0 < orderAt t

theorem mem_sites : a ∈ sites A B ↔ a ∈ Icc A B ∧ 0 < orderAt a := by
  rw [sites, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hz : riemannZeta (point a 0) = 0 := by
    by_contra hn
    have h₀ := (analyticAt_riemannZeta (point_ne_one a)).analyticOrderAt_eq_zero.mpr hn
    have hp := h.2
    simp [orderAt, zeroMult, h₀] at hp
  have hm : point a 0 ∈ zerosIn (A-1) B :=
    ⟨⟨hz, by norm_num, by norm_num⟩, by rw [point_im]; linarith [h.1.1],
      by simpa using h.1.2⟩
  exact Finset.mem_image.mpr ⟨point a 0, by simpa using hm, point_im _ _⟩

/-- Count the sides available to a shrinking interval centered at a site. -/
def sides (A B a : ℝ) : ℝ :=
  (if a = A then 0 else 1) + (if a = B then 0 else 1)

def exceptional (A B c h : ℝ) : Set ℝ := {t | t ∈ Icc A B ∧ exceeds c t h}

def coefficient (A B c : ℝ) : ℝ :=
  ∑ a ∈ sites A B, sides A B a * radiusAt c (orderAt a)

private def band (A B a x : ℝ) :=
  Icc (if a = A then a else a - x) (if a = B then a else a + x)

private def tubes (A B : ℝ) (r : ℝ → ℝ) (h : ℝ) :=
  ⋃ a ∈ sites A B, band A B a (r a * h)

private theorem band_close (hab : A < B) {t x : ℝ} (ht : t ∈ band A B a x) :
    |t - a| ≤ x := by
  obtain ⟨hl,hu⟩ := ht
  rw [abs_le]
  split at hl <;> split at hu <;> constructor <;> linarith

private theorem in_band {t x : ℝ} (ht : t ∈ Icc A B) (hd : |t - a| ≤ x) :
    t ∈ band A B a x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor <;> split <;> linarith [ht.1, ht.2]

private theorem band_volume (A B a r : ℝ) (hp : 0 < h) :
    volume.real (band A B a (r*h)) = sides A B a * max r 0 * h := by
  rw [band, Real.volume_real_Icc, sides]
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
    have := mul_nonneg hr hp.le
    split_ifs <;> rw [max_eq_left (by linarith)] <;> ring
  · rw [max_eq_right (le_of_not_ge hr)]
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) hp.le
    split_ifs <;> rw [max_eq_right (by linarith)] <;> ring

private theorem scale_zero (r : ℝ) :
    Tendsto (fun h : ℝ => r*h) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ => r*h) := by fun_prop
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

private theorem disjoint_bands (hab : A < B) (r : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ sites A B, ∀ b ∈ sites A B, a ≠ b →
      Disjoint (band A B a (r a*h)) (band A B b (r b*h)) := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  by_cases he : a = b
  · simp [he]
  filter_upwards [(scale_zero (r a + r b)).eventually_lt_const
    (abs_pos.mpr (sub_ne_zero.mpr he))] with h hh
  intro _
  apply Set.disjoint_left.mpr
  intro t ha hb
  have ht := abs_sub_le a t b
  rw [abs_sub_comm a t] at ht
  rw [add_mul] at hh
  exact hh.not_ge (ht.trans (add_le_add (band_close hab ha) (band_close hab hb)))

private theorem tubes_volume (hab : A < B) (r : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), volume.real (tubes A B r h) =
      (∑ a ∈ sites A B, sides A B a * max (r a) 0) * h := by
  filter_upwards [self_mem_nhdsWithin, disjoint_bands hab r] with h hp hs
  have hd : (↑(sites A B) : Set ℝ).PairwiseDisjoint (fun a => band A B a (r a*h)) :=
    fun a ha b hb hne => hs a ha b hb hne
  rw [tubes, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc)
    (fun a _ => by rw [band,Real.volume_Icc]; exact ENNReal.ofReal_ne_top), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => band_volume _ _ _ _ hp

private theorem tubes_finite (A B : ℝ) (r : ℝ → ℝ) (h : ℝ) :
    volume (tubes A B r h) ≠ ∞ := by
  unfold tubes
  have hf : (∑ a ∈ sites A B, volume (band A B a (r a*h))) < ∞ := by
    apply ENNReal.sum_lt_top.mpr
    intro a _
    rw [band,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact ((measure_biUnion_finset_le _ _).trans_lt hf).ne

private theorem band_lower (hab : A < B) (ha : a ∈ sites A B)
    (hc : 1 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), band A B a ((radiusAt c (orderAt a) - ε)*h) ⊆
      exceptional A B c h := by
  let r := radiusAt c (orderAt a) - ε
  obtain ⟨ha₁,ha₂⟩ := (mem_sites.mp ha).1
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (local_bounds (a := a) hc he)
  have hlo : ∀ᶠ h in 𝓝[>] (0:ℝ), A ≤ (if a = A then a else a - r*h) := by
    rcases ha₁.eq_or_lt with eq | lt
    · simp [eq]
    filter_upwards [(scale_zero r).eventually_lt_const (sub_pos.mpr lt)] with h hh
    rw [if_neg lt.ne']
    linarith
  have hhi : ∀ᶠ h in 𝓝[>] (0:ℝ), (if a = B then a else a + r*h) ≤ B := by
    rcases ha₂.eq_or_lt with eq | lt
    · simp [eq]
    filter_upwards [(scale_zero r).eventually_lt_const (sub_pos.mpr lt)] with h hh
    rw [if_neg lt.ne]
    linarith
  filter_upwards [self_mem_nhdsWithin, hlo, hhi, (scale_zero r).eventually_lt_const hd,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with h hp hl hu hs hd'
  change 0 < h at hp
  intro t ht
  have hnear := band_close hab ht
  have hin : (t,h) ∈ Metric.ball (a,(0:ℝ)) d := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact ⟨hnear.trans_lt hs,hd'⟩
  exact ⟨⟨hl.trans ht.1,ht.2.trans hu⟩,(hball hin hp).1 hnear⟩

private theorem upper (A B : ℝ) (hc : 1 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), exceptional A B c h ⊆
      tubes A B (fun a => radiusAt c (orderAt a) + ε) h := by
  let r := fun a => radiusAt c (orderAt a) + ε
  let S := {p : ℝ × ℝ | 0 < p.2 → p.1 ∈ exceptional A B c p.2 → p.1 ∈ tubes A B r p.2}
  have hs : Icc A B ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    change y = 0 at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 (a,(0:ℝ)), 0 < p.2 → p.1 ∈ exceptional A B c p.2 →
      p.1 ∈ tubes A B r p.2
    by_cases hm : 0 < orderAt a
    · filter_upwards [local_bounds (a := a) hc he] with p hp
      intro h hbad
      exact mem_iUnion₂.mpr ⟨a,mem_sites.mpr ⟨ha,hm⟩,in_band hbad.1 ((hp h).2 hbad.2)⟩
    · have hlt : (2:ℝ) ^ zeroMult (point a 0) < c := by
        change (2:ℝ) ^ orderAt a < c
        rwa [show orderAt a = 0 by omega, pow_zero]
      filter_upwards [local_doubling hlt] with p hp
      exact fun _ hbad => False.elim (hp.not_gt hbad.2)
  obtain ⟨s,v,_,hv,hS,h0,hsv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  have hv0 : v ∈ 𝓝 (0:ℝ) := hv.mem_nhds (h0 (mem_singleton 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv0] with h hp hx
  intro t ht
  have hin := interior_subset (hsv (show (t,h) ∈ s ×ˢ v from ⟨hS ht.1,hx⟩))
  exact hin hp ht

private def approxWidth (A B c x : ℝ) : ℝ :=
  ∑ a ∈ sites A B, sides A B a * max (radiusAt c (orderAt a) + x) 0

private theorem squeeze (hab : A < B) (hc : 1 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      approxWidth A B c (-ε) ≤ volume.real (exceptional A B c h) / h ∧
      volume.real (exceptional A B c h) / h ≤ approxWidth A B c ε := by
  let l := fun a => radiusAt c (orderAt a) - ε
  let u := fun a => radiusAt c (orderAt a) + ε
  have hl : ∀ᶠ h in 𝓝[>] (0 : ℝ), tubes A B l h ⊆ exceptional A B c h := by
    have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ sites A B,
        band A B a (l a*h) ⊆ exceptional A B c h :=
      (eventually_all_finset _).mpr fun _ ha => band_lower hab ha hc he
    exact hs.mono fun _ h => iUnion₂_subset h
  filter_upwards [self_mem_nhdsWithin,hl,upper A B hc he,
    tubes_volume hab l,tubes_volume hab u] with h hp hlo hup el eu
  change 0 < h at hp
  have hf : volume (exceptional A B c h) ≠ ∞ :=
    ((measure_mono (show exceptional A B c h ⊆ Icc A B from fun _ ht => ht.1)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have h₁ := measureReal_mono hlo hf
  have h₂ := measureReal_mono hup (tubes_finite _ _ u _)
  rw [el] at h₁
  rw [eu] at h₂
  simpa only [approxWidth,l,u,sub_eq_add_neg] using And.intro h₁ h₂

/-- The exact small-offset limit. Both cutoffs may be zeros, and c may be a power of two. -/
theorem exceptional_limit (hab : A < B) (hc : 1 < c) :
    Tendsto (fun h => volume.real (exceptional A B c h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient A B c)) := by
  have hcont : Continuous (approxWidth A B c) := by
    unfold approxWidth
    fun_prop
  have ht : Tendsto (approxWidth A B c) (𝓝 0) (𝓝 (coefficient A B c)) := by
    have he : approxWidth A B c 0 = coefficient A B c := by
      unfold approxWidth coefficient
      exact Finset.sum_congr rfl fun a _ => by rw [add_zero,max_eq_left (radiusAt_nonneg _ _)]
    rw [← he]
    exact hcont.tendsto 0
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hn := (ht.eventually_const_lt hb).filter_mono
      (nhdsWithin_le_nhds (s := Iio (0:ℝ)))
    obtain ⟨x,hx,hb'⟩ := (eventually_mem_nhdsWithin.and hn).exists
    have he : 0 < -x := neg_pos.mpr hx
    exact (squeeze hab hc he).mono fun _ h => hb'.trans_le (by simpa using h.1)
  · intro b hb
    have hn := (ht.eventually_lt_const hb).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨x,hx,hb'⟩ := (eventually_mem_nhdsWithin.and hn).exists
    exact (squeeze hab hc hx).mono fun _ h => h.2.trans_lt hb'

/-- The denominator is uniformly nonzero on the given segment for small offsets. -/
theorem ratio_set (A B c : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), {t | t ∈ Icc A B ∧ c < ratio t h} = exceptional A B c h := by
  let S := {p : ℝ × ℝ | 0 < p.2 → 0 < ‖riemannZeta (point p.1 p.2)‖}
  have hs : Icc A B ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    obtain ⟨_,_,he⟩ := local_identity a
    exact mem_interior_iff_mem_nhds.mpr (he.mono fun _ h hp => (h hp).1)
  obtain ⟨s,v,_,hv,hS,h0,hsv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  have hv0 : v ∈ 𝓝 (0:ℝ) := hv.mem_nhds (h0 (mem_singleton 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv0] with h hp hx
  ext t
  change (t ∈ Icc A B ∧ c < ratio t h) ↔ t ∈ Icc A B ∧ exceeds c t h
  apply and_congr_right
  intro ht
  have hin := interior_subset (hsv (show (t,h) ∈ s ×ˢ v from ⟨hS ht,hx⟩))
  exact lt_div_iff₀ (hin hp)

/-- The quotient version on the critical line needs no RH assumption. -/
theorem ratio_limit (hab : A < B) (hc : 1 < c) :
    Tendsto (fun h => volume.real {t | t ∈ Icc A B ∧ c < ratio t h} / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient A B c)) := by
  apply (exceptional_limit hab hc).congr'
  filter_upwards [ratio_set A B c] with h hh
  rw [hh]

theorem coefficient_three {T : ℝ} (ht : 0 < T) : coefficient 0 T 3 = width T := by
  exact tendsto_nhds_unique (exceptional_limit ht (by norm_num : (1:ℝ) < 3)) (width_limit T)

theorem singleton_limit (a c : ℝ) :
    Tendsto (fun h => volume.real {t | t ∈ Icc a a ∧ c < ratio t h} / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hz (h : ℝ) : volume {t | t ∈ Icc a a ∧ c < ratio t h} = 0 :=
    measure_mono_null (show {t | t ∈ Icc a a ∧ c < ratio t h} ⊆ Icc a a from
      fun _ ht => ht.1) (by simp)
  simp only [Measure.real,hz,ENNReal.toReal_zero,zero_div]
  exact tendsto_const_nhds

end RiemannResearch.RH.Pareto.GramTransport.Spectrum
