import RiemannResearch.RH.ParetoGramDoubling
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Exact width of the factor-three exceptional set

Source for the sharp-width argument: Compact Orbit, ParetoGramWidth.md,
as recorded at 5e5ec4a. We obtain the upper and lower bounds by finite
interval covers and compactness. The order of limits fixes the height
before sending the horizontal offset to zero.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis ActualZeroOrdinate

/-- The squared quotient for a single linear factor at distance x in units of h. -/
def profile (x : ℝ) : ℝ := (4 + x^2) / (1 + x^2)

/-- Half width at order m. The formula is used only for m ≥ 2. -/
def radius (m : ℕ) : ℝ :=
  Real.sqrt ((4 - (9 : ℝ) ^ (m : ℝ)⁻¹) / ((9 : ℝ) ^ (m : ℝ)⁻¹ - 1))

theorem profile_pos (x : ℝ) : 0 < profile x := by unfold profile; positivity

theorem profile_strict : StrictAntiOn profile (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  unfold profile
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_lt_sq' (by linarith : -y < x) h]

private theorem root_bounds {m : ℕ} (hm : 2 ≤ m) :
    let p := (9 : ℝ) ^ (m : ℝ)⁻¹
    1 < p ∧ p < 4 ∧ p ^ m = 9 := by
  let p := (9 : ℝ) ^ (m : ℝ)⁻¹
  have hp : 0 < p := by unfold p; positivity
  have he : p ^ m = 9 := by
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    unfold p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 9),
      inv_mul_cancel₀ hn, Real.rpow_one]
  refine ⟨?_, ?_, he⟩
  · by_contra! hl
    have hu := pow_le_pow_left₀ hp.le (show p ≤ 1 from hl) m
    rw [he, one_pow] at hu
    norm_num at hu
  · by_contra! hl
    have hle := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hm).trans
      (pow_le_pow_left₀ (by norm_num) (show 4 ≤ p from hl) m)
    rw [he] at hle
    norm_num at hle

theorem radius_pos {m : ℕ} (hm : 2 ≤ m) : 0 < radius m := by
  obtain ⟨h₁,h₂,_⟩ := root_bounds hm
  exact Real.sqrt_pos.2 (div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁))

theorem radius_exact {m : ℕ} (hm : 2 ≤ m) : profile (radius m) ^ m = 9 := by
  obtain ⟨h₁,h₂,h₃⟩ := root_bounds hm
  let p := (9:ℝ) ^ (m:ℝ)⁻¹
  change 1 < p at h₁
  change p < 4 at h₂
  have hr : radius m ^ 2 = (4-p)/(p-1) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr h₁.le))
  have he : profile (radius m) = p := by
    rw [profile, div_eq_iff (by positivity), hr]
    have hn : p - 1 ≠ 0 := (sub_pos.mpr h₁).ne'
    field_simp
    ring
  rw [he]
  exact h₃

theorem radius_two : 2 * radius 2 = Real.sqrt 2 := by
  have he := radius_exact (m := 2) le_rfl
  have hp := profile_pos (radius 2)
  have hv : profile (radius 2) = 3 := by nlinarith
  rw [profile, div_eq_iff (by positivity)] at hv
  have hr := radius_pos (m := 2) le_rfl
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

def orderAt (a : ℝ) : ℕ := zeroMult (point a 0)

def fails (t h : ℝ) : Prop :=
  3 * ‖riemannZeta (point t h)‖ < ‖riemannZeta (point t (2*h))‖

private theorem distance_sq (t a h : ℝ) :
    ‖point t h - point a 0‖ ^ 2 = h^2 + (t-a)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, point_re, point_im]
  ring

private theorem local_test (a : ℝ) :
    ∃ g : ℂ → ℂ, ContinuousAt g (point a 0) ∧ g (point a 0) ≠ 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), 0 < p.2 →
        (fails p.1 p.2 ↔
        9 * ‖g (point p.1 p.2)‖ ^ 2 <
          profile (|p.1-a| / p.2) ^ orderAt a * ‖g (point p.1 (2*p.2))‖ ^ 2) := by
  have ha := analyticAt_riemannZeta (point_ne_one a)
  obtain ⟨g,hg,hg₀,hfac⟩ := ha.analyticOrderAt_ne_top.mp
    (analyticOrderAt_riemannZeta_ne_top (point_ne_one a))
  refine ⟨g,hg.continuousAt,hg₀,?_⟩
  have ht (k : ℝ) : Tendsto (fun p : ℝ × ℝ => point p.1 (k*p.2))
      (𝓝 (a,0)) (𝓝 (point a 0)) := by
    have hct : Continuous (fun p : ℝ × ℝ => point p.1 (k*p.2)) := by unfold point; fun_prop
    simpa using hct.tendsto (a,0)
  have h₁ : Tendsto (fun p : ℝ × ℝ => point p.1 p.2)
      (𝓝 (a,0)) (𝓝 (point a 0)) := by simpa using ht 1
  filter_upwards [h₁.eventually hfac, (ht 2).eventually hfac] with p e₁ e₂
  intro hp
  have hd : 0 < p.2^2 + (p.1-a)^2 := by positivity
  have hv : profile (|p.1-a| / p.2) =
      ((2*p.2)^2 + (p.1-a)^2) / (p.2^2 + (p.1-a)^2) := by
    rw [profile, div_pow, sq_abs]
    field_simp
    ring
  change riemannZeta (point p.1 p.2) = _ ^ orderAt a * g _ at e₁
  change riemannZeta (point p.1 (2*p.2)) = _ ^ orderAt a * g _ at e₂
  rw [fails, ← sq_lt_sq₀ (by positivity) (norm_nonneg _), e₁, e₂, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul,
    mul_comm (orderAt a) 2, pow_mul, pow_mul, distance_sq, distance_sq,
    hv, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hd _)]
  norm_num
  ring_nf

private theorem local_sandwich {a l u : ℝ} (hm : 2 ≤ orderAt a)
    (hl : 0 ≤ l) (h₁ : l < radius (orderAt a)) (h₂ : radius (orderAt a) < u) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), 0 < p.2 →
      (|p.1-a| ≤ l * p.2 → fails p.1 p.2) ∧
      (fails p.1 p.2 → |p.1-a| ≤ u * p.2) := by
  obtain ⟨g,hg,hg₀,hfac⟩ := local_test a
  have ht (k : ℝ) : Tendsto (fun p : ℝ × ℝ => point p.1 (k*p.2))
      (𝓝 (a,0)) (𝓝 (point a 0)) := by
    have hct : Continuous (fun p : ℝ × ℝ => point p.1 (k*p.2)) := by unfold point; fun_prop
    simpa using hct.tendsto (a,0)
  have ht₁ : Tendsto (fun p : ℝ × ℝ => point p.1 p.2)
      (𝓝 (a,0)) (𝓝 (point a 0)) := by simpa using ht 1
  have ha := ((hg.tendsto.comp ht₁).norm.pow 2).const_mul (9:ℝ)
  have hb (x : ℝ) := ((hg.tendsto.comp (ht 2)).norm.pow 2).const_mul
    (profile x ^ orderAt a)
  have hn : 0 < ‖g (point a 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₀)
  have hr := radius_pos hm
  have hu := hr.trans h₂
  have hlo : 9 < profile l ^ orderAt a := by
    rw [← radius_exact hm]
    exact pow_lt_pow_left₀ (profile_strict hl hr.le h₁) (profile_pos _).le (by omega)
  have hhi : profile u ^ orderAt a < 9 := by
    rw [← radius_exact hm]
    exact pow_lt_pow_left₀ (profile_strict hr.le hu.le h₂) (profile_pos _).le (by omega)
  filter_upwards [hfac, ha.eventually_lt (hb l) (mul_lt_mul_of_pos_right hlo hn),
    (hb u).eventually_lt ha (mul_lt_mul_of_pos_right hhi hn)] with p hf el eu
  intro hp
  have hx : 0 ≤ |p.1-a| / p.2 := by positivity
  constructor
  · intro h
    apply (hf hp).mpr
    apply lt_of_lt_of_le el
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (profile_pos _).le
      (profile_strict.antitoneOn hx hl ((div_le_iff₀ hp).mpr h)) _) (sq_nonneg _)
  · intro h
    by_contra! hlt
    have hh := (lt_div_iff₀ hp).mpr hlt
    apply (hf hp).mp h |>.not_ge
    apply le_trans _ eu.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (profile_pos _).le
      (profile_strict.antitoneOn hu.le hx hh.le) _) (sq_nonneg _)

/-- Distinct multiple critical ordinates. Neither off-line roots nor simple
critical roots contribute to these sets. -/
def centers (U : ℝ) : Finset ℝ :=
  ((cutoff U).image Complex.im).filter fun a => 2 ≤ orderAt a

variable {U a : ℝ}

theorem center_spec (ha : a ∈ centers U) :
    0 < a ∧ a ≤ U ∧ 2 ≤ orderAt a := by
  obtain ⟨him,hm⟩ := Finset.mem_filter.mp ha
  obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp him
  exact ⟨(mem_cutoff.mp hρ).2.1, (mem_cutoff.mp hρ).2.2, hm⟩

theorem center_root (ha : a ∈ Icc 0 U) (hm : 2 ≤ orderAt a) :
    point a 0 ∈ cutoff U := by
  have hz : riemannZeta (point a 0) = 0 := by
    by_contra hn
    have h := (analyticAt_riemannZeta (point_ne_one a)).analyticOrderAt_eq_zero.mpr hn
    simp [orderAt,zeroMult,h] at hm
  have hp : 0 < a := by
    rcases ha.1.eq_or_lt with he | hp
    · subst a
      have hn := RiemannResearch.RH.riemannZeta_ofReal_ne_zero (1/2) (by norm_num)
        (by norm_num)
      exact False.elim (hn (by simpa [point] using hz))
    · exact hp
  apply mem_cutoff.mpr
  exact ⟨⟨hz,by norm_num,by norm_num⟩, by simpa using hp, by simpa using ha.2⟩

theorem mem_centers (ha : a ∈ Icc 0 U) (hm : 2 ≤ orderAt a) : a ∈ centers U :=
  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,center_root ha hm,point_im _ _⟩,hm⟩

def rad (a : ℝ) : ℝ := radius (orderAt a)

def cell (U a x : ℝ) : Set ℝ :=
  Icc (a - rad a * x) (if a = U then a else a + rad a * x)

def cover (U x : ℝ) := ⋃ a ∈ centers U, cell U a x

private theorem mem_cell {x t : ℝ} (ht : t ≤ U) (h : |t - a| ≤ rad a * x) :
    t ∈ cell U a x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨by linarith,?_⟩
  split <;> linarith

private theorem cell_close {t x : ℝ} (ht : t ∈ cell U a x) (hx : 0 ≤ x) :
    |t - a| ≤ rad a * x := by
  have hn : 0 ≤ rad a * x := mul_nonneg (Real.sqrt_nonneg _) hx
  obtain ⟨h₁,h₂⟩ := ht
  rw [abs_le]
  split at h₂ <;> constructor <;> linarith

private theorem lower_single (ha : a ∈ centers U) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), cell U a (l*h) ⊆ bad U h := by
  obtain ⟨ha₀,haU,hm⟩ := center_spec ha
  have hr : 0 < rad a := radius_pos hm
  have hs := local_sandwich hm (mul_pos hr hl).le
    (mul_lt_of_lt_one_right hr hl') (lt_add_one (rad a))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hs
  have hv : Tendsto (fun h : ℝ => rad a * (l*h)) (𝓝[>] 0) (𝓝 0) := by
    have hct : Continuous (fun h : ℝ => rad a * (l*h)) := by fun_prop
    simpa using (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have htop : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (if a = U then a else a + rad a * (l*h)) ≤ U := by
    rcases haU.eq_or_lt with he | hlt
    · simp [he]
    · filter_upwards [hv.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with h he
      rw [if_neg hlt.ne]
      change rad a * (l*h) < U-a at he
      linarith
  filter_upwards [self_mem_nhdsWithin, htop, hv.eventually (gt_mem_nhds hd),
    hv.eventually (gt_mem_nhds ha₀), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with h hp hhi hsmall hlo hd'
  change 0 < h at hp
  change rad a * (l*h) < a at hlo
  change h < d at hd'
  intro t ht
  have hc := cell_close ht (mul_pos hl hp).le
  have htd : (t,h) ∈ Metric.ball (a,(0:ℝ)) d := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact ⟨hc.trans_lt hsmall,hd'⟩
  refine ⟨⟨(sub_pos.mpr hlo).le.trans ht.1,ht.2.trans hhi⟩,?_⟩
  apply (hball htd hp).1
  rwa [mul_assoc]

theorem cover_lower (U : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), cover U (l*h) ⊆ bad U h := by
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ centers U, cell U a (l*h) ⊆ bad U h :=
    (eventually_all_finset (centers U)).mpr fun _ ha => lower_single ha hl hl'
  exact hs.mono fun _ h => iUnion₂_subset h

theorem cover_upper (U : ℝ) {u : ℝ} (hu : 1 < u) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), bad U h ⊆ cover U (u*h) := by
  let S := {p : ℝ × ℝ | 0 < p.2 → p.1 ∈ bad U p.2 → p.1 ∈ cover U (u*p.2)}
  have hs : Icc 0 U ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    change y = 0 at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 (a,(0:ℝ)), 0 < p.2 → p.1 ∈ bad U p.2 → p.1 ∈ cover U (u*p.2)
    by_cases hm : 2 ≤ orderAt a
    · have hr : 0 < rad a := radius_pos hm
      filter_upwards [local_sandwich hm le_rfl hr (lt_mul_of_one_lt_right hr hu)] with p hp
      intro h hbad
      apply mem_iUnion₂.mpr
      refine ⟨a,mem_centers ha hm, mem_cell hbad.1.2 ?_⟩
      rw [← mul_assoc]
      exact (hp h).2 hbad.2
    · have hlt : (2:ℝ) ^ zeroMult (point a 0) < 3 := by
        have h : zeroMult (point a 0) ≤ 1 := by unfold orderAt at hm; omega
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans_lt (by norm_num)
      filter_upwards [local_doubling hlt] with p hp
      exact fun _ hbad => False.elim (hp.not_gt hbad.2)
  obtain ⟨s,v,_,hv,hS,h0,hsv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  have hv0 : v ∈ 𝓝 (0:ℝ) := hv.mem_nhds (h0 (mem_singleton 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv0] with h hp hx
  intro t ht
  have hin := interior_subset (hsv (show (t,h) ∈ s ×ˢ v from ⟨hS ht.1,hx⟩))
  exact hin hp ht

/-- The cell has only its left half at the upper endpoint. -/
def weight (U a : ℝ) : ℝ := if a = U then rad a else 2 * rad a

def width (U : ℝ) : ℝ := ∑ a ∈ centers U, weight U a

theorem width_nonneg (U : ℝ) : 0 ≤ width U := by
  apply Finset.sum_nonneg
  intro a ha
  have hr : 0 < rad a := radius_pos (center_spec ha).2.2
  unfold weight
  split <;> positivity

private theorem cell_volume (U a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    volume.real (cell U a x) = weight U a * x := by
  have hr : 0 ≤ rad a := Real.sqrt_nonneg _
  rw [cell,Real.volume_real_Icc,weight]
  split
  · rw [sub_sub_cancel, max_eq_left (mul_nonneg hr hx)]
  · rw [show a + rad a * x - (a - rad a * x) = 2 * rad a * x by ring,
      max_eq_left (by positivity)]

private theorem cover_small (U x : ℝ) : volume (cover U x) ≠ ∞ := by
  unfold cover
  have h : (∑ a ∈ centers U, volume (cell U a x)) < ∞ := by
    apply ENNReal.sum_lt_top.mpr
    intro a _
    rw [cell,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact ((measure_biUnion_finset_le _ _).trans_lt h).ne

private theorem separate (U c : ℝ) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ a ∈ centers U, ∀ b ∈ centers U, a ≠ b → Disjoint (cell U a (c*h)) (cell U b (c*h)) := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  by_cases hab : a = b
  · simp [hab]
  have hv : Tendsto (fun h : ℝ => rad a * (c*h) + rad b * (c*h))
      (𝓝[>] 0) (𝓝 0) := by
    have hct : Continuous (fun h : ℝ => rad a * (c*h) + rad b * (c*h)) := by fun_prop
    simpa using (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, hv.eventually (gt_mem_nhds (abs_pos.mpr
    (sub_ne_zero.mpr hab)))] with h hp he
  intro _
  apply Set.disjoint_left.mpr
  intro t ha hb
  have hx : 0 ≤ c*h := (mul_pos hc hp).le
  apply (show rad a * (c*h) + rad b * (c*h) < |a-b| from he).not_ge
  have ht := abs_sub_le a t b
  rw [abs_sub_comm a t] at ht
  exact ht.trans (add_le_add (cell_close ha hx) (cell_close hb hx))

theorem cover_volume (U c : ℝ) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), volume.real (cover U (c*h)) = width U * (c*h) := by
  filter_upwards [self_mem_nhdsWithin, separate U c hc] with h hp hs
  have hd : (↑(centers U) : Set ℝ).PairwiseDisjoint (fun a => cell U a (c*h)) :=
    fun a ha b hb hne => hs a ha b hb hne
  rw [cover,measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc)
    (fun a _ => by rw [cell,Real.volume_Icc]; exact ENNReal.ofReal_ne_top),width,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => cell_volume _ _ (mul_pos hc hp).le

theorem bad_finite (U h : ℝ) : volume (bad U h) ≠ ∞ :=
  ((measure_mono (show bad U h ⊆ Icc 0 U from fun _ ht => ht.1)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

/-- Sharp simultaneous bounds for every fixed compact height interval. -/
theorem width_bounds (U : ℝ) {l u : ℝ} (hl : 0 < l) (hl' : l < 1) (hu : 1 < u) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      width U * l ≤ volume.real (bad U h) / h ∧ volume.real (bad U h) / h ≤ width U * u := by
  filter_upwards [self_mem_nhdsWithin,cover_lower U hl hl',cover_upper U hu,
    cover_volume U l hl,cover_volume U u (zero_lt_one.trans hu)] with h hp hlo hup el eu
  change 0 < h at hp
  rw [le_div_iff₀ hp,div_le_iff₀ hp,mul_assoc,mul_assoc,← el,← eu]
  exact ⟨measureReal_mono hlo (bad_finite _ _),measureReal_mono hup (cover_small _ _)⟩

/-- Exact first-order exceptional measure, with the endpoint weight included.
No hypothesis on zero spacing or location enters this limit. -/
theorem width_limit (U : ℝ) :
    Tendsto (fun h => volume.real (bad U h) / h) (𝓝[>] (0 : ℝ)) (𝓝 (width U)) := by
  have hc : Continuous (fun x => width U * x) := by fun_prop
  have ht : Tendsto (fun x => width U * x) (𝓝 (1 : ℝ)) (𝓝 (width U)) := by
    simpa using hc.tendsto 1
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h' := ht.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hpos : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨l, h₁, h₂, h₃⟩ := ((h'.eventually_const_lt hb).and
      (eventually_mem_nhdsWithin.and hpos)).exists
    exact (width_bounds U h₃ h₂ (by norm_num : (1:ℝ) < 2)).mono
      fun _ h => lt_of_lt_of_le h₁ h.1
  · intro b hb
    have h' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    obtain ⟨u, hu, h₁⟩ := (eventually_mem_nhdsWithin.and (h'.eventually_lt_const hb)).exists
    exact (width_bounds U (by norm_num : (0:ℝ) < 1/2) (by norm_num) hu).mono
      fun _ h => lt_of_le_of_lt h.2 h₁

theorem radius_ge_two {m : ℕ} (hm : 2 ≤ m) : radius 2 ≤ radius m := by
  have h2 := radius_pos (m := 2) le_rfl
  have h1 : 1 ≤ profile (radius 2) := by
    rw [profile, le_div_iff₀ (by positivity)]
    linarith
  by_contra! h
  have hlt := pow_lt_pow_left₀ (profile_strict (radius_pos hm).le h2.le h)
    (profile_pos _).le (show m ≠ 0 by omega)
  have hle := pow_le_pow_right₀ h1 hm
  rw [radius_exact hm] at hlt
  rw [radius_exact (m:=2) le_rfl] at hle
  exact hlt.not_ge hle

private theorem trial_power {m : ℕ} (hm : 2 ≤ m) :
    (1 + 6 / (((m:ℝ)-1)^2 + 2)) ^ m ≤ 9 := by
  by_cases h : m < 5
  · interval_cases m <;> norm_num
  have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (le_of_not_gt h)
  let b : ℝ := 6 / (((m:ℝ)-1)^2 + 2)
  have hb : 0 < b := by unfold b; positivity
  have hu : (m:ℝ) * b ≤ 2 := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  calc
    (1+b)^m ≤ Real.exp b ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp b
    _ = Real.exp ((m:ℝ)*b) := (Real.exp_nat_mul b m).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hu
    _ ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]

/-- Sharp linear upper bound per redundant label. Equality occurs at order two. -/
theorem radius_upper {m : ℕ} (hm : 2 ≤ m) :
    2 * radius m ≤ Real.sqrt 2 * ((m:ℝ) - 1) := by
  let x := Real.sqrt 2 * ((m:ℝ)-1) / 2
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have he : profile x = 1 + 6 / (((m:ℝ)-1)^2+2) := by
    have hs : x^2 = ((m:ℝ)-1)^2/2 := by
      unfold x
      rw [div_pow,mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    rw [profile,hs]
    field_simp
    ring
  have hle : radius m ≤ x := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ (profile_strict hx (radius_pos hm).le h)
      (profile_pos _).le (show m ≠ 0 by omega)
    rw [radius_exact hm,he] at hlt
    exact hlt.not_ge (trial_power hm)
  unfold x at hle
  linarith

/-- Sharp bound in terms of the trace of the centering map on occurrences. -/
theorem width_le_trace (U : ℝ) :
    width U ≤ Real.sqrt 2 * ∑ i : Copies U, diag i := by
  let f := fun ρ : ℂ => (zeroMult ρ:ℝ) - 1
  have he : (∑ ρ ∈ cutoff U, f ρ) = ∑ i : Copies U, diag i := by
    rw [trace_eq, count_eq_sum]
    simp [f, Roots,Finset.sum_sub_distrib]
  rw [← he]
  have hsub : (centers U).image (fun a => point a 0) ⊆ cutoff U := by
    intro ρ hρ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨hp,hu,hm⟩ := center_spec ha
    exact center_root ⟨hp.le,hu⟩ hm
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun ρ hρ _ => sub_nonneg.mpr (by
      exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)))
  have hinj : Set.InjOn (fun a => point a 0) ↑(centers U) := by
    intro a _ b _ hab
    simpa using congrArg Complex.im hab
  rw [Finset.sum_image hinj] at hsum
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have h := radius_upper (center_spec ha).2.2
  have hr := radius_pos (center_spec ha).2.2
  change weight U a ≤ Real.sqrt 2 * ((orderAt a:ℝ)-1)
  unfold weight rad
  split <;> linarith

theorem width_floor {T : ℝ} (rh : RiemannHypothesis) (hn : ¬ Unique T) :
    Real.sqrt 2 ≤ width (T+1) := by
  rw [unique_iff rh] at hn
  push Not at hn
  obtain ⟨ρ,hρ,hm⟩ := hn
  obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp hρ
  have he : point ρ.im 0 = ρ := by
    apply Complex.ext <;> simp [RH_implies_on_line rh hz]
  have htwo : 2 ≤ orderAt ρ.im := by
    rw [orderAt,he]
    have := multiplicity_pos hρ
    omega
  have hlt : ρ.im < T + 1 := by linarith
  have hmem := mem_centers ⟨hp.le,hlt.le⟩ htwo
  calc
    Real.sqrt 2 = 2 * radius 2 := radius_two.symm
    _ ≤ weight (T+1) ρ.im := by
      rw [weight, if_neg hlt.ne]
      exact mul_le_mul_of_nonneg_left (radius_ge_two htwo) (by norm_num)
    _ ≤ width (T+1) := by
      apply Finset.single_le_sum _ hmem
      intro a ha
      have hr : 0 < rad a := radius_pos (center_spec ha).2.2
      unfold weight
      split <;> positivity

/-- The limiting upper threshold has a strict gap below the first
possible contribution of an interior multiple root. -/
theorem simple_iff_width (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∃ᶠ T : ℝ in atTop, width (T+1) < Real.sqrt 2 := by
  constructor
  · intro hs
    apply Eventually.frequently
    apply Eventually.of_forall
    intro T
    have he (i : Copies (T+1)) : diag i = 0 := by
      simp [diag_eq,hs _ (mem_cutoff.mp i.1.property).1]
    apply lt_of_le_of_lt (width_le_trace _)
    simp only [he,Finset.sum_const_zero,mul_zero]
    positivity
  · intro h
    apply (cofinal_unique_iff_simple rh).mp
    exact h.mono fun _ hT => by
      by_contra hn
      exact hT.not_ge (width_floor rh hn)

/-- An absolute upper bound at any fixed constant below √2 suffices.
The two parameters may move together at arbitrary relative rates. -/
theorem simple_iff_joint (rh : RiemannHypothesis) {c : ℝ} (hc : 0 < c)
    (hc' : c < Real.sqrt 2) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
    ∀ A : ℝ, ∀ δ > (0 : ℝ), ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h < δ ∧
      volume.real (bad (T+1) h) ≤ c*h := by
  constructor
  · intro hs A δ hδ
    have hu := (unique_iff rh (A+1)).mpr fun ρ hρ => hs ρ (mem_cutoff.mp hρ).1
    have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), h < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
    obtain ⟨h,hp,hsmall,hline⟩ := (eventually_mem_nhdsWithin.and
      (hh.and (unique_doubling rh (by norm_num : (2:ℝ) < 3) hu))).exists
    have he : bad (A+1) h = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t ht => (hline t ht.1).not_gt ht.2
    refine ⟨A,h,le_rfl,hp,hsmall,?_⟩
    simpa [he] using (mul_pos hc (show 0 < h from hp)).le
  · intro h
    apply (cofinal_unique_iff_simple rh).mp
    rw [frequently_atTop]
    intro A
    refine ⟨A,le_rfl,?_⟩
    by_contra hn
    have he := (width_limit (A+1)).eventually_const_lt (hc'.trans_le (width_floor rh hn))
    obtain ⟨δ,hδ,hf⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨T,u,hT,hp,hsmall,hu⟩ := h A δ hδ
    have hlt : c < volume.real (bad (A+1) u) / u :=
      hf (show u ∈ Metric.ball (0:ℝ) δ ∩ Ioi 0 from
        ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using hsmall,hp⟩)
    have hsub : bad (A+1) u ⊆ bad (T+1) u :=
      fun _ ht => ⟨⟨ht.1.1,ht.1.2.trans (by linarith)⟩,ht.2⟩
    exact ((lt_div_iff₀ hp).mp hlt).not_ge
      ((measureReal_mono hsub (bad_finite _ _)).trans hu)

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.width_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_limit

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.simple_iff_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_joint

end RiemannResearch.RH.Pareto.GramTransport
