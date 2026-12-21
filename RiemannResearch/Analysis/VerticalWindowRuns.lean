import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.Analysis.VerticalWindowBounds
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Vertical windows on arbitrarily high blocks

Count gaps between bad ordinates by the number of earlier bad sites.
This turns the cumulative distinct count into actual blocks of consecutive
simple zeros. The analytic input is the vendored cumulative distinct part
of Theorem D of Alpöge and Furman, arXiv:2608.13637. The optional six-site
calculation uses the score reported at https://www.riemannzeta.fun/
(21 December 2026). Its external proof is not imported here.
-/

noncomputable section
open Zeta23 Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroCollisionCertificate

theorem support_iff {T y : ℝ} :
    y ∈ actualOrdinateSupport T ↔ ∃ z ∈ cutoff T, z.im = y := by
  classical
  constructor
  · intro hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨c.1.1,c.1.2,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩,Finset.mem_univ _,rfl⟩

theorem support_card (rh : RiemannHypothesis) (T : ℝ) :
    (actualOrdinateSupport T).card = Ndist 0 T := by
  classical
  have he : actualOrdinateSupport T = (cutoff T).image Complex.im := by
    ext y
    exact support_iff.trans Finset.mem_image.symm
  rw [he,Finset.card_image_iff.mpr (by
    intro z hz w hw him
    exact Complex.ext ((RH_implies_on_line rh (mem_cutoff.mp hz).1).trans
      (RH_implies_on_line rh (mem_cutoff.mp hw).1).symm) him)]
  exact (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm

theorem bad_add_distinct (rh : RiemannHypothesis) (T : ℝ) :
    bad T + Ndist 0 T ≤ Ncount 0 T := by
  classical
  rw [← support_card rh,actualCount_eq_sum_ordinateMultiplicity,bad,sites,
    Finset.card_filter,Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y hy
  have hp := multiplicity_pos_at hy
  split_ifs <;> omega

private def prior (T y : ℝ) := (sites T (2 ≤ ·)).filter fun z => z < y

private theorem prior_lt {T x z y : ℝ} (hx : x ≤ z) (hy : z < y)
    (hz : z ∈ sites T (2 ≤ ·)) : (prior T x).card < (prior T y).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro w hw
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hs,(h.trans_le hx).trans hy⟩
  · intro he
    exact (not_lt.mpr hx) (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hz,hy⟩))).2

/-- k or more distinct positive ordinates in (u,v], with no bad starts
anywhere on the entire interval for all sufficiently small widths. -/
def LocalBlock (k : ℕ) (A : ℝ) : Prop :=
  ∃ u v : ℝ, A < u ∧ u < v ∧
    k ≤ ((actualOrdinateSupport v).filter fun y => u < y).card ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, V v h ∩ Icc u v = ∅

private theorem block_of_fiber {A T : ℝ} {k : ℕ} (hk : 0 < k)
    (S : Finset ℝ) (hs : k ≤ S.card)
    (hm : ∀ y ∈ S, y ∈ actualOrdinateSupport T ∧ A < y ∧ y ∉ sites T (2 ≤ ·))
    (hr : ∀ x ∈ S, ∀ y ∈ S, (prior T x).card = (prior T y).card) :
    LocalBlock k A := by
  classical
  have hn := Finset.card_pos.mp (hk.trans_le hs)
  let x := S.min' hn
  let y := S.max' hn
  have hx : x ∈ S := S.min'_mem hn
  have hy : y ∈ S := S.max'_mem hn
  obtain ⟨hx',ha,_⟩ := hm x hx
  obtain ⟨hy',_,hb⟩ := hm y hy
  obtain ⟨d,f,hd⟩ := ((eventually_fine T).and (small (sub_pos.mpr ha))).exists
  have hxy : x ≤ y := S.le_max' x hx
  refine ⟨x - d,y,by linarith,(sub_lt_self _ f.pos).trans_le hxy,hs.trans ?_,?_⟩
  · apply Finset.card_le_card
    intro z hz
    obtain ⟨w,hw,rfl⟩ := support_iff.mp (hm z hz).1
    exact Finset.mem_filter.mpr ⟨support_iff.mpr ⟨w,mem_cutoff.mpr
      ⟨(mem_cutoff.mp hw).1,(mem_cutoff.mp hw).2.1,S.le_max' _ hz⟩,rfl⟩,
      (sub_lt_self x f.pos).trans_le (S.min'_le _ hz)⟩
  filter_upwards [eventually_fine T,small f.pos] with h g hd'
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨ht,hl,hu⟩
  have ht' := V_mono (support_bounds hy').2 h ht
  rw [V,g.layer_eq (by decide)] at ht'
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ht'
  obtain ⟨hbad,hw⟩ := Set.mem_iUnion.mp hz
  have hz' := (mem_sites.mp hbad).1
  obtain ⟨h1,h2⟩ := hw
  have hxz : x ≤ z := by
    by_contra! he
    linarith [f.gap z hz' x hx' he]
  have hzy : z < y := by
    rcases lt_trichotomy z y with he|he|he
    · exact he
    · exact (hb (he ▸ hbad)).elim
    · linarith [f.gap y hy' z hz' he]
  exact (prior_lt hxz hzy hbad).ne (hr x hx y hy)

/-- Each bad site can separate runs. Counting these separators gives
a local block once the excess in the distinct count is large enough. -/
theorem local_of_count (rh : RiemannHypothesis) {A T : ℝ} {k : ℕ} (hk : 0 < k)
    (hc : k * Ncount 0 T + Ndist 0 A + k < (k + 1) * Ndist 0 T) :
    LocalBlock k A := by
  classical
  let S := actualOrdinateSupport T
  let B := sites T (2 ≤ ·)
  let R := actualOrdinateSupport A
  let F := S \ (B ∪ R)
  have hcov : S.card ≤ F.card + (B.card + R.card) := by
    have hi : S ⊆ F ∪ (B ∪ R) := by
      intro z hz
      by_cases he : z ∈ B ∪ R
      · exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,he⟩)
    exact (Finset.card_le_card hi).trans ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl (Finset.card_union_le _ _)))
  have hB : B.card + Ndist 0 T ≤ Ncount 0 T := bad_add_distinct rh T
  have hs : S.card = Ndist 0 T := support_card rh T
  have hr : R.card = Ndist 0 A := support_card rh A
  have hsize : (Finset.range (B.card + 1)).card * (k - 1) < F.card := by
    rw [Finset.card_range]
    have hlt : (B.card + 1) * (k - 1) + (B.card + 1) = (B.card + 1) * k := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
    have hu := Nat.mul_le_mul_left k hB
    rw [mul_add] at hu
    rw [add_mul,one_mul] at hc
    rw [show (B.card + 1) * k = k * B.card + k by ring] at hlt
    omega
  have hmap (y : ℝ) (_ : y ∈ F) :
      (prior T y).card ∈ Finset.range (B.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hsize
  refine block_of_fiber (T := T) hk (F.filter fun y => (prior T y).card = i) (by omega) ?_ ?_
  · intro y hy
    obtain ⟨hS,hn⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1
    refine ⟨hS,?_,fun he => hn (Finset.mem_union_left _ he)⟩
    by_contra! hyA
    obtain ⟨z,hz,rfl⟩ := support_iff.mp hS
    exact hn (Finset.mem_union_right _ (support_iff.mpr ⟨z,mem_cutoff.mpr
      ⟨(mem_cutoff.mp hz).1,(mem_cutoff.mp hz).2.1,hyA⟩,rfl⟩))
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

def DistinctInput (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (c - ε) * (Ncount 0 T : ℝ) ≤ Ndist 0 T

theorem local_of_proportion (rh : RiemannHypothesis) {c : ℝ} (hc : DistinctInput c)
    {k : ℕ} (hk : 0 < k) (hp : (k : ℝ) < (k + 1 : ℝ) * c) (A : ℝ) :
    LocalBlock k A := by
  let d := ((k + 1 : ℝ) * c - k) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hp)
  have hk' : 0 < (k + 1 : ℝ) := by positivity
  obtain ⟨T₀,hT⟩ := hc (d / (k + 1)) (div_pos hd hk')
  obtain ⟨a,ha,hN⟩ := exists_count_normalization
  obtain ⟨T,h1,h2,h3,h4⟩ := ((eventually_ge_atTop T₀).and
    (hN.and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      (eventually_gt_atTop (((Ndist 0 A : ℝ) + k) / (d * a)))))).exists
  have h5 := (div_lt_iff₀ (mul_pos hd ha)).mp h4
  have h6 : 0 < T := lt_of_le_of_lt (by positivity) h4
  have h7 : a * T ≤ (Ncount 0 T : ℝ) := (le_mul_of_one_le_right (by positivity) h3).trans h2
  have h8 := mul_le_mul_of_nonneg_left (hT T h1) hk'.le
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hk'.ne'] at h8
  have h9 : (k + 1 : ℝ) * c - d = k + d := by unfold d; ring
  rw [h9] at h8
  apply local_of_count rh (T := T) hk
  exact_mod_cast (show (k : ℝ) * Ncount 0 T + Ndist 0 A + k <
      (k + 1 : ℝ) * Ndist 0 T by
    linarith only [h5, h8, mul_le_mul_of_nonneg_left h7 hd.le])

theorem HD_gt_two_thirds : (2 : ℝ) / 3 < ThmD.HD 1 := by
  rw [ThmD.HD_one]
  let x := (Real.sqrt 2)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have he : x ^ 2 = 1 / 2 := by
    unfold x
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : x ^ 3 = x / 2 := by rw [pow_succ,he]; ring
  have hs : 11 / 12 * x ≤ Real.sin x := by linarith [Real.sin_ge_sub_cube hx.le]
  have hs' : 0 < Real.sin x := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 11 / 12 * x) hs 2
  rw [mul_pow,he] at hsq
  have hcos : Real.cos x < 55 / 72 := by
    by_contra! h
    have hu := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 55 / 72) h 2
    linarith [Real.sin_sq_add_cos_sq x]
  change 2 / 3 < 3 / 2 - x * (Real.cos x / Real.sin x)
  rw [← mul_div_assoc]
  have hlt : x * Real.cos x / Real.sin x < 5 / 6 := by
    rw [div_lt_iff₀ hs']
    linarith only [hs,mul_lt_mul_of_pos_left hcos hx]
  linarith

/-- At arbitrarily high locations the entire block contains at least
five consecutive simple ordinates. The starting cutoff varies. -/
theorem five_local (rh : RiemannHypothesis) (A : ℝ) : LocalBlock 5 A := by
  refine local_of_proportion rh (c := ThmD.GD 1) ThmD.thmD₀_dist_mult_cumulative
    (by decide) ?_ A
  rw [ThmD.GD_eq]
  norm_num
  linarith [HD_gt_two_thirds]

/-- Input from the external distinct-zero record, kept explicit. -/
theorem six_of_record (rh : RiemannHypothesis)
    (input : DistinctInput (34302470793 / 40000000000)) (A : ℝ) : LocalBlock 6 A :=
  local_of_proportion rh input (by decide) (by norm_num) A

theorem volume_of_distinct (rh : RiemannHypothesis) {c : ℝ} (hc : DistinctInput c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (V T h) < ((1 - c + ε) * Ncount 0 T) * h := by
  obtain ⟨A,hA⟩ := hc (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop A,eventually_count_pos] with T ht hp
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hp
  have hb : (bad T : ℝ) + Ndist 0 T ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast bad_add_distinct rh T
  filter_upwards [volume_exact T,self_mem_nhdsWithin] with h hv hh
  rw [hv]
  exact mul_lt_mul_of_pos_right (by linarith only [hb,hA T ht,mul_pos he hN]) hh

/-- The simple-zero score is an alternative input to the volume bound.
At the RH specialization a simple zero is also a simple critical zero. -/
def SimpleInput (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (s - ε) * (Ncount 0 T : ℝ) ≤ Nsimple 0 T

theorem volume_of_simple (rh : RiemannHypothesis) {s : ℝ} (hs : SimpleInput s)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (V T h) < (((1 - s) / 2 + ε) * Ncount 0 T) * h := by
  obtain ⟨A,hA⟩ := hs ε he
  filter_upwards [eventually_ge_atTop A,eventually_count_pos] with T ht hp
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hp
  have heq : N0simple 0 T = Nsimple 0 T := by
    have hz : zerosIn 0 T ∩ {z | z.re = 1 / 2} = zerosIn 0 T :=
      Set.inter_eq_self_of_subset_left fun _ h => RH_implies_on_line rh h.1
    rw [N0simple,hz,Nsimple]
  have hb : 2 * (bad T : ℝ) + Nsimple 0 T ≤ (Ncount 0 T : ℝ) := by
    rw [← heq]
    exact_mod_cast two_bad_le T
  filter_upwards [volume_exact T,self_mem_nhdsWithin] with h hv hh
  rw [hv]
  exact mul_lt_mul_of_pos_right (by linarith only [hb,hA T ht,mul_pos he hN]) hh

/-- The numerical specialization uses N Thomson's external simple-zero
score, https://www.riemannzeta.fun/submissions/sharp-dyads-ii-d24-simple.
Its cumulative estimate remains a hypothesis here. -/
theorem volume_of_simple_record (rh : RiemannHypothesis)
    (input : SimpleInput (7151235688052 / 10000000000000)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (V T h) < ((712191077987 / 5000000000000 + ε) * Ncount 0 T) * h := by
  have eq : (712191077987 / 5000000000000 : ℝ) =
      (1 - 7151235688052 / 10000000000000) / 2 := by norm_num
  rw [eq]
  exact volume_of_simple rh input he

theorem multiple_site {v : ℝ} {z : ℂ} (hz : z ∈ cutoff v) (he : zeroMult z ≠ 1) :
    z.im ∈ sites v (2 ≤ ·) := by
  classical
  have hm := multiplicity_pos hz
  have hm' : 1 < zeroMult z := by omega
  let i : Copies v := ⟨⟨z,hz⟩,⟨0,hm⟩⟩
  let j : Copies v := ⟨⟨z,hz⟩,⟨1,hm'⟩⟩
  have hne : i ≠ j := by
    intro hij
    have hf := congrArg (fun c : Copies v => c.2.val) hij
    exact (Nat.zero_ne_one hf)
  exact mem_sites.mpr ⟨support_iff.mpr ⟨z,hz,rfl⟩,
      Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
        j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hne⟩⟩

/-- The restriction on starts detects every multiple zero above the
left endpoint of the interval. -/
theorem local_simple {u v : ℝ}
    (hv : ∀ᶠ h : ℝ in 𝓝[>] 0, V v h ∩ Icc u v = ∅)
    (z : ℂ) (hz : z ∈ cutoff v) (hu : u < z.im) : zeroMult z = 1 := by
  by_contra he
  have hy := multiple_site hz he
  obtain ⟨h,f,hl,he'⟩ := ((eventually_fine v).and ((small (sub_pos.mpr hu)).and hv)).exists
  have hh := interval_subset hy (f.left _ (mem_sites.mp hy).1)
  have ha : z.im - h ∈ V v h ∩ Icc u v :=
    ⟨hh ⟨le_rfl,sub_lt_self _ f.pos⟩, by linarith,
      (sub_le_self _ f.pos.le).trans (mem_cutoff.mp hz).2.2⟩
  rw [he'] at ha
  exact ha

theorem LocalBlock.simple {k : ℕ} {A : ℝ} (h : LocalBlock k A) :
    ∃ u v : ℝ, A < u ∧ u < v ∧
      k ≤ ((actualOrdinateSupport v).filter fun y => u < y).card ∧
      ∀ z ∈ cutoff v, u < z.im → zeroMult z = 1 := by
  obtain ⟨u,v,ha,hu,hk,hv⟩ := h
  exact ⟨u,v,ha,hu,hk,local_simple hv⟩

/-- info: 'RiemannResearch.Analysis.VerticalWindows.five_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_local

/-- info: 'RiemannResearch.Analysis.VerticalWindows.six_of_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_of_record

/-- info: 'RiemannResearch.Analysis.VerticalWindows.LocalBlock.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalBlock.simple

/-- info: 'RiemannResearch.Analysis.VerticalWindows.volume_of_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms volume_of_distinct

/-- info: 'RiemannResearch.Analysis.VerticalWindows.volume_of_simple_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms volume_of_simple_record

end RiemannResearch.Analysis.VerticalWindows
