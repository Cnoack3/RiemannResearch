import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a boundary count to actual zeta sampling

Source: *Mellin sampling at zeta ordinates*, page 7. We use closed intervals
for an upper bound and apply that bound also to the complementary set. This
keeps every label at a shared endpoint, without a simplicity assumption.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleTransfer
open AriasRodgersHeight ActualZeroOrdinate ThreePrimeFirstGap
open MontgomeryPositiveGap MicroscopicRankCover DyadicZeroWasserstein
open MellinSamplePositive UnitProbe.MellinSampling

def intensity (R : ℝ) := Real.log R / (2 * Real.pi)

def band (a b : ℝ) := hits (fun t => a ≤ t) b

/-- A normalized upper estimate with an additive length error d. -/
def UniformUpper (R d L : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R →
    ((band a b).card : ℝ) ≤ (b-a+d) * L

abbrev LocalUpper (R d : ℝ) := UniformUpper R d (intensity R)

theorem intensity_pos {R : ℝ} (hR : 1 < R) : 0 < intensity R :=
  div_pos (Real.log_pos hR) (by positivity)

theorem intensity_atTop : Tendsto intensity atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity)

private theorem main_upper {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) :
    countMain b - countMain a ≤ (b-a) * intensity R := by
  rcases hab.eq_or_lt with he | hl
  · simp [he]
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope countMain
    DyadicZeroWasserstein.slope hl
    (fun v hv => (countMain_deriv (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => countMain_deriv (ha.trans hv.1))
  have hs' : DyadicZeroWasserstein.slope s ≤ intensity R := by
    unfold DyadicZeroWasserstein.slope intensity
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp : 0 < s := ha.trans hs.1
    apply Real.log_le_log (by positivity)
    have ht := hs.2.le.trans hb
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_gt_three]
  have eq := (eq_div_iff (sub_pos.mpr hl).ne').mp hd
  rw [← eq, mul_comm]
  exact mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hab)

private theorem band_count {a b U d : ℝ} (hd : 0 < d)
    (hu : U ≤ b) (hab : a ≤ b) :
    ((band a b).card : ℝ) ≤ (Ncount 0 U : ℝ) +
      ((Ncount 0 b : ℝ) - Ncount 0 (max U (a-d))) := by
  let v := max U (a-d)
  have hv : v ≤ b := max_le hu (by linarith)
  have hsub : band a b ⊆ Finset.range (Ncount 0 U) ∪
      Finset.Ico (Ncount 0 v) (Ncount 0 b) := by
    intro j hj
    obtain ⟨hb,ha⟩ := (mem_hits _ _ _).mp hj
    by_cases hl : ordinate j ≤ U
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr ((ordinate_le_iff_count _ _).mp hl))
    · have ht : v < ordinate j := max_lt (lt_of_not_ge hl) (by linarith)
      have hj' := mt (ordinate_le_iff_count j v).mpr ht.not_ge
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr
        ⟨le_of_not_gt hj', (ordinate_le_iff_count _ _).mp hb⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range, Nat.card_Ico] at hc
  have hn : Ncount 0 v ≤ Ncount 0 b := Ncount_mono le_rfl hv
  have hm := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add, Nat.cast_sub hn] at hm
  exact hm

/-- A uniform error envelope for the ordinary cumulative count. -/
def ErrorBound (k : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, |countError t| ≤ k * intensity t

theorem local_of_count {k d : ℝ} (hk : 0 ≤ k) (hd : 0 < d)
    (h : ErrorBound k) : ∀ᶠ R in atTop, LocalUpper R (2 * d + 2 * k) := by
  obtain ⟨u, hu⟩ := eventually_atTop.mp h
  let U := max 2 u
  have hU : 0 < U := lt_max_of_lt_left (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), intensity_atTop.eventually
    (eventually_ge_atTop ((Ncount 0 U : ℝ) / d))] with R hR hn
  have hp := intensity_pos hR
  rw [div_le_iff₀ hd, mul_comm] at hn
  have he (t : ℝ) (ht : U ≤ t) (htR : t ≤ R) :
      |countError t| ≤ k * intensity R := by
    apply (hu t ((le_max_right 2 u).trans ht)).trans
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.log_le_log (hU.trans_le ht) htR) (by positivity)) hk
  intro a b _ hab hb
  by_cases hU' : U ≤ b
  · let v := max U (a-d)
    have hv : v ≤ b := max_le hU' (by linarith)
    have hv' : U ≤ v := le_max_left _ _
    have hav : a - d ≤ v := le_max_right _ _
    have ha := (abs_le.mp (he v hv' (hv.trans hb))).1
    have hbb := (abs_le.mp (he b hU' hb)).2
    unfold countError at ha hbb
    apply (band_count hd hU' hab).trans
    change (Ncount 0 U : ℝ) + ((Ncount 0 b : ℝ) - Ncount 0 v) ≤ _
    nlinarith only [hn, ha, hbb, main_upper (hU.trans_le hv') hv hb,
      mul_le_mul_of_nonneg_right hav hp.le]
  · have hc : band a b ⊆ Finset.range (Ncount 0 U) := by
      intro j hj
      exact Finset.mem_range.mpr ((ordinate_le_iff_count _ _).mp
        (((mem_hits _ _ _).mp hj).1.trans (le_of_not_ge hU')))
    have hle := (Finset.card_le_card hc).trans_eq (Finset.card_range _)
    apply (show ((band a b).card : ℝ) ≤ Ncount 0 U by exact_mod_cast hle).trans
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)

/-- The quantitative bound from the existing cumulative Riemann–von Mangoldt theorem. -/
theorem absolute_local_upper : ∃ d : ℝ, 0 < d ∧ ∀ᶠ R in atTop, LocalUpper R d := by
  obtain ⟨C,hC,h⟩ := actual_cumulativeRvM
  have he : ErrorBound (C * (2 * Real.pi)) := by
    filter_upwards [h] with t ht
    unfold intensity
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    exact ht
  exact ⟨_, by positivity, local_of_count (by positivity) (show (0:ℝ) < 1 by norm_num) he⟩


/-- Points at which the predicate can change, including isolated level contacts. -/
def Separates (p : ℝ → Prop) (s : Finset ℝ) (R : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → y < R → ¬ (p x ↔ p y) →
    ∃ z ∈ s, x ≤ z ∧ z ≤ y

def part (p : ℝ → Prop) (a b : ℝ) : Set ℝ := {t | t ∈ Ioc a b ∧ p t}

private theorem part_finite (p : ℝ → Prop) (a b : ℝ) :
    volume (part p a b) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show part p a b ⊆ Ioc a b from fun _ h => h.1)).trans_lt
    (by simp [Real.volume_Ioc]))

private theorem part_split {p : ℝ → Prop} (hp : MeasurableSet {t | p t})
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (part p 0 b) =
      volume.real (part p 0 a) + volume.real (part p a b) := by
  have he : part p 0 b = part p 0 a ∪ part p a b := by
    ext t
    simp only [part, mem_ofPred_eq, mem_Ioc, mem_union]
    grind
  rw [he]
  exact measureReal_union (disjoint_left.mpr (fun _ h h' => h'.1.1.not_ge h.1.2))
    (measurableSet_Ioc.inter hp) (part_finite _ _ _) (part_finite _ _ _)

private theorem one_interval {R d a b L : ℝ} {p : ℝ → Prop}
    (hL : 0 ≤ L) (h : UniformUpper R d L) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hc : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, p x ↔ p y) :
    ((hits (fun t => a < t ∧ p t) b).card : ℝ) ≤
      (volume.real (part p a b) + d) * L := by
  have hpos := hL
  by_cases hex : ∃ t ∈ Ioo a b, p t
  · obtain ⟨t,ht,hpt⟩ := hex
    have hsub : Ioo a b ⊆ part p a b :=
      fun x hx => ⟨⟨hx.1,hx.2.le⟩, (hc t ht x hx).mp hpt⟩
    have hlen := measureReal_mono (μ := volume) hsub (part_finite _ _ _)
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)] at hlen
    refine le_trans ?_ ((h a b ha hab hb).trans
      (mul_le_mul_of_nonneg_right (add_le_add hlen le_rfl) hpos))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨ht',hx,_⟩ := (mem_hits _ _ _).mp hj
    exact (mem_hits _ _ _).mpr ⟨ht',hx.le⟩
  · have hl := h b b (ha.trans hab) le_rfl hb
    rw [sub_self,zero_add] at hl
    refine le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left measureReal_nonneg) hpos))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨ht,hx,hp⟩ := (mem_hits _ _ _).mp hj
    exact (mem_hits _ _ _).mpr ⟨ht, le_of_not_gt fun hlt =>
      hex ⟨_,⟨hx,hlt⟩,hp⟩⟩

/-- The loss is at most one local count error per interval. -/
theorem finite_boundary_upper {R d L : ℝ} {p : ℝ → Prop}
    (hR : 1 < R) (hL : 0 ≤ L) (h : UniformUpper R d L) (hp : MeasurableSet {t | p t})
    {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Ioo 0 R) (hc : Separates p s R) :
    ((hits p R).card : ℝ) ≤
      (volume.real (part p 0 R) + ((s.card : ℝ) + 1)*d) * L := by
  have aux (s : Finset ℝ) (b : ℝ) (hb : b ≤ R) (hb0 : 0 ≤ b)
      (hs : ∀ x ∈ s, x ∈ Ioo 0 b) (hc : Separates p s b) :
      ((hits p b).card : ℝ) ≤
        (volume.real (part p 0 b) + ((s.card : ℝ) + 1)*d) * L := by
    induction s using Finset.induction_on_max generalizing b with
    | empty =>
      have hsame : ∀ x ∈ Ioo 0 b, ∀ y ∈ Ioo 0 b, p x ↔ p y := by
        intro x hx y hy
        by_contra hn
        rcases le_total x y with hxy|hyx
        · obtain ⟨z,hz,_⟩ := hc x y hx.1 hxy hy.2 hn
          simp at hz
        · obtain ⟨z,hz,_⟩ := hc y x hy.1 hyx hx.2 (fun he => hn he.symm)
          simp at hz
      have he : hits p b = hits (fun t => 0 < t ∧ p t) b := by
        ext j
        simp only [mem_hits, label_positive, true_and]
      rw [he,Finset.card_empty,Nat.cast_zero,zero_add,one_mul]
      exact one_interval hL h le_rfl hb0 hb hsame
    | insert a s ha ih =>
      have ha' := hs a (Finset.mem_insert_self _ _)
      have hsc : Separates p s a := by
        intro x y hx hxy hy hne
        obtain ⟨z,hz,hxz,hzy⟩ := hc x y hx hxy (hy.trans ha'.2) hne
        refine ⟨z,?_,hxz,hzy⟩
        exact (Finset.mem_insert.mp hz).resolve_left (ne_of_lt (hzy.trans_lt hy))
      have hleft := ih a (ha'.2.le.trans hb) ha'.1.le
        (fun x hx => ⟨(hs x (Finset.mem_insert_of_mem hx)).1, ha x hx⟩) hsc
      have hsame : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, p x ↔ p y := by
        have hlocal (x y : ℝ) (hx : a < x) (hxy : x ≤ y) (hy : y < b) : p x ↔ p y := by
          by_contra hn
          obtain ⟨z,hz,hxz,_⟩ := hc x y (ha'.1.trans hx) hxy hy hn
          have hz' : a < z := hx.trans_le hxz
          exact (Finset.mem_insert.mp hz).elim hz'.ne' (fun hzs => hz'.not_ge (ha _ hzs).le)
        intro x hx y hy
        exact (le_total x y).elim (fun h => hlocal x y hx.1 h hy.2)
          (fun h => (hlocal y x hy.1 h hx.2).symm)
      have hright := one_interval hL h ha'.1.le ha'.2.le hb hsame
      have hsub : hits p b ⊆ hits p a ∪ hits (fun t => a < t ∧ p t) b := by
        intro j hj
        obtain ⟨ht,hp⟩ := (mem_hits _ _ _).mp hj
        rcases le_or_gt (ordinate j) a with hja|hja
        · exact Finset.mem_union_left _ ((mem_hits _ _ _).mpr ⟨hja,hp⟩)
        · exact Finset.mem_union_right _ ((mem_hits _ _ _).mpr ⟨ht,hja,hp⟩)
      have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hm := Nat.cast_le (α := ℝ) |>.mpr hh
      rw [Nat.cast_add] at hm
      have han : a ∉ s := fun ha' => (ha a ha').false
      rw [part_split hp ha'.1.le ha'.2.le, Finset.card_insert_of_notMem han, Nat.cast_add,
        Nat.cast_one]
      apply (hm.trans (add_le_add hleft hright)).trans_eq
      ring
  exact aux s R le_rfl (by linarith) hs hc

def Boundary (p : ℝ → Prop) (R C : ℝ) : Prop :=
  ∃ s : Finset ℝ, (∀ x ∈ s, x ∈ Ioo 0 R) ∧ Separates p s R ∧ (s.card : ℝ)+1 ≤ C*R

theorem boundary_neg {p : ℝ → Prop} {R C : ℝ} (h : Boundary p R C) :
    Boundary (fun t => ¬p t) R C := by
  obtain ⟨s,hs,hc,hn⟩ := h
  exact ⟨s,hs,fun x y hx hxy hy h => hc x y hx hxy hy (fun hm => h (not_congr hm)),hn⟩

def scale (R : ℝ) := R * intensity R / Ncount 0 R

theorem tendsto_scale : Tendsto scale atTop (𝓝 1) := by
  have h := (scaledHeightCount_tendsto zero_le_one).inv₀ one_ne_zero
  rw [inv_one] at h
  unfold scale
  simpa only [scaledHeightCount, one_mul, unfoldedCutoff, intensity,
    inv_div, mul_div_assoc] using h

private theorem deviation_upper {p : ℝ → Prop} {R C d L : ℝ} (hR : 1 < R) (hL : 0 ≤ L)
    (hd : 0 < d) (h : UniformUpper R d L) (hp : MeasurableSet {t | p t}) (hc : Boundary p R C) :
    fraction p R - volume.real (part p 0 R) / R ≤
      |(R * L / (Ncount 0 R : ℝ)) - 1| + C*d*(R * L / (Ncount 0 R : ℝ)) := by
  obtain ⟨s,hs,hc,hn⟩ := hc
  have hcard := finite_boundary_upper hR hL h hp hs hc
  have hpos : 0 < R := by linarith
  have hpart := measureReal_mono (μ := volume)
    (show part p 0 R ⊆ Ioc 0 R from fun _ h => h.1) (by simp [Real.volume_Ioc])
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hpos.le] at hpart
  have hlen : volume.real (part p 0 R) / R ≤ 1 := (div_le_one hpos).mpr hpart
  have hcount := hcard.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hn hd.le)) hL)
  calc
    _ ≤ (volume.real (part p 0 R) + C*R*d) * L / Ncount 0 R -
        volume.real (part p 0 R) / R :=
      sub_le_sub (div_le_div_of_nonneg_right hcount (by positivity)) le_rfl
    _ = volume.real (part p 0 R) / R * ((R * L / (Ncount 0 R : ℝ)) - 1) +
        C*d*(R * L / (Ncount 0 R : ℝ)) := by
      rw [mul_sub, show volume.real (part p 0 R) / R * (R * L / Ncount 0 R) =
        volume.real (part p 0 R) * L / Ncount 0 R by
          rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']]
      ring
    _ ≤ _ := add_le_add (by
      have hp : 0 ≤ volume.real (part p 0 R) / R := div_nonneg measureReal_nonneg hpos.le
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
        (mul_le_of_le_one_left (abs_nonneg _) hlen)) le_rfl

theorem deviation {p : ℝ → Prop} {R C d L : ℝ} (hR : 1 < R) (hL : 0 ≤ L) (hd : 0 < d)
    (hN : 0 < (Ncount 0 R : ℝ)) (h : UniformUpper R d L)
    (hp : MeasurableSet {t | p t}) (hc : Boundary p R C) :
    |fraction p R - volume.real (part p 0 R) / R| ≤
      |(R * L / (Ncount 0 R : ℝ)) - 1| + C*d*(R * L / (Ncount 0 R : ℝ)) := by
  refine abs_le.mpr ⟨?_, deviation_upper hR hL hd h hp hc⟩
  have hn := deviation_upper hR hL hd h (show MeasurableSet {t | ¬ p t} from hp.compl)
    (boundary_neg hc)
  let q := fun t => ¬p t
  have hu : hits p R ∪ hits q R = Finset.range (Ncount 0 R) := by
    ext j
    simp only [Finset.mem_union,mem_hits,Finset.mem_range,← ordinate_le_iff_count,q]
    tauto
  have hi : Disjoint (hits p R) (hits q R) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact ((mem_hits q R j).mp hj').2 ((mem_hits p R j).mp hj).2
  have hf : fraction p R + fraction q R = 1 := by
    unfold fraction
    rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hi, hu,
      Finset.card_range, div_self hN.ne']
  have heu : part p 0 R ∪ part q 0 R = Ioc 0 R := by
    ext t
    simp only [part, mem_union,mem_ofPred_eq,q]
    tauto
  have hei : Disjoint (part p 0 R) (part q 0 R) := disjoint_left.mpr fun _ a b => b.2 a.2
  have hR' : 0 < R := by linarith
  have hv : volume.real (part p 0 R) / R + volume.real (part q 0 R) / R = 1 := by
    rw [← add_div, ← measureReal_union hei (measurableSet_Ioc.inter hp.compl)
      (part_finite _ _ _) (part_finite _ _ _), heu, Real.volume_real_Ioc, sub_zero,
      max_eq_left hR'.le, div_self hR'.ne']
  change fraction q R - volume.real (part q 0 R) / R ≤ _ at hn
  linarith

/-- Littlewood's sublogarithmic remainder in cumulative-count normalization. -/
def Sublog : Prop := ∀ k : ℝ, 0 < k → ErrorBound k

theorem variable_boundary_limit (hsub : Sublog) (p : ℝ → ℝ → Prop) {C : ℝ} (hC : 0 < C)
    (hp : ∀ᶠ R : ℝ in atTop, MeasurableSet {t | p R t} ∧ Boundary (p R) R C) :
    Tendsto (fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := ε / (8*C)
  have hk : 0 < k := by unfold k; positivity
  let d := 2*k+2*k
  have hd : 0 < d := by unfold d; positivity
  have ht := (tendsto_scale.sub_const 1).abs.add (tendsto_scale.const_mul (C*d))
  have hl : |(1:ℝ)-1| + C*d*1 < ε := by
    rw [sub_self, abs_zero, zero_add,mul_one]
    unfold d k
    field_simp
    linarith
  filter_upwards [hp,local_of_count hk.le hk (hsub k hk), ht.eventually (gt_mem_nhds hl),
    count_atTop.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1:ℝ)]
      with R hp h hlt hN hR
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (deviation hR (intensity_pos hR).le hd hN h hp.1 hp.2) hlt

/-- The whole-union estimate has already absorbed all endpoint terms.
The residual alone supplies the repository's endpoint interface. -/
theorem variable_boundary_endpoint (hsub : Sublog) (p : ℝ → ℝ → Prop) {C : ℝ} (hC : 0 < C)
    (hp : ∀ᶠ R : ℝ in atTop, MeasurableSet {t | p R t} ∧ Boundary (p R) R C) :
    MellinSampleSmall.EndpointBudget
      (fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R) := by
  let f := fun R => fraction (p R) R - volume.real (part (p R) 0 R) / R
  have hf : Tendsto f atTop (𝓝 0) := variable_boundary_limit hsub p hC hp
  refine ⟨0, fun _ => 0, fun R => |f R|, tendsto_const_nhds, ?_, ?_⟩
  · simpa only [abs_zero] using hf.abs
  · exact Eventually.of_forall fun R => ⟨∅, fun _ => 0, fun _ => 0, by simp [f]⟩

end RiemannResearch.Analysis.MellinSampleTransfer
