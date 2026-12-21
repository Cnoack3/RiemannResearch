import RiemannResearch.Analysis.VerticalWindowHistogram
import RiemannResearch.Analysis.ActualZeroCountAsymptotics

/-!
# Vertical windows at growing heights

The dyadic and superlinear counts used here come from the project's proof
of Riemann–von Mangoldt. Large widths fail by the dyadic count. At any
fixed width, separated clusters make the volume unbounded.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroCollisionCertificate

theorem count_mono {s t : ℝ} (h : s ≤ t) : Ncount 0 s ≤ Ncount 0 t :=
  Ncount_mono le_rfl h

theorem V_width {T h k : ℝ} (hle : h ≤ k) : V T h ⊆ V T k := by
  intro t ht
  refine ⟨ht.1, ht.2.trans ?_⟩
  exact Nat.sub_le_sub_right (count_mono (by linarith : t + h ≤ t + k)) _

/-- Arbitrarily high clusters exist at every fixed positive length. -/
theorem cluster {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∃ t ≥ A, 2 ≤ delta d t := by
  by_contra! hn
  let B := max A 0
  have hb : 0 ≤ B := le_max_right _ _
  have hc (n : ℕ) : Ncount 0 (B + (n:ℝ) * d) ≤ Ncount 0 B + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := hn (B + n * d)
        ((le_max_left A 0).trans (le_add_of_nonneg_right (by positivity)))
      unfold delta at h'
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      omega
  obtain ⟨C,hC⟩ := eventually_atTop.1
    ((tendsto_height_div_count.eventually (gt_mem_nhds (half_pos hd))).and eventually_count_pos)
  obtain ⟨m,hm⟩ := exists_nat_gt (C / d)
  let n := max m (Ncount 0 B)
  have hn' : C / d < (n : ℝ) := hm.trans_le (by exact_mod_cast le_max_left m (Ncount 0 B))
  have hbig := (div_lt_iff₀ hd).mp hn'
  obtain ⟨h1,h2⟩ := hC (B + n * d) (by linarith)
  have hpos : (0:ℝ) < Ncount 0 (B + n * d) := by exact_mod_cast h2
  have hlt := (div_lt_iff₀ hpos).mp h1
  have hup : (Ncount 0 (B + n * d):ℝ) ≤ (n:ℝ) + n := by
    exact_mod_cast (hc n).trans (Nat.add_le_add_right (le_max_right m (Ncount 0 B)) n)
  nlinarith [mul_le_mul_of_nonneg_left hup hd.le]

theorem volume_unbounded {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ (n:ℝ) * d ≤ volume.real (V T (2*d)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨T,hT,hb⟩ := ih
    obtain ⟨t,ha,hc⟩ := cluster hd (T + 2*d)
    have ht : T < t - d := by linarith
    have hin : Ico (t-d) t ⊆ V t (2*d) := by
      intro u hu
      obtain ⟨hu1,hu2⟩ := hu
      refine ⟨⟨by linarith,hu2.le⟩, hc.trans ?_⟩
      unfold delta
      have h₁ := count_mono hu2.le
      have h₂ := count_mono (by linarith : t + d ≤ u + 2*d)
      omega
    have hs : Disjoint (V T (2*d)) (Ico (t-d) t) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_le.mpr ht) (hy.1.trans hx.1.2)
    have hsub : V T (2*d) ∪ Ico (t-d) t ⊆ V t (2*d) :=
      union_subset (V_mono (by linarith) _) hin
    have hvol := measureReal_mono hsub (V_finite _ _)
    rw [measureReal_def, measure_union hs measurableSet_Ico, ENNReal.toReal_add
      (V_finite _ _) (by simp [Real.volume_Ico]), ← measureReal_def, ← measureReal_def,
      Real.volume_real_Ico, sub_sub_cancel, max_eq_left hd.le] at hvol
    refine ⟨t,by linarith,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left hb _).trans hvol

/-- One shared ordinate fills a whole interval, independently of any
other clusters. This includes y = T. No small gap hypothesis is needed. -/
theorem interval_subset {T h y : ℝ} (hy : y ∈ sites T (2 ≤ ·)) (hh : h ≤ y) :
    Ico (y - h) y ⊆ V T h := by
  classical
  obtain ⟨hs,hm⟩ := mem_sites.mp hy
  have hyt := (support_bounds hs).2
  intro t ht
  obtain ⟨hl,hu⟩ := ht
  refine ⟨⟨(sub_nonneg.mpr hh).trans hl, hu.le.trans hyt⟩, hm.trans ?_⟩
  have hy' : y ≤ t + h := by linarith
  have hk : delta (y-t) t ≤ delta h t := by
    unfold delta
    rw [show t + (y-t) = y by ring]
    exact Nat.sub_le_sub_right (count_mono hy') _
  apply le_trans _ hk
  rw [delta_eq_card (sub_nonneg.mpr hu.le)
    (cutoff_mono (show t + (y-t) ≤ T by linarith))]
  apply Finset.card_le_card
  intro c hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [(Finset.mem_filter.mp hc).2]
  exact ⟨by linarith,hu⟩

theorem full_width_le {T h y : ℝ} (hy : y ∈ sites T (2 ≤ ·)) (hh : h ≤ y) :
    h ≤ volume.real (V T h) := by
  have hv := measureReal_mono (interval_subset hy hh) (V_finite T h)
  rw [Real.volume_real_Ico,sub_sub_cancel] at hv
  exact (le_max_left _ _).trans hv

theorem eventually_two :
    ∀ᶠ t : ℝ in atTop, 2 ≤ Ncount t (2*t) := by
  have hd := Assembly.eventually_N_ge zetaZeroConfig (RvM.riemannVonMangoldt gammaFacts)
  filter_upwards [hd, eventually_ge_atTop (8 * Real.pi),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log (2 * Real.pi))] with t h ht hl
  have ht' : 0 < t := by linarith [Real.pi_pos]
  have he := Assembly.log_eq_l_add ht'
  have hl' : 1 ≤ l t := by linarith
  have hN : t * l t / (4 * Real.pi) ≤ (Ncount t (2*t):ℝ) := by
    simpa only [zetaZeroConfig_N] using h
  have h2 : (2:ℝ) ≤ t * l t / (4 * Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl' ht'.le]
  exact_mod_cast h2.trans hN

/-- Large widths are impossible even if h grows as fast as T. -/
theorem width_bounded :
    ∃ K : ℝ, ∀ T h : ℝ, h ≤ T → volume.real (V T h) < h → h < K := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (eventually_two.and (eventually_ge_atTop (0:ℝ)))
  have ha := (hA A le_rfl).2
  refine ⟨2*A, ?_⟩
  intro T h hT hv
  by_contra! hk
  have hi : Ico 0 h ⊆ V T h := by
    intro t ht
    obtain ⟨ht0,ht1⟩ := ht
    refine ⟨⟨ht0,ht1.le.trans hT⟩, ?_⟩
    let u := max A t
    have hu := (hA u (le_max_left _ _)).1
    have htu : t ≤ u := le_max_right _ _
    have hut : 2 * u ≤ t + h := by
      rcases le_total A t with hh|hh
      · rw [show u = t from max_eq_right hh]
        linarith
      · rw [show u = A from max_eq_left hh]
        linarith
    have ha' := Ncount_mono (a := u) (b := 2*u) (c := t) (d := t + h) htu hut
    have hn := Ncount_add (a := 0) (b := t) (c := t + h) ht0 (by linarith)
    unfold delta
    omega
  have hvol := (measureReal_mono hi (V_finite T h)).trans_lt hv
  rw [Real.volume_real_Ico,sub_zero] at hvol
  exact (not_le.mpr hvol) (le_max_left _ _)

/-- At all sufficiently large successful cutoffs, every admissible width
is small. This conclusion is unconditional. -/
theorem width_forced {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, h ≤ T → volume.real (V T h) < h → h < ε := by
  obtain ⟨K,hK⟩ := width_bounded
  obtain ⟨n,hn⟩ := exists_nat_gt (K / (ε / 2))
  obtain ⟨S,_,hs⟩ := volume_unbounded (half_pos he) n
  rw [show 2 * (ε/2) = ε by ring] at hs
  filter_upwards [eventually_ge_atTop S] with T ht
  intro h hh hv
  by_contra! he'
  have hl := measureReal_mono ((V_mono ht ε).trans (V_width he')) (V_finite T h)
  have h' := (hs.trans hl).trans_lt hv
  linarith [(div_lt_iff₀ (half_pos he)).mp hn, hK T h hh hv]

theorem one_width_iff :
    (∀ A : ℝ, ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h ≤ T ∧ volume.real (V T h) < h) ↔
    RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  rw [← cofinal_iff]
  constructor
  · intro hw A ε he
    obtain ⟨S,hS⟩ := eventually_atTop.mp (width_forced he)
    obtain ⟨T,h,hT,hp,hl,hv⟩ := hw (max S A)
    exact ⟨T,h,(le_max_right _ _).trans hT,hp,hS T ((le_max_left _ _).trans hT) h hl hv,hv⟩
  · intro hc A
    obtain ⟨T,h,hT,hp,hl,hv⟩ := hc (max A 1) 1 zero_lt_one
    exact ⟨T,h,(le_max_left _ _).trans hT,hp,
      hl.le.trans ((le_max_right _ _).trans hT),hv⟩

private theorem uniform_left : ∃ r : ℝ, 0 < r ∧
    ∀ T y : ℝ, y ∈ actualOrdinateSupport T → r ≤ y := by
  classical
  obtain ⟨r,fr,hr⟩ := ((eventually_fine 1).and (small zero_lt_one)).exists
  refine ⟨r,fr.pos,?_⟩
  intro T y hy
  by_cases h : y ≤ 1
  · apply fr.left
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    have hu : c.1.1 ∈ cutoff 1 := mem_cutoff.mpr
      ⟨(mem_cutoff.mp c.1.2).1,(mem_cutoff.mp c.1.2).2.1,h⟩
    exact Finset.mem_image.mpr ⟨⟨⟨c.1.1,hu⟩,c.2⟩,Finset.mem_univ _,rfl⟩
  · exact hr.le.trans (le_of_not_ge h)

/-- For all sufficiently large T a width in the full range 0 < h ≤ T
succeeds exactly at critical simple cutoffs.
The implication from a single successful width needs no assumption on h
relative to any local gap. -/
theorem eventually_cutoff_iff :
    ∀ᶠ T : ℝ in atTop, (∃ h : ℝ, 0 < h ∧ h ≤ T ∧ volume.real (V T h) < h) ↔
      ∀ z ∈ cutoff T, z.re = 1 / 2 ∧ zeroMult z = 1 := by
  classical
  obtain ⟨r,hr,hl⟩ := uniform_left
  filter_upwards [width_forced hr, eventually_gt_atTop (0:ℝ)] with T hw ht
  rw [← bad_eq_zero_iff]
  constructor
  · rintro ⟨h,_,hle,hv⟩
    by_contra hn
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    have hh := (hw h hle hv).le.trans (hl T y (mem_sites.mp hy).1)
    exact (not_le.mpr hv) (full_width_le hy hh)
  · intro hz
    obtain ⟨h,f,hh⟩ := ((eventually_fine T).and (small ht)).exists
    exact ⟨h,f.pos,hh.le,f.lt_iff.mpr hz⟩

/-- info: 'RiemannResearch.Analysis.VerticalWindows.width_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_forced

/-- info: 'RiemannResearch.Analysis.VerticalWindows.one_width_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_width_iff

/-- info: 'RiemannResearch.Analysis.VerticalWindows.eventually_cutoff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_cutoff_iff

end RiemannResearch.Analysis.VerticalWindows
