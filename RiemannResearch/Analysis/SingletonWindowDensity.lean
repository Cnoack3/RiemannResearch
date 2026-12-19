import RiemannResearch.Analysis.AnchoredProduct

/-! Counting windows with exactly one occurrence. The scan uses all labels,
including multiple copies. Its upper bound requires no RH. Under RH the bound
is attained at every sufficiently small positive width, separately for each T. -/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SingletonWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroHorizontalEnergy
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
open RiemannResearch.RH.ParetoHorizontalZeroBridge

def hits (T h t : ℝ) : Finset (Copies T) := by
  classical
  exact Finset.univ.filter (fun c => t ∈ Ico (copyOrdinate T c - h) (copyOrdinate T c))

def single (T h t : ℝ) : ℝ := if (hits T h t).card = 1 then 1 else 0

def scan (T h : ℝ) : ℝ := (∫ t : ℝ, single T h t) / h

private def major (T h t : ℝ) : ℝ :=
  ∑ c ∈ simpleCriticalCopies T,
    (Ico (copyOrdinate T c - h) (copyOrdinate T c)).indicator (fun _ => (1:ℝ)) t

open Classical in
private theorem major_eq (T h t : ℝ) :
    major T h t = ((hits T h t ∩ simpleCriticalCopies T).card : ℝ) := by
  classical
  have he : hits T h t ∩ simpleCriticalCopies T =
      (simpleCriticalCopies T).filter
        (fun c => t ∈ Ico (copyOrdinate T c - h) (copyOrdinate T c)) := by
    ext c
    simp [hits, and_comm]
  rw [he]
  unfold major
  simp only [Set.indicator, ← Finset.sum_filter]
  simp

private theorem major_integrable (T h : ℝ) : Integrable (major T h) := by
  unfold major
  apply integrable_finsetSum
  intro i _
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem major_integral (T : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, major T h t) = (simpleCriticalCount T : ℝ) * h := by
  unfold major
  rw [integral_finsetSum]
  · simp [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
      smul_eq_mul, max_eq_left hh.le, simpleCriticalCount]
  · intro c _
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem single_le (T h t : ℝ) : single T h t ≤ major T h t := by
  classical
  rw [major_eq]
  unfold single
  split
  · rename_i he
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp he
    have hm : c ∈ hits T h t := by simp [hc]
    have hs : c ∈ simpleCriticalCopies T := by
      by_contra hn
      obtain ⟨d,hd,hdc⟩ := exceptional_has_companion T c hn
      have hw := (Finset.mem_filter.mp hm).2
      rw [hdc] at hw
      have hh : d ∈ hits T h t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
      rw [hc, Finset.mem_singleton] at hh
      exact hd hh.symm
    exact_mod_cast (show 1 ≤ (hits T h t ∩ simpleCriticalCopies T).card from
      Finset.card_pos.mpr ⟨c,Finset.mem_inter.mpr ⟨hm,hs⟩⟩)
  · exact Nat.cast_nonneg _

theorem scan_le (T : ℝ) {h : ℝ} (hh : 0 < h) :
    scan T h ≤ simpleCriticalCount T := by
  apply (div_le_iff₀ hh).mpr
  rw [← major_integral T hh]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun t => by unfold single; split <;> norm_num)
    (major_integrable T h) (Eventually.of_forall (single_le T h))

private theorem unique_RH (rh : RiemannHypothesis) {T : ℝ} {c d : Copies T}
    (hc : c ∈ simpleCriticalCopies T) (he : copyOrdinate T c = copyOrdinate T d) :
    c = d := by
  classical
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  have hd := hall T d.1.1 d.1.2
  have hl : c.1.1.re = 1 / 2 := (Finset.mem_filter.mp hc).2.1
  have hm : zeroMult c.1.1 = 1 := (Finset.mem_filter.mp hc).2.2
  rcases c with ⟨c,i⟩
  rcases d with ⟨d,j⟩
  have hp : c = d := Subtype.ext (Complex.ext (hl.trans hd.symm) he)
  subst d
  have hi := i.isLt
  have hj := j.isLt
  change zeroMult c.1 = 1 at hm
  have hij : i = j := Fin.ext (by omega)
  cases hij
  rfl

theorem exact_scan_RH (rh : RiemannHypothesis) (T : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r → scan T h = simpleCriticalCount T := by
  classical
  let gap (p : Copies T × Copies T) := |copyOrdinate T p.1 - copyOrdinate T p.2|
  let gaps := (Finset.univ.image gap).filter (fun v => 0 < v)
  let s := insert (1:ℝ) gaps
  have hn : s.Nonempty := Finset.insert_nonempty _ _
  let r := s.min' hn
  have hr : 0 < r := by
    rcases Finset.mem_insert.mp (Finset.min'_mem s hn) with he|he
    · change 0 < s.min' hn
      rw [he]
      exact zero_lt_one
    · exact (Finset.mem_filter.mp he).2
  refine ⟨r,hr,?_⟩
  intro h hh hle
  have eq : single T h = major T h := by
    funext t
    apply le_antisymm (single_le T h t)
    rw [major_eq]
    by_cases hx : (hits T h t ∩ simpleCriticalCopies T).Nonempty
    · obtain ⟨c,hc⟩ := hx
      obtain ⟨hw,hs⟩ := Finset.mem_inter.mp hc
      have he : hits T h t = {c} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hw,?_⟩
        intro d hd
        symm
        apply unique_RH rh hs
        by_contra hne
        have hg : gap (c,d) ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(c,d),Finset.mem_univ _,rfl⟩,abs_pos.mpr (sub_ne_zero.mpr hne)⟩
        have hsmall : h ≤ gap (c,d) :=
          hle.trans (Finset.min'_le s _ (Finset.mem_insert_of_mem hg))
        obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨hc',hd'⟩ := (Finset.mem_filter.mp hd).2
        apply (not_lt_of_ge hsmall)
        change |copyOrdinate T c - copyOrdinate T d| < h
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      simp [single, he, hs]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx]
      unfold single
      split <;> simp
  unfold scan
  rw [eq, major_integral T hh, mul_div_cancel_right₀ _ hh.ne']

/-- A one-sided bound on the mass of singleton windows suffices unconditionally. -/
theorem density_of_singleton_lower (w : ℝ → ℝ) (hw : ∀ᶠ T in atTop, 0 < w T)
    (lower : ℝ → ℝ) (hl : Tendsto lower atTop (𝓝 1))
    (hb : ∀ᶠ T in atTop, lower T ≤ scan T (w T) / (Ncount 0 T : ℝ)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hw,hb] with T ht h
    exact h.trans (div_le_div_of_nonneg_right (scan_le T ht) (Nat.cast_nonneg _))
  · filter_upwards [eventually_count_pos] with T ht
    apply (div_le_one (Nat.cast_pos.mpr ht)).mpr
    exact_mod_cast (simpleCriticalCount_le_criticalLineCount T).trans
      (criticalLineCount_le_count T)

/-- The width may depend on height, with no fixed-scale uniformity required. -/
theorem density_iff_scan_RH (rh : RiemannHypothesis) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∃ w : ℝ → ℝ, (∀ T, 0 < w T) ∧
      Tendsto (fun T => scan T (w T) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  constructor
  · intro hl
    choose w hw he using exact_scan_RH rh
    refine ⟨w,hw,hl.congr' (Eventually.of_forall fun T => ?_)⟩
    dsimp only
    rw [he T (w T) (hw T) le_rfl]
  · rintro ⟨w,hw,hl⟩
    exact density_of_singleton_lower w (Eventually.of_forall hw) _ hl
      (Eventually.of_forall fun _ => le_rfl)

#print axioms scan_le
#print axioms exact_scan_RH
#print axioms density_of_singleton_lower
#print axioms density_iff_scan_RH

end RiemannResearch.Analysis.SingletonWindowDensity
