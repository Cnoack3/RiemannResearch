import RiemannResearch.Analysis.SingletonWindowDensity
import RiemannResearch.Analysis.MontgomeryTaylorMicroscopicDensity
import RiemannResearch.Analysis.HardyZPackedScore

/-! # Lower bound on the singleton scan at all sufficiently fine widths

The normalized scan divides the singleton length by the physical width
and by the number of occurrences. The width threshold may depend on T.
Alpöge--Furman (arXiv:2608.13637, Theorem D) supplies the cumulative
multiplicity-aware baseline. HardyZPackedScore improves that input by
pairing rows of the same arithmetic matrix.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.SingletonOverlap
open ActualZeroOrdinate ActualZeroCollisionCertificate SingletonWindowDensity OrdinateCollisionCertificate
open MontgomeryPositiveGap CriticalSignDetector

/-- Identify the occurrence convention with the root convention at order one. -/
theorem copy_count_eq (T : ℝ) : simpleCriticalCount T = N0simple 0 T := by
  classical
  let p : Copies T → ℂ := fun c => c.1.1
  have he : ↑((simpleCriticalCopies T).image p) =
      zerosIn 0 T ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1} := by
    ext ρ
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨hl,hm⟩ := (Finset.mem_filter.mp hc).2
      exact ⟨⟨mem_cutoff.mp c.1.2,hl⟩,hm⟩
    · rintro ⟨⟨hz,hl⟩,hm⟩
      have hc : ρ ∈ cutoff T := mem_cutoff.mpr hz
      let c : Copies T := ⟨⟨ρ,hc⟩,⟨0,multiplicity_pos hc⟩⟩
      exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hm⟩,rfl⟩
  have hi : Set.InjOn p ↑(simpleCriticalCopies T) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb h
    have hab : a = b := Subtype.ext h
    subst b
    have hm : zeroMult a.1 = 1 := (Finset.mem_filter.mp ha).2.2
    have hi : i.val < zeroMult a.1 := i.isLt
    have hj : j.val < zeroMult a.1 := j.isLt
    have e : i = j := Fin.ext (by omega)
    rw [e]
  rw [N0simple, ← he, Set.ncard_coe_finset, Finset.card_image_of_injOn hi]
  rfl

theorem fine_singleton_RH (rh : RiemannHypothesis) {b : ℝ} (hb : b < packedFraction) :
    ∀ᶠ T : ℝ in atTop, ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r →
      b < scan T h / (Ncount 0 T : ℝ) := by
  obtain ⟨T₀,hT₀⟩ := packed_cumulative ((packedFraction - b)/2) (by linarith)
  filter_upwards [eventually_ge_atTop T₀, eventually_count_pos] with T ht hn
  obtain ⟨r,hr,he⟩ := exact_scan_RH rh T
  refine ⟨r,hr,fun h hp hs => ?_⟩
  rw [he _ hp hs, copy_count_eq]
  have hn' : (0:ℝ) < Ncount 0 T := by exact_mod_cast hn
  rw [lt_div_iff₀ hn']
  refine lt_of_lt_of_le ?_ (hT₀ T ht)
  exact mul_lt_mul_of_pos_right (by linarith only [hb]) hn'

theorem fine_singleton_672501827 (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r →
      672501827/1000000000 < scan T h / (Ncount 0 T : ℝ) := by
  apply fine_singleton_RH rh
  unfold packedFraction overlapRate
  rw [lt_div_iff₀ (by norm_num)]
  linarith only [montgomeryTaylor_fraction_gt_1345001_div_2000000]

end RiemannResearch.Analysis.SingletonOverlap
