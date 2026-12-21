import RiemannResearch.Analysis.VerticalWindowWitness
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reducing the unbounded prefix test to separate dyadic tests

Platt and Trudgian, The Riemann hypothesis is true up to 3·10^12,
Bull. Lond. Math. Soc. (2021), https://doi.org/10.1112/blms.12460,
report simplicity as well as criticality. The numerical verification is
an explicit external hypothesis. The smaller exact base is supplied by
VerticalWindowWitness. The dyadic estimates remain open in both versions.
-/

noncomputable section
open Zeta23 MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Keep the starts just below the lower endpoint of a shell. Without
these starts a multiple zero arbitrarily close to U could be missed. -/
def ShellPass (U : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ h ≤ U ∧ volume.real (V (2 * U) h ∩ Icc (U - h) (2 * U)) < h

theorem ShellPass.simple {U : ℝ} (hs : ShellPass U)
    {z : ℂ} (hz : z ∈ cutoff (2 * U)) (hl : U ≤ z.im) : zeroMult z = 1 := by
  classical
  obtain ⟨h,_,hh,hv⟩ := hs
  by_contra he
  have hy := multiple_site hz he
  have hi : Ico (z.im - h) z.im ⊆ V (2 * U) h ∩ Icc (U - h) (2 * U) := by
    intro t ht
    exact ⟨interval_subset hy (hh.trans hl) ht,
      (sub_le_sub_right hl h).trans ht.1,ht.2.le.trans (mem_cutoff.mp hz).2.2⟩
  have hf : volume (V (2 * U) h ∩ Icc (U - h) (2 * U)) ≠ ⊤ :=
    (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (V_finite _ _)) |>.ne
  have hvol := (measureReal_mono hi hf).trans_lt hv
  rw [Real.volume_real_Ico,sub_sub_cancel] at hvol
  exact hvol.not_ge (le_max_left _ _)

def TailPass (H : ℝ) : Prop := ∀ n : ℕ, ShellPass (2 ^ n * H)

theorem tail_iff (rh : RiemannHypothesis) {H : ℝ} (hH : 0 < H)
    (init : ∀ z ∈ cutoff H, zeroMult z = 1) :
    TailPass H ↔ ∀ A : ℝ, ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h ≤ T ∧ volume.real (V T h) < h := by
  rw [one_width_iff,← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro hs
    have hstep (n : ℕ) : ∀ z ∈ cutoff (2 ^ n * H), zeroMult z = 1 := by
      induction n with
      | zero => simpa using init
      | succ n ih =>
        rw [pow_succ',mul_assoc]
        intro z hz
        by_cases hl : 2 ^ n * H ≤ z.im
        · exact (hs n).simple hz hl
        · exact ih z (mem_cutoff.mpr
            ⟨(mem_cutoff.mp hz).1,(mem_cutoff.mp hz).2.1,(lt_of_not_ge hl).le⟩)
    intro T z hz
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T / H) (by norm_num : (1:ℝ) < 2)
    exact ⟨RH_implies_on_line rh (mem_cutoff.mp hz).1,
      hstep n z (cutoff_mono ((div_lt_iff₀ hH).mp hn).le hz)⟩
  · intro hall n
    let U := 2 ^ n * H
    have hp : 0 < U := by unfold U; positivity
    have he := (bad_eq_zero_iff (2 * U)).mpr (hall _)
    obtain ⟨h,f,hh⟩ := ((eventually_fine (2 * U)).and (small hp)).exists
    refine ⟨h,f.pos,hh.le,?_⟩
    change volume.real (V (2 * U) h ∩ Icc (U - h) (2 * U)) < h
    simpa [f.empty_of_zero he] using f.pos

/-- The internal base case consumes only RH. -/
theorem one_width_of_dyadic (rh : RiemannHypothesis) (ht : TailPass (2583 / 100)) :
    ∀ A : ℝ, ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h ≤ T ∧ volume.real (V T h) < h :=
  (tail_iff rh (by norm_num) (simple_through_2583 rh)).mp ht

/-- Exactly the finite data required from the published computation. -/
def PlattTrudgianInput : Prop :=
  ∀ z ∈ cutoff (3 * 10 ^ 12), z.re = 1 / 2 ∧ zeroMult z = 1

theorem published_range (pt : PlattTrudgianInput) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ T : ℝ, T ≤ 3 * 10 ^ 12 → V T h = ∅ := by
  have he := (bad_eq_zero_iff _).mpr pt
  filter_upwards [eventually_fine (3 * 10 ^ 12)] with h f T ht
  have hs := V_mono ht h
  rw [f.empty_of_zero he] at hs
  exact Set.eq_empty_of_subset_empty hs

theorem simple_of_published_base (rh : RiemannHypothesis) (pt : PlattTrudgianInput)
    (ht : TailPass (3 * 10 ^ 12)) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  have hb := (tail_iff rh (H := 3 * 10 ^ 12) (by norm_num) (fun z hz => (pt z hz).2)).mp ht
  exact (one_width_iff.mp hb).2

/-- info: 'RiemannResearch.Analysis.VerticalWindows.tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_iff

/-- info: 'RiemannResearch.Analysis.VerticalWindows.one_width_of_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_width_of_dyadic

/-- info: 'RiemannResearch.Analysis.VerticalWindows.published_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms published_range

/-- info: 'RiemannResearch.Analysis.VerticalWindows.simple_of_published_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_published_base

end RiemannResearch.Analysis.VerticalWindows
