import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunRiseSaving
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSelfAlias
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact two-position tests at the edge of the zero strip

A fixed leading zero that persists at adjacent slopes is eventually
visible on every progression. At the exact leading rate the fixed
multiplicative constant in the test absorbs the bounded trace.
The resulting endpoint is closed. The classification is uniform for
bounded corrections, giving every successful slope in a quadratic band.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private theorem excess_le_gap {j : ℕ} (hj : 4 ≤ j) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) :
    riseExcess j ≤ (maximalDisplacement - rate j z) * j := by
  unfold riseExcess
  linarith only [riseSaving_le_line hj hz, savingLine_eq z (show 0 < j by omega)]

private theorem edge_gap {z : ℂ} (he : z.re - 1/2 = maximalDisplacement)
    {j : ℕ} (hj : 0 < j) :
    (maximalDisplacement - rate j z) * j = riseIntercept z := by
  have h := savingLine_centered z j
  rw [he,sub_self,zero_mul,zero_add,savingLine_eq z hj] at h
  linarith only [h]

/-- If the edge is attained, the lowest edge zero eventually sets
the exact threshold, simultaneously on every progression. -/
theorem pair_threshold_of_stable {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T)
    (he : z.re - 1/2 = maximalDisplacement) (hd : 0 < maximalDisplacement)
    (hs : ∀ᶠ j : ℕ in atTop, riseExcess j = riseIntercept z) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u →
      (expRiseWindows (testValuation j k) 2 u ↔ rate j z ≤ u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (N+5), fixed_mode_above hz (hd.trans_eq he.symm),
    eventually_no_self (-z.im/Real.pi) (-z.im*z.re/(2*Real.pi))] with j hj hm hn
  have hp : 0 < j := by omega
  have hp' : 0 < (j:ℝ) := by positivity
  have hmax (w : ℂ) (hw : w ∈ modes j) : rate j w ≤ rate j z := by
    have h := excess_le_gap (show 4 ≤ j by omega) hw
    rw [hN j (by omega), ← edge_gap he hp] at h
    exact le_of_not_gt fun h' => h.not_gt
      (mul_lt_mul_of_pos_right (sub_lt_sub_left h' _) hp')
  have hu {w : ℂ} (hw : w ∈ modes j) (ht : rate j w = rate j z) : w = z := by
    have hl := excess_le_gap (show 4 ≤ j-1 by omega) hw
    rw [hN (j-1) (by omega), ← edge_gap he (show 0 < j-1 by omega)] at hl
    have hc := rate_crossing z w (show 0 < j-1 by omega) hp
    rw [ht,sub_self,mul_zero,Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one,
      show (j:ℝ) - ((j:ℝ)-1) = 1 by ring, one_mul] at hc
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hl
    have hr : w.re = z.re := by
      linarith only [hl,hc,he,(le_abs_self _).trans (displacement_le_maximal hw)]
    refine Complex.ext hr ?_
    have hw' := (mem_cutoff.mp hw).2.1
    have hz' := (mem_cutoff.mp hz).2.1
    unfold rate at ht
    rw [hr] at ht
    field_simp at ht
    nlinarith only [ht,hw',hz']
  intro k u h₀
  constructor
  · intro h
    by_contra! hh
    exact hn k (expRiseWindows.self_alias_of_unique (by omega : 4 ≤ j) hm.1 hmax hu h₀ hh h)
  · intro h
    obtain ⟨hv,hv'⟩ := testValuation_spec (by omega : 4 ≤ j) k
    exact expRiseWindows_of_le_rates hv hv' h₀ (fun w hw => (hmax w hw).trans h) 2

private theorem pair_necessary (hd : 0 < maximalDisplacement) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∀ A : ℝ, A ≤ B → 0 ≤ maximalDisplacement - A / j →
      expRiseWindows (testValuation j k) 2 (maximalDisplacement - A / j) →
      A ≤ riseExcess j := by
  by_cases h : ∃ T : ℝ, ∃ z ∈ cutoff T, z.re - 1/2 = maximalDisplacement
  · obtain ⟨T,z,hz,he⟩ := h
    obtain ⟨w,hw,hw',_,hs⟩ := riseExcess_stabilizes hd hz he
    filter_upwards [pair_threshold_of_stable hw hw' hd hs, hs,
      eventually_gt_atTop (0 : ℕ)] with j ht hj hp
    intro k A _ h₀ ha
    have hh := (ht k _ h₀).mp ha
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < (j:ℝ)), edge_gap hw' hp] at hh
    exact hh.trans_eq hj.symm
  · have hn : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re - 1/2 ≠ maximalDisplacement :=
      fun T z hz he => h ⟨T,z,hz,he⟩
    filter_upwards [(riseExcess_atTop hd hn).eventually (eventually_ge_atTop B)] with j hj
    exact fun _ _ hA _ _ => hA.trans hj

/-- A single freely chosen progression with two positions detects the
closed endpoint uniformly for every correction A ≤ B. -/
theorem expRiseWindows_edge_iff (hd : 0 < maximalDisplacement) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∀ A : ℝ, A ≤ B →
      (expRiseWindows (testValuation j k) 2 (maximalDisplacement - A / j) ↔
        ∀ z ∈ cutoff (|B|+4), z.re - 1/2 = maximalDisplacement → A ≤ riseIntercept z) := by
  have ht : Tendsto (fun j : ℕ => maximalDisplacement * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually (eventually_ge_atTop B),
    pair_necessary hd B, riseExcess_localize hd B] with j hj hb hn hl
  intro k A hA
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h₀ : 0 ≤ maximalDisplacement - A / j :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (hA.trans hb))
  constructor
  · exact fun h _ hz he => (hn k A hA h₀ h).trans (riseExcess_le_intercept hj hz he)
  · intro h
    have ha : A ≤ riseExcess j := by
      by_contra! hh
      obtain ⟨z,hz,he,hq⟩ := hl (hh.le.trans hA)
      exact hh.not_ge ((h z hz he).trans_eq hq.symm)
    obtain ⟨hv,hv'⟩ := testValuation_spec hj k
    refine expRiseWindows_of_le_rates hv hv' h₀ ?_ 2
    intro z hz
    rw [le_sub_comm,div_le_iff₀ hp]
    exact ha.trans (excess_le_gap hj hz)

/-- Exact slope membership in the moving quadratic band, including ties
at the threshold. The same finite set of zeros works for the whole band. -/
theorem expBandPairs_edge_iff (hd : 0 < maximalDisplacement) {A : ℝ} (ha : 0 ≤ A) :
    ∀ᶠ M : ℕ in atTop, ∀ j ∈ Finset.Icc M (M^2),
      (j ∈ expBandPairs (maximalDisplacement - A / (M:ℝ)^2) M ↔
        ∀ z ∈ cutoff (|A|+4), z.re - 1/2 = maximalDisplacement →
          A * j ≤ riseIntercept z * (M:ℝ)^2) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (expRiseWindows_edge_iff hd A)
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  intro j hj
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hp : 0 < M := by omega
  have hq : 0 < j := by omega
  have hp' : 0 < (M:ℝ)^2 := by positivity
  let B := A * j / (M:ℝ)^2
  have hb : B ≤ A := (div_le_iff₀ hp').mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) ha)
  have he : A / (M:ℝ)^2 = B / j := by
    unfold B
    field_simp
    <;> ring
  rw [expBandPairs,Finset.mem_filter,and_iff_right hj,he]
  constructor
  · rintro ⟨k,hk⟩ z hz hδ
    exact (div_le_iff₀ hp').mp ((hN j (by omega) k B hb).mp hk z hz hδ)
  · intro h
    exact ⟨0,(hN j (by omega) 0 B hb).mpr (fun z hz hδ =>
      (div_le_iff₀ hp').mpr (h z hz hδ))⟩

#print axioms pair_threshold_of_stable
#print axioms expRiseWindows_edge_iff
#print axioms expBandPairs_edge_iff

end RiemannResearch.Analysis.PrimeRuns
