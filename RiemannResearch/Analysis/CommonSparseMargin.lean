/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonMovingCutoff
import RiemannResearch.Analysis.CommonPrimeWindow
import RiemannResearch.Analysis.CommonEnsembleCut
import RiemannResearch.Analysis.CommonOrdinateGram
import RiemannResearch.Analysis.CommonOverlap
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.TwinBlockCut
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# A vanishing one-sided error against all disjoint competitors

Chebyshev's upper bound on each marginal saves two logarithms. The
lower bound for the signed gap is independent of the actual number of
twins. Strict positivity along an unbounded sequence is still open.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.Common
open Real ActualZeroOrdinate

theorem sparse_supports :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ((lower x).card : ℝ) ≤ C*x/log x ∧ ((upper x).card : ℝ) ≤ C*x/log x := by
  have hC := log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨2*(log 4+1),by positivity,?_⟩
  have htop : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [htop.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0:ℝ) < 1)),eventually_gt_atTop (2:ℝ)] with x h hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hpr : ((Nat.primesLE ⌊2*x⌋₊).card:ℝ) ≤ 2*(log 4+1)*x/log x := by
    rw [Nat.primesLE_card_eq_primeCounting]
    refine le_trans h ?_
    have hm : log x ≤ log (2*x) := log_le_log hx0 (by linarith)
    calc
      _ ≤ (log 4+1)*(2*x)/log x := div_le_div_of_nonneg_left (by positivity) hl hm
      _ = _ := by ring
  constructor
  · refine le_trans (Nat.cast_le.mpr ?_) hpr
    apply card_le_card_of_injOn (fun r : ℕ => r-2)
    · intro r hr
      obtain ⟨hs,hp⟩ := mem_filter.mp hr
      exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.sub_le _ _)
        (mem_Ioc.mp (sites_subset x hs)).2,hp⟩
    · intro r hr s hs he
      have h1 := Nat.Prime.two_le (mem_filter.mp hr).2
      have h2 := Nat.Prime.two_le (mem_filter.mp hs).2
      change r-2 = s-2 at he
      omega
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hpr
    intro r hr
    obtain ⟨hs,hp⟩ := mem_filter.mp hr
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (sites_subset x hs)).2,hp⟩

/-- The competitors need no primality condition. -/
theorem sparse_cross (rh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, x ≤ T → log T ≤ 4*x →
      ∀ Y ⊆ sites x, Y.card = (upper x).card →
        |cross T (lower x) Y - (Y ∩ lower x).card| ≤ D*x^3/((log x)^2*T) := by
  obtain ⟨K,hK,h⟩ := uniform_window_entry rh
  obtain ⟨C,hC,hc⟩ := sparse_supports
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.and eventually_count_pos)
  refine ⟨C^2*K,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop X,eventually_gt_atTop (1:ℝ)] with x hs hx hx1
  intro T ht hL Y hy hk
  have hx0 : 0 < x := by linarith
  have ht0 := hx0.trans_le ht
  have hl := log_pos hx1
  obtain ⟨hE,hn⟩ := hX T (hx.trans ht)
  have ha : lower x ⊆ window x := (filter_subset _ _).trans (sites_subset x)
  refine (cross_error ha (hy.trans (sites_subset x)) hn (hE x hx1.le hL)).trans ?_
  calc
    _ ≤ (C*x/log x)*(C*x/log x)*(K*x/T) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (sub_le_self _ (by positivity)).trans ?_
      rw [hk]
      exact mul_le_mul hs.1 hs.2 (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

/-- Uniform absolute error on a band beginning two logarithms below cubic. -/
theorem sparse_height (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ,
      L*x^3/(log x)^2 ≤ T → T ≤ x^3 →
      ∀ Y ⊆ sites x, Y.card = (upper x).card →
        |cross T (lower x) Y - (Y ∩ lower x).card| < ε := by
  obtain ⟨D,hD,h⟩ := sparse_cross rh
  let L := D/ε+1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hD' : D < ε*L := by unfold L; field_simp; linarith
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro T ht hu Y hy hk
  have x0 : 0 < x := by linarith
  have hl := log_pos hx1
  have h1 : x ≤ T := by
    apply le_trans _ ht
    rw [le_div_iff₀ (by positivity : 0 < (log x)^2)]
    calc
      _ ≤ x*x^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl.le (log_le_self x0.le) 2) x0.le
      _ = 1*x^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (by positivity)
  have ht0 := x0.trans_le h1
  have h2 : log T ≤ 4*x := by
    apply (log_le_log ht0 hu).trans
    rw [log_pow]
    push_cast
    linarith [log_le_self x0.le]
  refine lt_of_le_of_lt (hx T h1 h2 Y hy hk) ?_
  rw [div_lt_iff₀ (by positivity : 0 < (log x)^2*T)]
  have hv := (div_le_iff₀ (by positivity : 0 < (log x)^2)).mp ht
  calc
    _ < ε*L*x^3 := mul_lt_mul_of_pos_right hD' (by positivity)
    _ = ε*(L*x^3) := by ring
    _ ≤ ε*(T*(log x)^2) := mul_le_mul_of_nonneg_left hv he.le
    _ = _ := by ring

def primeHeight (x : ℝ) := x^3 / log x

theorem prime_accuracy (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ Y ⊆ sites x, Y.card = (upper x).card →
      |cross (primeHeight x) (lower x) Y - (Y ∩ lower x).card| < ε := by
  obtain ⟨L,hL,h⟩ := sparse_height rh he
  filter_upwards [h,tendsto_log_atTop.eventually_ge_atTop L,eventually_gt_atTop (1:ℝ)]
    with x hx hl hx1
  have x0 : 0 < x := by linarith
  have hl0 := log_pos hx1
  apply hx
  · unfold primeHeight
    field_simp
    exact hl
  · unfold primeHeight
    exact div_le_self (by positivity) (hL.trans hl)

/-- The observed score lies above every disjoint competitor up to
arbitrarily small additive error. No twin hypothesis is used. -/
theorem near_margin (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ Y ∈ family (sites x) (lower x) (upper x).card 0,
      cross (primeHeight x) (lower x) Y - ε <
        cross (primeHeight x) (lower x) (upper x) := by
  filter_upwards [prime_accuracy rh (show 0 < ε/2 by positivity)] with x hx
  intro Y hy
  obtain ⟨⟨hs,hk⟩,hz⟩ := mem_family.mp hy
  have hb := (abs_lt.mp (hx (upper x) (filter_subset _ _) rfl)).1
  have ha := (abs_lt.mp (hx Y hs hk)).2
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at ha
  linarith [Nat.cast_nonneg (α := ℝ) ((upper x ∩ lower x).card)]

/-- A single fixed positive level of the observed wave suffices.
No optimizer or competitor occurs in the remaining signed inequality. -/
theorem prime_wave_iff (rh : RiemannHypothesis) :
    (∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) ↔
      ∃ᶠ x : ℝ in atTop, 1/2 < cross (primeHeight x) (lower x) (upper x) := by
  have h := prime_accuracy rh (show (0:ℝ) < 1/2 by norm_num)
  constructor
  · intro ht
    apply ((frequently_internal ht).and_eventually h).mono
    rintro x ⟨hi,hx⟩
    have hb := (abs_lt.mp (hx (upper x) (filter_subset _ _) rfl)).1
    rw [aligned_card] at hb
    have hp : (1:ℝ) ≤ (pairStarts (primeRows x)).card := by
      exact_mod_cast (show 1 ≤ (pairStarts (primeRows x)).card from hi)
    linarith
  · intro ht
    apply unbounded_twins_of_ensemble_margin
    apply (ht.and_eventually h).mono
    rintro x ⟨hi,hx⟩
    refine ⟨primeHeight x,(separates_iff ..).mpr ?_⟩
    intro Y hy
    obtain ⟨⟨hs,hk⟩,hz⟩ := mem_family.mp hy
    have ha := (abs_lt.mp (hx Y hs hk)).2
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at ha
    linarith

#print axioms sparse_cross
#print axioms near_margin
#print axioms prime_wave_iff

end RiemannResearch.Analysis.OneOrdinate.Common
