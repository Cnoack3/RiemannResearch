/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonPrimeWindow
import RiemannResearch.Analysis.CommonEnsembleCut
import RiemannResearch.Analysis.CommonOrdinateGram
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One polynomial cutoff for every support and every overlap budget

On (x,2x] there is no off-diagonal integral ratio. Apply the repository's
uniform rational Landau estimate to the actual common ordinate ensemble.
The cutoff depends on the window alone. Multiplicities are allowed.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.Common
open Real Zeta23 ActualZeroOrdinate

theorem window_bounds {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ window x) :
    x < (n : ℝ) ∧ (n:ℝ) ≤ 2*x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  exact ⟨Nat.lt_of_floor_lt hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith))⟩

theorem window_ratio {x : ℝ} (hx : 1 ≤ x) {n m : ℕ}
    (hn : n ∈ window x) (hm : m ∈ window x) (hlt : m < n) :
    1 ≤ m ∧ ¬ m ∣ n ∧ log ((n:ℝ)/m) ≤ 1 ∧ 1 / log ((n:ℝ)/m) ≤ 2*x := by
  obtain ⟨hl,hu⟩ := window_bounds hx hn
  obtain ⟨hl',_⟩ := window_bounds hx hm
  have h0 : 0 < (m:ℝ) := by linarith
  have h1 : 0 < (n:ℝ) := by linarith
  have h2 : (n:ℝ) < 2*m := by linarith
  have h3 : n < 2*m := by exact_mod_cast h2
  have h4 : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  refine ⟨by omega,?_,?_,?_⟩
  · intro hd
    have hd' : m ∣ n-m := Nat.dvd_sub hd (dvd_refl _)
    have hle := Nat.le_of_dvd (by omega : 0 < n-m) hd'
    omega
  · have hf : (n:ℝ)/m < 2 := (div_lt_iff₀ h0).mpr h2
    exact (log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/m)).trans (by linarith)
  · have hpos : 0 < log ((n:ℝ)/m) := log_pos ((one_lt_div h0).mpr (by linarith))
    have ha := log_le_sub_one_of_pos (show 0 < (m:ℝ)/n by positivity)
    rw [log_div h0.ne' h1.ne'] at ha
    have hb : 1 - (log n - log m) ≤ (m:ℝ)/n := by linarith
    have hc := (le_div_iff₀ h1).mp hb
    refine le_trans ?_ hu
    rw [div_le_iff₀ hpos,log_div h1.ne' h0.ne']
    nlinarith only [hc,h4]

theorem uniform_window_sum (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 1 ≤ x → 9 ≤ T → 1 ≤ log T → log T ≤ 4*x →
      ∀ n ∈ window x, ∀ m ∈ window x, m < n →
      ‖ordinateSum T (log n - log m)‖ ≤ K*x*log T := by
  obtain ⟨C,hC,h⟩ := exists_uniform_rational_landau_bound
  refine ⟨C*(18*exp 2+6),by positivity,?_⟩
  intro x T hx ht hL hU n hn m hm hlt
  obtain ⟨h1,h2,h3,h4⟩ := window_ratio hx hn hm hlt
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmp : 0 < (m:ℝ) := by positivity
  have hh := h T n m ht h1 hlt
  rw [rationalLandauMain,if_neg h2,mul_zero,mul_zero,Complex.ofReal_zero,add_zero,
    FMZQuantitativeEndpoint.landau_eq_ordinate_of_cutoff T _
      (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1)] at hh
  rw [← log_div hnp.ne' hmp.ne']
  refine hh.trans ?_
  have hlog : log (T+3) ≤ 2*log T := by
    have hl := log_le_log (by linarith : 0 < T+3) (by nlinarith : T+3 ≤ T*T)
    rw [Real.log_mul (by linarith : T ≠ 0) (by linarith : T ≠ 0)] at hl
    linarith
  have hl0 : 0 ≤ log (T+3) := log_nonneg (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have he : exp (3*log ((n:ℝ)/m)/2) ≤ exp 2 := exp_le_exp.mpr (by linarith)
  have hA : (n:ℝ) + log (T+3)^2 ≤ 18*x*log T := by
    have hh1 := mul_le_mul_of_nonneg_left hU (show 0 ≤ log T by linarith)
    have hh2 := mul_le_mul_of_nonneg_left hL hx0
    nlinarith only [(window_bounds hx hn).2,hh1,hh2,
      pow_le_pow_left₀ hl0 hlog 2]
  have hB : 1+1/log ((n:ℝ)/m) ≤ 3*x := by linarith
  have hu := mul_le_mul he hA (by positivity) (exp_pos _).le
  have hv := mul_le_mul hB hlog hl0 (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) hC.le).trans ?_
  exact le_of_eq (by ring)

theorem uniform_window_entry (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → log T ≤ 4*x →
      Small T (window x) (K*x/T) := by
  obtain ⟨C,hC,h⟩ := uniform_window_sum rh
  obtain ⟨c,hc,hcnt⟩ := exists_count_normalization
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [hcnt,eventually_ge_atTop (9:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT ht hL
  intro x hx hU
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < log T := by linarith
  have hn0 : 0 < (Ncount 0 T:ℝ) := lt_of_lt_of_le (by positivity) hT
  have aux (n : ℕ) (hn : n ∈ window x) (m : ℕ) (hm : m ∈ window x) (hlt : m < n) :
      |entry T n m| ≤ C/c*x/T := by
    rw [entry,abs_div,abs_of_pos hn0]
    have h1 := (Complex.abs_re_le_norm _).trans (h x T hx ht hL hU n hn m hm hlt)
    have hx0 : 0 < x := by linarith
    calc
      _ ≤ C*x*log T / (Ncount 0 T:ℝ) := div_le_div_of_nonneg_right h1 hn0.le
      _ ≤ C*x*log T / _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hT
      _ = _ := by field_simp
  intro n hn m hm hne
  rcases lt_or_gt_of_ne hne with hnm|hnm
  · rw [entry_symm]
    exact aux _ hm _ hn hnm
  exact aux _ hn _ hm hnm

theorem window_card {x : ℝ} (hx : 1 ≤ x) : ((window x).card : ℝ) ≤ 2*x := by
  have hs : window x ⊆ Ioc 0 ⌊2*x⌋₊ := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl,hu⟩
  have hh := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))

/-- One cutoff of order x³ recovers every overlap test in the window,
uniformly over arbitrary adaptively chosen supports and all budgets. -/
theorem cubic_tests (rh : RiemannHypothesis) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ x : ℝ in atTop,
      ∀ U ⊆ window x, ∀ A ⊆ U, ∀ B ⊆ U, ∀ b : ℕ,
        separates (L*x^3) U A B b ↔ b < (B ∩ A).card := by
  obtain ⟨K,hK,h⟩ := uniform_window_entry rh
  let L := 8*K+1
  have hL : 1 ≤ L := by unfold L; linarith
  have hL0 : 0 < L := by linarith
  have htop : Tendsto (fun x : ℝ => L*x^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop hL0
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop L,htop.eventually h,htop.eventually eventually_count_pos]
    with x hx hsmall hn
  have hx1 := hL.trans hx
  have hx0 : 0 < x := by linarith
  have hlog : log (L*x^3) ≤ 4*x := by
    rw [Real.log_mul hL0.ne' (by positivity),Real.log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos hL0,log_le_sub_one_of_pos hx0]
  have hs := hsmall x hx1 hlog
  intro U hu
  have hu' : (U.card:ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (card_le_card hu)).trans (window_card hx1)
  have h0 : 0 ≤ K*x/(L*x^3) := by positivity
  have hS : Small (L*x^3) U (K*x/(L*x^3)) :=
    fun r hr s hs' => hs r (hu hr) s (hu hs')
  apply all_tests hn h0 hS
  calc
    _ ≤ 2*(2*x)*(2*x)*(K*x/(L*x^3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hu' (by norm_num)) hu' (by positivity) (by positivity)) h0
    _ = 8*K/L := by field_simp; ring
    _ < 1 := (div_lt_iff₀ hL0).mpr (by unfold L; linarith)

/-- The remaining strict signed inequality at the prescribed common
height is an exact twin-prime criterion. -/
theorem cubic_margin_iff (rh : RiemannHypothesis) :
    ∃ L : ℝ, 1 ≤ L ∧
      ((∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) ↔
        ∃ᶠ x : ℝ in atTop, margin x (L*x^3) 0) := by
  obtain ⟨L,hL,h⟩ := cubic_tests rh
  refine ⟨L,hL,?_,fun hm => unbounded_twins_of_ensemble_margin
    (hm.mono fun x hx => ⟨L*x^3,hx⟩)⟩
  intro ht
  apply ((frequently_internal ht).and_eventually h).mono
  intro x hx
  apply (hx.2 (sites x) (sites_subset x) (lower x) (filter_subset _ _)
    (upper x) (filter_subset _ _) 0).mpr
  rw [aligned_card]
  exact hx.1

#print axioms uniform_window_entry
#print axioms cubic_tests
#print axioms cubic_margin_iff

end RiemannResearch.Analysis.OneOrdinate.Common
