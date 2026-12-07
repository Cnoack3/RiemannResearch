import RiemannResearch.RH.BurnolCubicSquareWindow
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Cubic stop-loss below a moving fraction of the square

At the physical endpoint N²/L the omitted Pareto mass costs at most
16L − 16/N. Every positive power forced by a hypothetical right zero
dominates this cost when L has subpolynomial growth. Different powers
in the resulting sufficient criterion may use different cofinal cutoffs.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

/-- The upper endpoint of the half-open interval. The maximum handles an
empty window. The ceiling includes precisely those integers strictly below
the real endpoint, even when that endpoint is itself an integer. -/
def subpowerWindowEnd (N : ℕ) (L : ℝ) : ℕ :=
  max (N+1) ⌈(N:ℝ)^2/L⌉₊

def subpowerWindowStopLoss (N : ℕ) (L H : ℝ) : ℝ :=
  stopLossStrip N (N+1) (subpowerWindowEnd N L) H

theorem mem_subpowerWindow_iff (N j : ℕ) (L : ℝ) :
    j ∈ Finset.Ico (N+1) (subpowerWindowEnd N L) ↔
      N < j ∧ (j:ℝ) < (N:ℝ)^2/L := by
  rw [Finset.mem_Ico,subpowerWindowEnd,lt_max_iff,Nat.lt_ceil]
  constructor
  · rintro ⟨hl,hr | hr⟩
    · omega
    · exact ⟨by omega,hr⟩
  · rintro ⟨hl,hr⟩
    exact ⟨by omega,Or.inr hr⟩

/-- The discarded part of the actual cubic stop-loss is at most 16L−16/N.
This also applies when the retained window is empty. -/
theorem subpowerWindow_omitted_le {N : ℕ} (hN : 2 ≤ N) {L H : ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) :
    interiorStopLoss N H ≤ subpowerWindowStopLoss N L H + (16*L-16/(N:ℝ)) := by
  let k := subpowerWindowEnd N L
  have hn : 0 < N := by omega
  have hnr : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hk : N+1 ≤ k := le_max_left _ _
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsquare : N+1 ≤ N^2 := by nlinarith only [Nat.mul_le_mul_left N hN,hN]
  have hsqcu : N^2 ≤ N^3 := by
    calc
      N^2 = N^2*1 := by simp
      _ ≤ N^2*N := Nat.mul_le_mul_left _ (by omega)
      _ = N^3 := by ring
  have hceil : ⌈(N:ℝ)^2/L⌉₊ ≤ N^2 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (div_le_iff₀ hp).mpr (by simpa using mul_le_mul_of_nonneg_left hL (sq_nonneg (N:ℝ)))
  have hku : k ≤ N^3 := (max_le hsquare hceil).trans hsqcu
  have hc : (N:ℝ)^2/L ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hratio : (N:ℝ)^2/(k:ℝ) ≤ L := (div_le_iff₀ hk').mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hc)
  have hmass : 0 ≤ 1/(k:ℝ)-1/((N^3:ℕ):ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hk' (Nat.cast_le.mpr hku))
  have hsq : (max (4*(N:ℝ)-H) 0)^2 ≤ (4*(N:ℝ))^2 :=
    (sq_le_sq₀ (le_max_right _ _) (by positivity)).mpr
      (max_le (sub_le_self _ hH) (by positivity))
  have htail := (stopLossStrip_le hn (by omega : 0 < k) hku H).trans
    (mul_le_mul_of_nonneg_left hsq hmass)
  have hform : (1/(k:ℝ)-1/((N^3:ℕ):ℝ))*(4*(N:ℝ))^2 =
      16*((N:ℝ)^2/(k:ℝ))-16/(N:ℝ) := by
    push_cast
    field_simp [hk'.ne',hnr.ne'] <;> ring
  rw [hform] at htail
  rw [interiorStopLoss_eq_prefix_add_tail hk hku]
  change _ ≤ stopLossStrip N (N+1) k H + _
  exact add_le_add le_rfl (htail.trans (by linarith only [hratio]))

/-- Fixing the strike at B√(N+1) gives an energy majorant with the same
subpolynomial endpoint cost. -/
theorem interior_le_subpowerWindow {N : ℕ} (hN : 2 ≤ N) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 1 ≤ L) :
    interior N ≤ 2*B^2 + 2*subpowerWindowStopLoss N L (B*Real.sqrt ((N:ℝ)+1)) +
      32*L-32/(N:ℝ) := by
  let H := B*Real.sqrt ((N:ℝ)+1)
  have hR : 0 < (N:ℝ)+1 := by positivity
  have hH : 0 ≤ H := mul_nonneg hB (Real.sqrt_nonneg _)
  have he := interior_stopLoss_split N H (1/2) hH (by norm_num) (by norm_num)
  have hstrike : H^2/((N:ℝ)+1) = B^2 := by
    dsimp only [H]
    rw [mul_pow,Real.sq_sqrt hR.le]
    field_simp [hR.ne'] <;> ring
  rw [hstrike] at he
  have htail := subpowerWindow_omitted_le hN hL hH
  change interior N ≤ 2*B^2+2*subpowerWindowStopLoss N L H+32*L-32/(N:ℝ)
  rw [show 32/(N:ℝ) = 2*(16/(N:ℝ)) by ring]
  linarith only [he,htail]

/-- Every hypothetical right zero forces a polynomial lower bound into the
strict prefix N < j < N²/L, without any analytic estimate on that prefix. -/
theorem localized_subpowerWindow_floor {N : ℕ} (hN : 2 ≤ N) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 1 ≤ L) {s : ℂ} (hs : (1/2:ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    (((2*s.re-1)/‖s‖^2)*((N:ℝ)+1)^(2*s.re-1))/2 - B^2 - 16*L + 8/(N:ℝ) ≤
      subpowerWindowStopLoss N L (B*Real.sqrt ((N:ℝ)+1)) := by
  have hfloor := localized_mellin_floor (N := N) (by omega) hs hs1 hz
  have henergy := interior_le_subpowerWindow hN hB hL
  let F := ((2*s.re-1)/‖s‖^2)*((N:ℝ)+1)^(2*s.re-1)
  change F - 16/(N:ℝ) ≤ interior N at hfloor
  change F/2 - B^2 - 16*L + 8/(N:ℝ) ≤ _
  rw [show 16/(N:ℝ) = 2*(8/(N:ℝ)) by ring] at hfloor
  rw [show 32/(N:ℝ) = 4*(8/(N:ℝ)) by ring] at henergy
  linarith only [hfloor,henergy]

/-- At a subpolynomial narrowing factor, cofinally subpolynomial stop-loss
on the narrowed window suffices for RH. -/
theorem riemannHypothesis_of_cofinal_subpowerWindow (L : ℕ → ℝ)
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hslow : ∀ a : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop, L N ≤ ((N:ℝ)+1)^a)
    {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ a : ℝ, 0 < a → ∃ᶠ N : ℕ in atTop,
      subpowerWindowStopLoss N (L N) (B*Real.sqrt ((N:ℝ)+1)) ≤ ((N:ℝ)+1)^a) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_cofinal_subpower
  intro a ha
  have hhalf := half_pos ha
  have hbase : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_atTop hhalf).comp hbase
  have hbig : ∀ᶠ N : ℕ in atTop, 2*B^2+35 ≤ ((N:ℝ)+1)^(a/2) :=
    hlim.eventually_ge_atTop _
  apply ((hprefix (a/2) hhalf).and_eventually
    (hL.and ((hslow (a/2) hhalf).and (hbig.and (eventually_ge_atTop (2:ℕ)))))).mono
  rintro N ⟨hsmall,hLn,hLn',hX,hN⟩
  let X := ((N:ℝ)+1)^(a/2)
  have hx : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hX1 : 1 ≤ X := by change 2*B^2+35 ≤ X at hX; nlinarith only [hX,sq_nonneg B]
  have hprod := mul_le_mul_of_nonneg_right hX hx.le
  have hconst := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ 2*B^2 by positivity)
  have he := interior_le_subpowerWindow hN hB hLn
  have hd : 0 ≤ 32/(N:ℝ) := by positivity
  have hp : ((N:ℝ)+1)^a = X*X := by
    dsimp only [X]
    rw [←Real.rpow_add (by positivity : 0 < (N:ℝ)+1)]
    congr 1
    ring
  rw [hp]
  change _ ≤ X at hsmall hLn'
  change (2*B^2+35)*X ≤ X*X at hprod
  nlinarith only [he,hsmall,hLn',hd,hprod,hconst,hx]

/-- An explicit growing narrowing factor with no additional hypothesis on its rate. -/
theorem riemannHypothesis_of_cofinal_stretchedLogWindow {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ a : ℝ, 0 < a → ∃ᶠ N : ℕ in atTop,
      subpowerWindowStopLoss N (Real.exp (Real.sqrt (Real.log ((N:ℝ)+1))))
        (B*Real.sqrt ((N:ℝ)+1)) ≤ ((N:ℝ)+1)^a) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_cofinal_subpowerWindow _ ?_ ?_ hB hprefix
  · exact .of_forall fun _ => Real.one_le_exp (Real.sqrt_nonneg _)
  intro a ha
  have hbase : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hbase).eventually_ge_atTop ((1/a)^2)] with N hlarge
  let R := (N:ℝ)+1
  let t := Real.sqrt (Real.log R)
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = Real.log R := Real.sq_sqrt (Real.log_nonneg hR1)
  have hc : 1/a ≤ t := (sq_le_sq₀ (by positivity) ht).mp (by
    rw [ht2]
    exact hlarge)
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hc) ht
  change Real.exp t ≤ R^a
  rw [Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  rw [← ht2]
  nlinarith only [hmul]

#print axioms riemannHypothesis_of_cofinal_stretchedLogWindow
#print axioms subpowerWindow_omitted_le
#print axioms localized_subpowerWindow_floor
#print axioms riemannHypothesis_of_cofinal_subpowerWindow
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
