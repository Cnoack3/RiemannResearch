import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunEdgeOrbitDensity
import RiemannResearch.Analysis.RunEdgeSparse
import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunEdgeTail
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Charging all four zeros for each nonnegative leading frequency

The positive-height leaders of nonnegative rate lie strictly to the right
of the critical line. Thus their symmetry orbits are disjoint. Count all
four contributions per leader in the reciprocal estimate of RunTrough,
then use the smaller signed count in the full-stream jump tests.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open ActualZeroHorizontalEnergy ActualZeroReciprocalConstant
open RiemannResearch.RH.ParetoHorizontalZeroBridge

private def quadrantZero (a : ActualZero) (r s : Bool) : ActualZero :=
  let z : ActualZero := if r then a else ⟨reflect a.val, zetaSeam.reflect_zero a.val a.property⟩
  if s then z else
    ⟨starRingEnd ℂ (z : ℂ), by
      obtain ⟨hz, hlo, hhi⟩ := z.property
      refine ⟨?_, by simpa only [Complex.conj_re] using hlo,
        by simpa only [Complex.conj_re] using hhi⟩
      rw [riemannZeta_conj z.property.not_trivial.2, hz, map_zero]⟩

private theorem quadrant_re (a : ActualZero) (r s : Bool) :
    (quadrantZero a r s).val.re - 1/2 =
      if r then a.val.re - 1/2 else -(a.val.re - 1/2) := by
  cases r <;> cases s <;> simp [quadrantZero, reflect_re] <;> linarith

private theorem quadrant_im (a : ActualZero) (r s : Bool) :
    (quadrantZero a r s).val.im = if s then a.val.im else -a.val.im := by
  cases r <;> cases s <;> simp [quadrantZero, reflect_im]

private theorem recover_sign {x y : ℝ} {r s : Bool} (hx : 0 < x) (hy : 0 < y)
    (h : (if r then x else -x) = if s then y else -y) : r = s ∧ x = y := by
  cases r <;> cases s <;> simp at h ⊢ <;> linarith

/-- Simultaneous quartet estimate, counting distinct frequencies without
any simplicity assumption. -/
theorem leading_quartet_budget {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    20000 * (leaders j d).card ≤ 462*j + 404 := by
  classical
  let a : ↥(leaders j d) → ActualZero :=
    fun i => ⟨i.1,(mem_cutoff.mp (Finset.mem_filter.mp i.2).1).1⟩
  have hr (i : ↥(leaders j d)) : 0 < (a i).val.re - 1/2 := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp i.2
    exact lt_of_le_of_lt (hd.trans_eq he.symm) (rate_lt hj hm)
  have hi (i : ↥(leaders j d)) : 0 < (a i).val.im :=
    (mem_cutoff.mp (Finset.mem_filter.mp i.2).1).2.1
  let e : (↥(leaders j d) × Bool × Bool) ↪ ActualZero :=
    ⟨fun p => quadrantZero (a p.1) p.2.1 p.2.2, by
      rintro ⟨i,r,s⟩ ⟨k,u,v⟩ h
      change quadrantZero (a i) r s = quadrantZero (a k) u v at h
      have hx := congrArg (fun z : ActualZero => z.val.re - 1/2) h
      have hy := congrArg (fun z : ActualZero => z.val.im) h
      simp only [quadrant_re] at hx
      simp only [quadrant_im] at hy
      obtain ⟨rfl,h₁⟩ := recover_sign (hr i) (hr k) hx
      obtain ⟨rfl,h₂⟩ := recover_sign (hi i) (hi k) hy
      have hre : (a i).val.re = (a k).val.re := by linarith only [h₁]
      have hik : i = k := Subtype.ext (Complex.ext hre h₂)
      rw [hik]⟩
  let P := (Finset.univ : Finset (↥(leaders j d) × Bool × Bool)).map e
  have hs := (ordinateInverseSquareTerm_summable.sum_le_tsum P
    (fun y _ => ordinateInverseSquareTerm_nonneg y)).trans ordinateInverseSquareSum_le_constant
  unfold P at hs
  rw [Finset.sum_map] at hs
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hterm (p : ↥(leaders j d) × Bool × Bool) :
      (1:ℝ) ≤ (2 * (j : ℝ) + 7 / 4) * ordinateInverseSquareTerm (e p) := by
    rcases p with ⟨i,r,s⟩
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp i.2
    obtain ⟨⟨_,_,hu⟩,_,_⟩ := mem_cutoff.mp hm
    have hr : 0 ≤ rate j i.1 := hd.trans_eq he.symm
    unfold rate at hr
    have hp : 0 < 4 * (j : ℝ) := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ hp] at hr
    have hsq : 1 + i.1.im^2 < 2 * (j : ℝ) + 7 / 4 := by
      nlinarith only [hr, mul_pos (sub_pos.mpr hu) (show 0 < 4*(j : ℝ)+i.1.re+1 by positivity)]
    let y := quadrantZero (a i) r s
    have heq : y.val.im ^ 2 = i.1.im ^ 2 := by
      unfold y
      rw [quadrant_im]
      cases s <;> simp [a]
    have hmult : (1:ℝ) ≤ (zeroMult y.val:ℝ) := by
      exact_mod_cast zetaSeam.one_le_mult y.val y.property
    change 1 ≤ _ * ((zeroMult y.val:ℝ) / (1 + y.val.im^2))
    rw [heq, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + i.1.im^2), one_mul]
    exact hsq.le.trans (le_mul_of_one_le_right (by positivity) hmult)
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hc
  have hu := hc.trans_lt (mul_lt_mul_of_pos_left
    (hs.trans_lt reciprocalConstant_lt_231_div_5000) (by positivity))
  push_cast at hu
  have hn : 20000 * ((leaders j d).card:ℝ) < 462 * (j:ℝ) + 405 := by
    linarith only [hu]
  have hnat : 20000 * (leaders j d).card < 462*j + 405 := by exact_mod_cast hn
  omega

def quartetBudget (j : ℕ) : ℕ := 2 * ((462*j + 404) / 20000)

theorem signed_leaders_le_quartetBudget {j : ℕ} (hj : 4 ≤ j) :
    (signedLeaders j).card ≤ quartetBudget j := by
  have h := leading_quartet_budget hj (slopeRate_nonneg j)
  rw [signedLeaders_card, quartetBudget]
  omega

theorem EdgeUpper.quartet_rate_le {j : ℕ} (hj : 5 ≤ j)
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (edgeProbe j (quartetBudget j))) :
    slopeRate j ≤ b :=
  h.rate_le hj hb (signed_leaders_le_quartetBudget (by omega))

theorem edge_quartet_tail_iff_RH {C : ℝ} (hC : 0 < C) :
    (∃ᶠ j : ℕ in atTop, EdgeUpper C 0 (edgeTail j (quartetBudget j - 1))) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨j,h,hj,hp⟩ := (hs.and_eventually ((eventually_ge_atTop 5).and
      (slopeRate_tendsto.eventually_const_lt hd))).exists
    apply hp.not_ge
    exact h.tail_rate_le hj le_rfl (signed_leaders_le_quartetBudget (by omega))
  · intro hr
    apply Eventually.frequently
    filter_upwards with j
    intro N
    obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
      _ (edgeTail_pos j (quartetBudget j - 1)) 0 N
    exact ⟨a,L,hn.le,hh.le⟩

theorem edge_quartet_probe_iff_RH {C : ℝ} (hC : 0 < C) :
    (∃ᶠ j : ℕ in atTop, EdgeUpper C 0 (edgeProbe j (quartetBudget j))) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨j,h,hj,hp⟩ := (hs.and_eventually ((eventually_ge_atTop 5).and
      (slopeRate_tendsto.eventually_const_lt hd))).exists
    exact hp.not_ge (h.quartet_rate_le hj le_rfl)
  · intro hr
    apply Eventually.frequently
    filter_upwards with j
    intro N
    obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
      (edgeProbe j (quartetBudget j)) (by unfold edgeProbe; positivity) 0 N
    exact ⟨a,L,hn.le,hh.le⟩

/-- The same fixed-height input now attains the revised test through 248.
No increase in the analytic height is needed. -/
theorem edge_quartet_probe_through_248 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j + 1 ≤ e) (hu : e ≤ 249) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (quartetBudget j)) := by
  have ht : 2 * (quartetBudget j - 1) + 1 < 2^5 := by
    unfold quartetBudget
    omega
  have hidx : runIndex (j-4) (quartetBudget j - 1) < 2^e := by
    unfold runIndex
    refine (Nat.mul_lt_mul_of_pos_left ht (show 0 < (2:ℕ)^(j-4) by positivity)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hstride : 2 ^ runIndex (j-4) (quartetBudget j - 1) ≤ q - 1 := by
    have hlt : 2 ^ runIndex (j-4) (quartetBudget j - 1) < q := by
      rw [hq]
      exact pow_lt_pow_right₀ (by decide) hidx
    omega
  have htol : 1 ≤ edgeProbe j (quartetBudget j) * ((q-1 : ℕ) : ℝ) := by
    rw [edgeProbe,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact_mod_cast hstride
  intro N
  obtain ⟨a,L,_,hl,h⟩ := edge_sparse_252 (by omega : 1 ≤ e) hu hq hC htol 0 N
  exact ⟨a,L,hl.le,h.le⟩

#print axioms leading_quartet_budget
#print axioms signed_leaders_le_quartetBudget
#print axioms EdgeUpper.quartet_rate_le
#print axioms edge_quartet_tail_iff_RH
#print axioms edge_quartet_probe_iff_RH
#print axioms edge_quartet_probe_through_248
end RiemannResearch.Analysis.PrimeRuns
