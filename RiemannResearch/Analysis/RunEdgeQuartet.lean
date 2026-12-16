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
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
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
open scoped Topology BigOperators ComplexConjugate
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

/-- Off-line points already counted in a finite set of reserved zeros. -/
def offReserve (S : Finset ActualZero) : Finset ActualZero := by
  classical
  exact S.filter (fun z => z.val.re ≠ 1/2)

/-- Reserve any finite part of the reciprocal sum. Only its off-line points
can intersect a quartet. The remaining mass controls every other point. -/
theorem leading_quartet_remainder {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d)
    (S : Finset ActualZero) :
    4 * ((leaders j d).card : ℝ) ≤ ((offReserve S).card : ℝ) +
      (2 * (j:ℝ) + 7/4) * (ordinateInverseSquareSum -
        ∑ z ∈ S, ordinateInverseSquareTerm z) := by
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
  have hoff (z : ActualZero) (hz : z ∈ P) : z.val.re ≠ 1/2 := by
    obtain ⟨⟨i,r,s⟩,_,rfl⟩ := Finset.mem_map.mp hz
    change (quadrantZero (a i) r s).val.re ≠ 1/2
    apply sub_ne_zero.mp
    rw [quadrant_re]
    split
    · exact (hr i).ne'
    · exact neg_ne_zero.mpr (hr i).ne'
  have hsub : P ⊆ offReserve S ∪ (P \ S) := by
    intro z hz
    by_cases h : z ∈ S
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,hoff z hz⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hz,h⟩))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold P at hcard
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_bool] at hcard
  have hn : 4 * (leaders j d).card ≤ (offReserve S).card + (P \ S).card := by
    unfold P
    omega
  have hcast : 4 * ((leaders j d).card : ℝ) ≤
      ((offReserve S).card : ℝ) + ((P \ S).card : ℝ) := by exact_mod_cast hn
  refine hcast.trans (add_le_add le_rfl ?_)
  have hc : (∑ _z ∈ P \ S, (1:ℝ)) ≤
      ∑ z ∈ P \ S, (2 * (j:ℝ) + 7/4) * ordinateInverseSquareTerm z := by
    apply Finset.sum_le_sum
    intro z hz
    have hp := (Finset.mem_sdiff.mp hz).1
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hp
    exact hterm p
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hc
  have hdj : Disjoint (P \ S) S :=
    Finset.disjoint_left.mpr fun _ hz => (Finset.mem_sdiff.mp hz).2
  have hs := ordinateInverseSquareTerm_summable.sum_le_tsum ((P \ S) ∪ S)
    (fun z _ => ordinateInverseSquareTerm_nonneg z)
  rw [Finset.sum_union hdj] at hs
  exact hc.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hs) (by positivity))

/-- Simultaneous quartet estimate, counting distinct frequencies without
any simplicity assumption. -/
theorem leading_quartet_budget {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    20000 * (leaders j d).card ≤ 462*j + 404 := by
  have hc := leading_quartet_remainder hj hd ∅
  simp only [offReserve, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    zero_add, Finset.sum_empty, sub_zero] at hc
  have hu := hc.trans_lt (mul_lt_mul_of_pos_left
    (ordinateInverseSquareSum_le_constant.trans_lt reciprocalConstant_lt_231_div_5000)
    (by positivity))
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

/-- The first certified critical-line pair reserves at least 1/104.
It contributes no off-line points. -/
theorem first_pair_reserve :
    ∃ S : Finset ActualZero, offReserve S = ∅ ∧
      1/104 ≤ ∑ z ∈ S, ordinateInverseSquareTerm z := by
  classical
  obtain ⟨ρ,hcut,hl,_,hre,_⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have hρ : ρ ∈ cutoff 15 := by rw [hcut]; exact Finset.mem_singleton_self _
  have hu := XiEvenGridZeroWindow.first_lt_359_div_25 hρ
  let a : ActualZero := ⟨ρ,(mem_cutoff.mp hρ).1⟩
  let b := quadrantZero a true false
  have ha : a.val.re = 1/2 := hre
  have hb : b.val.re = 1/2 := by
    have h := quadrant_re a true false
    simp only [ha, if_true, sub_self] at h
    exact sub_eq_zero.mp h
  have hbi : b.val.im = -ρ.im := by
    unfold b
    rw [quadrant_im]
    rfl
  have hab : a ≠ b := by
    intro h
    have hh : ρ.im = b.val.im := congrArg (fun z : ActualZero => z.val.im) h
    linarith only [hh,hbi,hl]
  refine ⟨{a,b}, ?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    unfold offReserve at hz
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hn ha
    · exact hn ((congrArg (fun w : ActualZero => w.val.re)
        (Finset.mem_singleton.mp h)).trans hb)
  · have hsq : 1 + ρ.im^2 ≤ 208 := by nlinarith only [hl,hu]
    have ht (z : ActualZero) (hz : z.val.im^2 = ρ.im^2) :
        1/208 ≤ ordinateInverseSquareTerm z := by
      have hm : (1:ℝ) ≤ (zeroMult z.val:ℝ) := by
        exact_mod_cast zetaSeam.one_le_mult z.val z.property
      change 1/208 ≤ (zeroMult z.val:ℝ) / (1 + z.val.im^2)
      rw [hz]
      exact (one_div_le_one_div_of_le (by positivity) hsq).trans
        (div_le_div_of_nonneg_right hm (by positivity))
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hab),
      Finset.sum_singleton]
    linarith only [ht a rfl, ht b (by rw [hbi, neg_sq])]

theorem leading_reserved_budget {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    520000 * (leaders j d).card < 9512*j + 8323 := by
  obtain ⟨S,hS,hlo⟩ := first_pair_reserve
  have hc := leading_quartet_remainder hj hd S
  rw [hS, Finset.card_empty, Nat.cast_zero, zero_add] at hc
  have ht : ordinateInverseSquareSum - (∑ z ∈ S, ordinateInverseSquareTerm z) <
      231/5000 - 1/104 := by
    linarith only [hlo, ordinateInverseSquareSum_le_constant.trans_lt
      reciprocalConstant_lt_231_div_5000]
  have hu := hc.trans_lt (mul_lt_mul_of_pos_left ht (by positivity))
  have hn : 520000 * ((leaders j d).card:ℝ) < 9512 * (j:ℝ) + 8323 := by
    linarith only [hu]
  exact_mod_cast hn

def reservedBudget (j : ℕ) : ℕ := 2 * ((9512*j + 8322) / 520000)

theorem signed_leaders_le_reservedBudget {j : ℕ} (hj : 4 ≤ j) :
    (signedLeaders j).card ≤ reservedBudget j := by
  have h := leading_reserved_budget hj (slopeRate_nonneg j)
  rw [signedLeaders_card, reservedBudget]
  omega

theorem edge_reserved_probe_through_249 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j ≤ e) (hu : e ≤ 249) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) := by
  have ht : 2 * (reservedBudget j - 1) + 1 < 2^4 := by
    unfold reservedBudget
    omega
  have hidx : runIndex (j-4) (reservedBudget j - 1) < 2^e := by
    unfold runIndex
    refine (Nat.mul_lt_mul_of_pos_left ht (show 0 < (2:ℕ)^(j-4) by positivity)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hstride : 2 ^ runIndex (j-4) (reservedBudget j - 1) ≤ q - 1 := by
    have hlt : 2 ^ runIndex (j-4) (reservedBudget j - 1) < q := by
      rw [hq]
      exact pow_lt_pow_right₀ (by decide) hidx
    omega
  have htol : 1 ≤ edgeProbe j (reservedBudget j) * ((q-1 : ℕ) : ℝ) := by
    rw [edgeProbe,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact_mod_cast hstride
  intro N
  obtain ⟨a,L,_,hl,h⟩ := edge_sparse_252 (by omega : 1 ≤ e) hu hq hC htol 0 N
  exact ⟨a,L,hl.le,h.le⟩

/-- The finite reserve is fixed before j and d are chosen. -/
theorem leaders_sublinear (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j : ℕ in atTop, ∀ d : ℝ, 0 ≤ d → (leaders j d).card * 2 ≤ j / k := by
  have ht : Tendsto (fun S : Finset ActualZero => ∑ z ∈ S, ordinateInverseSquareTerm z)
      atTop (𝓝 ordinateInverseSquareSum) := ordinateInverseSquareTerm_summable.hasSum
  have he : ordinateInverseSquareSum - 1/(4 * (k:ℝ)) < ordinateInverseSquareSum :=
    sub_lt_self _ (by positivity)
  obtain ⟨S,hS⟩ := (ht.eventually_const_lt he).exists
  have htail : (ordinateInverseSquareSum - ∑ z ∈ S, ordinateInverseSquareTerm z) *
      (4 * (k:ℝ)) < 1 := by
    apply (lt_div_iff₀ (by positivity : 0 < 4 * (k:ℝ))).mp
    linarith only [hS]
  filter_upwards [eventually_ge_atTop 4,
    eventually_ge_atTop ((offReserve S).card * k)] with j hj hc
  intro d hd
  have hb := mul_le_mul_of_nonneg_right (leading_quartet_remainder hj hd S)
    (show 0 ≤ (k:ℝ) by positivity)
  have h₁ : ((offReserve S).card:ℝ) * (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hc
  have h₂ : (4:ℝ) ≤ j := by exact_mod_cast hj
  have h₃ := mul_lt_mul_of_pos_left htail (show 0 < 2*(j:ℝ) + 7/4 by positivity)
  apply (Nat.le_div_iff_mul_le hk).mpr
  have hn : ((leaders j d).card:ℝ) * 2 * (k:ℝ) ≤ j := by
    ring_nf at hb h₁ h₂ h₃ ⊢
    linarith only [hb,h₁,h₂,h₃]
  exact_mod_cast hn

theorem signed_leaders_sublinear (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j : ℕ in atTop, (signedLeaders j).card ≤ j / k := by
  filter_upwards [leaders_sublinear k hk] with j hj
  rw [signedLeaders_card]
  exact hj _ (slopeRate_nonneg j)

/-- Any fixed positive reciprocal slope in the exception count suffices. -/
theorem edge_sublinear_tail_iff_RH {C : ℝ} (hC : 0 < C) (k : ℕ) (hk : 0 < k) :
    (∃ᶠ j : ℕ in atTop, EdgeUpper C 0 (edgeTail j (j / k - 1))) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨j,h,hm,hj,hp⟩ := (hs.and_eventually ((signed_leaders_sublinear k hk).and
      ((eventually_ge_atTop 5).and (slopeRate_tendsto.eventually_const_lt hd)))).exists
    exact hp.not_ge (h.tail_rate_le hj le_rfl hm)
  · intro hr
    apply Eventually.frequently
    filter_upwards with j
    intro N
    obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
      _ (edgeTail_pos j (j / k - 1)) 0 N
    exact ⟨a,L,hn.le,hh.le⟩

#print axioms leading_quartet_remainder
#print axioms first_pair_reserve
#print axioms leading_reserved_budget
#print axioms signed_leaders_le_reservedBudget
#print axioms edge_reserved_probe_through_249
#print axioms leaders_sublinear
#print axioms signed_leaders_sublinear
#print axioms edge_sublinear_tail_iff_RH
#print axioms leading_quartet_budget
#print axioms signed_leaders_le_quartetBudget
#print axioms EdgeUpper.quartet_rate_le
#print axioms edge_quartet_tail_iff_RH
#print axioms edge_quartet_probe_iff_RH
#print axioms edge_quartet_probe_through_248
end RiemannResearch.Analysis.PrimeRuns
