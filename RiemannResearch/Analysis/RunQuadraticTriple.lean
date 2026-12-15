import RiemannResearch.Analysis.RunPrimeCenterBand
import RiemannResearch.Analysis.RunResidualWindow
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.RunQuadraticMean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Three small jumps along a quadratic with variable coefficients

For P = 2Q+1, three values force a common divisor to divide the
Vandermonde product times the content of P. A bound on the content
suffices even when Q changes after the block is chosen.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def quadContent (a b c : ℕ) : ℕ := Nat.gcd (Nat.gcd (2*a) (2*b)) (2*c+1)

private theorem dvd_remove {d x y z : ℕ} (hx : d ∣ x) (hy : d ∣ y)
    (he : x = y + z) : d ∣ z := by
  rw [he] at hx
  simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hx hy

/-- Integer elimination keeps the content even for nonprimitive quadratics. -/
theorem quad_three_dvd {a b c r h l d : ℕ}
    (hx : d ∣ 2 * quadIndex a b c r + 1)
    (hy : d ∣ 2 * quadIndex a b c (r+h) + 1)
    (hz : d ∣ 2 * quadIndex a b c (r+h+l) + 1) :
    d ∣ h*l*(h+l) * quadContent a b c := by
  let D := h*l*(h+l)
  have ha : d ∣ D * (2*a) := by
    apply dvd_remove (dvd_add (dvd_mul_of_dvd_right hx l) (dvd_mul_of_dvd_right hz h))
      (dvd_mul_of_dvd_right hy (h+l))
    unfold quadIndex D
    ring
  have hb : d ∣ D * (2*b) := by
    apply dvd_remove (dvd_mul_of_dvd_right hy (l*(h+l)))
      (dvd_add (dvd_mul_of_dvd_right hx (l*(h+l))) (dvd_mul_of_dvd_left ha (2*r+h)))
    unfold quadIndex D
    ring
  have hc : d ∣ D * (2*c+1) := by
    apply dvd_remove (dvd_mul_of_dvd_right hx D)
      (dvd_add (dvd_mul_of_dvd_left ha (r^2)) (dvd_mul_of_dvd_left hb r))
    unfold quadIndex
    ring
  have ht := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at ht
  exact ht

private theorem quad_ge (a b c r : ℕ) (ha : 0 < a) : r ≤ quadIndex a b c r := by
  have h : r ^ 2 ≤ a * r ^ 2 := le_mul_of_one_le_left (Nat.zero_le _) ha
  have hh : r ≤ r ^ 2 := by
    by_cases hr : r = 0
    · simp [hr]
    simpa [sq] using (le_mul_of_one_le_left (Nat.zero_le r) (show 1 ≤ r by omega))
  unfold quadIndex
  omega

private theorem quad_common_window {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ a b c : ℕ, 0 < a → ∀ i : ℕ, i < K →
      inJumpWindow t (quadIndex a b c m) (quadIndex a b c (m+i)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (odd_index_le_exp (half_pos ht))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop A, eventually_ge_atTop 2]
    with r hr hrA hr2
  intro a b c ha h hi
  have he := hA _ (hrA.trans (quad_ge a b c r ha))
  have h₂ := hr2.trans (quad_ge a b c r ha)
  have hle : quadIndex a b c r ≤ quadIndex a b c (r+h) := by
    unfold quadIndex
    gcongr <;> omega
  have hub : quadIndex a b c (r+h) ≤ 4 * quadIndex a b c r := by
    calc
      _ ≤ quadIndex a b c (2*r) := by unfold quadIndex; gcongr <;> omega
      _ ≤ _ := by unfold quadIndex; nlinarith
  refine ⟨hle, ?_⟩
  let N := quadIndex a b c r
  have hl : (2 : ℝ) ≤ N := by exact_mod_cast h₂
  have hu : (quadIndex a b c (r+h) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hub
  change 2 * (quadIndex a b c (r+h) : ℝ) + 1 ≤ Real.exp (t * (N : ℝ))
  rw [show t * (N : ℝ) = t/2*N + t/2*N by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_pos _).le)
  change _ ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)
  nlinarith only [hu, hl]

def quadHits (j k a b c m K : ℕ) (u : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range K).filter fun i =>
    jumpLog (runIndex (testValuation j k) (quadIndex a b c (m+i))) ≤ u

private theorem card_le_two_of_no_three (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → False) :
    S.card ≤ 2 := by
  by_cases hs : S.Nonempty
  · have sub : S ⊆ {S.min' hs, S.max' hs} := by
      intro j hj
      have hl := S.min'_le j hj
      have hu := S.le_max' j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! hn
      exact h _ (S.min'_mem hs) j hj _ (S.max'_mem hs) (by omega) (by omega)
    have ht := Finset.card_le_card sub
    exact ht.trans ((Finset.card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- The onset is uniform in all three coefficients, even with no
upper bound on any individual coefficient. -/
theorem quadHits_le_two {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k B K : ℕ) {u : ℝ} (hu : u < slopeRate j) :
    ∀ᶠ m : ℕ in atTop, ∀ a b c : ℕ, 0 < a → quadContent a b c ≤ B →
      (quadHits j k a b c m K u).card ≤ 2 := by
  classical
  by_cases h₀ : 0 ≤ u
  · obtain ⟨t, ht, hw⟩ := subcritical_window_divisor hj hn k h₀ hu
    obtain ⟨A,hA⟩ := eventually_atTop.mp (hw (K*K*K*B))
    filter_upwards [eventually_ge_atTop A, quad_common_window ht K] with m hm he
    intro a b c ha hb
    obtain ⟨d, hd, hp⟩ := hA _ (hm.trans (quad_ge a b c m ha))
    have hit (i : ℕ) (hi : i ∈ quadHits j k a b c m K u) :
        i < K ∧ d ∣ 2 * quadIndex a b c (m+i) + 1 := by
      unfold quadHits at hi
      obtain ⟨hi',hs⟩ := Finset.mem_filter.mp hi
      have hlt := Finset.mem_range.mp hi'
      exact ⟨hlt, hp _ (he a b c ha i hlt) hs⟩
    apply card_le_two_of_no_three
    intro x hx y hy z hz hxy hyz
    obtain ⟨_,h1⟩ := hit x hx
    obtain ⟨_,h2⟩ := hit y hy
    obtain ⟨hz',h3⟩ := hit z hz
    rw [show m+y = m+x+(y-x) by omega] at h2
    rw [show m+z = m+x+(y-x)+(z-y) by omega] at h3
    have hc : 0 < quadContent a b c := by
      unfold quadContent
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    have h4 := quad_three_dvd h1 h2 h3
    have h5 : 0 < y-x := by omega
    have h6 : 0 < z-y := by omega
    apply hd.not_ge
    refine (Nat.le_of_dvd (by positivity) h4).trans ?_
    gcongr <;> omega
  · refine Eventually.of_forall fun m a b c _ _ => ?_
    apply card_le_two_of_no_three
    intro i hi
    unfold quadHits at hi
    exact ((not_le.mp h₀).not_ge ((jumpLog_nonneg _).trans (Finset.mem_filter.mp hi).2)).elim

private theorem sum_blocks {f : ℕ → ℝ} {A K : ℕ} {b C : ℝ}
    (hk : 0 < K) (hb : 0 < b) (hc : 0 ≤ C) (hf : ∀ r, f r ≤ C)
    (block : ∀ m ≥ A, ∑ i ∈ Finset.range K, f (m+i) ≤ K * (2*b))
    (a L : ℕ) :
    ∑ r ∈ Finset.range L, f (a+r) ≤ ((A+K : ℕ) : ℝ) * C + L * (2*b) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hl : L < A+K
    · have h : ∑ r ∈ Finset.range L, f (a+r) ≤ ∑ _r ∈ Finset.range L, C :=
        Finset.sum_le_sum fun r _ => hf _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) hc).trans
        (le_add_of_nonneg_right (by positivity)))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ L by omega)
    have h := ih n (by omega)
    rw [Nat.add_comm K n, Finset.sum_range_add, Nat.cast_add n K]
    simp only [← Nat.add_assoc]
    linarith only [h,block (a+n) (by omega)]

theorem quad_uniform_error {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ a p c m : ℕ, 0 < a → quadContent a p c ≤ B →
      ∑ r ∈ Finset.range L, logJumpError j k (quadIndex a p c (m+r)) < L * ε := by
  classical
  let f := logJumpError j k
  let v := testValuation j k
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  let b := ε / 3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (jumpLog_upper hv hs (lt_add_of_pos_right (slopeRate j) hb))
  let C := (∑ r ∈ Finset.range M, f r) + (slopeRate j + b)
  have hf₀ (r) : 0 ≤ f r := abs_nonneg _
  have hz : 0 ≤ ∑ r ∈ Finset.range M, f r := Finset.sum_nonneg fun r _ => hf₀ r
  have hR := slopeRate_nonneg j
  have hc : 0 ≤ C := by unfold C; positivity
  have hf (r) : f r ≤ C := by
    rcases lt_or_ge r M with h | h
    · exact (Finset.single_le_sum (f := f) (fun r _ => hf₀ r)
        (Finset.mem_range.mpr h)).trans (le_add_of_nonneg_right (by positivity))
    change |jumpLog (runIndex v r) - slopeRate j| ≤ _
    unfold C
    have hu : jumpLog (runIndex v r) < slopeRate j + b := hM r h
    exact abs_le.mpr ⟨by linarith [jumpLog_nonneg (runIndex v r)],by linarith⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * C / b)
  have hk : 0 < K := by
    exact_mod_cast (lt_of_le_of_lt (div_nonneg (by positivity) hb.le) hK)
  have hK' := (div_lt_iff₀ hb).mp hK
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((quadHits_le_two hj hn k B K (sub_lt_self (slopeRate j) hb)).and (eventually_ge_atTop M))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((((A+K : ℕ) : ℝ) * C) / b))] with L hL
  intro a p c m ha hp
  let g := fun r => f (quadIndex a p c r)
  have block (n : ℕ) (hn' : A ≤ n) :
      ∑ i ∈ Finset.range K, g (n+i) ≤ K * (2*b) := by
    let S := quadHits j k a p c n K (slopeRate j - b)
    have hS : S ⊆ Finset.range K := Finset.filter_subset _ _
    have hs2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast (hA n hn').1 a p c ha hp
    have hbad : ∑ i ∈ S, g (n+i) ≤ 2 * C := by
      have he : ∑ i ∈ S, g (n+i) ≤ ∑ _i ∈ S, C := Finset.sum_le_sum fun _ _ => hf _
      rw [Finset.sum_const, nsmul_eq_mul] at he
      exact he.trans (mul_le_mul_of_nonneg_right hs2 hc)
    have hgood : ∑ i ∈ Finset.range K \ S, g (n+i) ≤ ∑ _i ∈ Finset.range K, b := by
      refine le_trans (Finset.sum_le_sum (s := Finset.range K \ S)
        (g := fun _ => b) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset) (by intros; exact hb.le))
      intro i hi
      obtain ⟨hi', hno⟩ := Finset.mem_sdiff.mp hi
      let q := quadIndex a p c (n+i)
      have hlo : slopeRate j - b < jumpLog (runIndex v q) := by
        apply lt_of_not_ge
        intro h
        exact hno (Finset.mem_filter.mpr ⟨hi',h⟩)
      have hup : jumpLog (runIndex v q) < slopeRate j + b :=
        hM q (((hA n hn').2.trans (Nat.le_add_right n i)).trans (quad_ge a p c _ ha))
      change |jumpLog (runIndex v q) - slopeRate j| ≤ b
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgood
    rw [← Finset.sum_sdiff hS]
    linarith only [hgood, hbad, hK']
  refine (sum_blocks (f := g) hk hb hc (fun _ => hf _) block m L).trans_lt ?_
  have h := (div_lt_iff₀ hb).mp hL
  unfold b at h ⊢
  linarith only [h]

/-- The polynomial, start and retained subset can all be chosen after L. -/
theorem quad_adaptive_selected {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k B : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ a b c m : ℕ, 0 < a → quadContent a b c ≤ B →
      ∀ S : Finset ℕ, S ⊆ Finset.range L → L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (quadIndex a b c (m+r)) < S.card * ε := by
  filter_upwards [quad_uniform_error hj hn k B (mul_pos hd he)] with L h
  intro a b c m ha hb S hs hc
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => show 0 ≤ logJumpError j k (quadIndex a b c (m+i)) from abs_nonneg _)) ?_
  exact (h a b c m ha hb).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc he.le)

/-- Three observations suffice. Only k, the content bound and the
parameter window length have to be fixed at the given slope. -/
def quadTriplePass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k B K : ℕ, ∃ᶠ m : ℕ in atTop, ∃ a b c : ℕ, 0 < a ∧
    quadContent a b c ≤ B ∧ 2 < (quadHits j k a b c m K (1 / (j : ℝ))).card

theorem quadTriplePass_rate {j : ℕ} (hn : ¬ leaderException j) (h : quadTriplePass j) :
    slopeRate j ≤ 1 / (j : ℝ) := by
  obtain ⟨hj,k,B,K,hf⟩ := h
  by_contra! ht
  obtain ⟨m,⟨a,b,c,ha,hb,hs⟩,hu⟩ := (hf.and_eventually (quadHits_le_two hj hn k B K ht)).exists
  exact hs.not_ge (hu a b c ha hb)

/-- Through the certified slope range every position passes, with no
content bound. One onset works for all quadratic coefficients, progressions
and block lengths at once. -/
theorem quadHits_full_through_222 :
    ∀ᶠ m : ℕ in atTop, ∀ j k a b c K : ℕ, 4 ≤ j → j ≤ 222 → 0 < a →
      ∀ u : ℝ, 0 ≤ u → quadHits j k a b c m K u = Finset.range K := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((prime_band_through_222 (show (0:ℝ) < 1 / 2 by norm_num)).and
      (primeCenterBand_unit (show (1:ℝ) / 2 < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop A] with m hm
  intro j k a b c K hj hu ha u h₀
  obtain ⟨hv, hs⟩ := testValuation_spec hj k
  unfold quadHits
  apply Finset.filter_eq_self.mpr
  intro i _
  let q := quadIndex a b c (m+i)
  let n := runIndex (testValuation j k) q
  have hq : A ≤ q := (hm.trans (Nat.le_add_right m i)).trans (quad_ge a b c _ ha)
  have hN : A ≤ n := (show A ≤ 2*q+1 by omega).trans (runIndex_lower _ _)
  have hband : primeCenterBand (1/2) n := (primeCenterBand_iff _ n).mpr
    ((hA n hN).1 (((runSlope_on _ q).trans hs).le.trans hu)).le
  have he : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  exact ((hA n hN).2 he hband).trans h₀

theorem quadTriplePass_through_222 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 222) :
    quadTriplePass j := by
  refine ⟨hj, 0, 1, 3, Eventually.frequently ?_⟩
  filter_upwards [quadHits_full_through_222] with m hm
  refine ⟨1,0,0,by decide,by decide,?_⟩
  rw [hm j 0 1 0 0 3 hj hu one_pos _ (by positivity), Finset.card_range]
  decide

theorem quadTripleMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass quadTriplePass (1 / 2) J) ↔
      RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨u, hu, hu'⟩ := exists_between hd
    have hz : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨A, hA⟩ := eventually_atTop.mp
      ((hz.eventually_lt_const hu).and (slopeRate_tendsto.eventually_const_lt hu'))
    obtain ⟨C, hC⟩ := leaderException_mass
    obtain ⟨J, hJ⟩ := h (slopeMass quadTriplePass (1 / 2) A + C)
    apply hJ.not_ge
    refine le_trans ?_ (add_le_add (le_refl (slopeMass quadTriplePass (1 / 2) A)) (hC J))
    unfold slopeMass
    rw [← Finset.sum_union_inter]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg (by intros; positivity)))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hij, hw⟩ := Finset.mem_filter.mp hj
    by_cases hjA : j ≤ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hij).1, hjA⟩, hw⟩)
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hij, ?_⟩
    by_contra he
    obtain ⟨hlo, hhi⟩ := hA j (by omega)
    exact (hlo.trans hhi).not_ge (quadTriplePass_rate he hw)
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    obtain ⟨hv, hs⟩ := testValuation_spec hj 0
    have hj' : 0 < j := by omega
    have hr := (slopeRate_le_displacement hj).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h)
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((quadIndex_tendsto (by decide : 0 < 1) 0 0).eventually
      (jumpLog_upper hv hs (hr.trans_lt (by positivity : (0:ℝ) < 1 / (j:ℝ)))))
    refine ⟨hj, 0, 1, 3, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop M] with m hm
    refine ⟨1,0,0,by decide,by decide,?_⟩
    have he : quadHits j 0 1 0 0 m 3 (1 / (j:ℝ)) = Finset.range 3 := by
      unfold quadHits
      exact Finset.filter_eq_self.mpr fun i _ => (hM (m+i) (by omega)).le
    rw [he, Finset.card_range]
    decide

#print axioms quadHits_full_through_222
#print axioms quadTriplePass_through_222
#print axioms quad_three_dvd
#print axioms quadHits_le_two
#print axioms quad_adaptive_selected
#print axioms quadTripleMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
