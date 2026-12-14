import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Weighted two-position tests for upward prime jumps

Each slope contributes at most once, even if many progressions pass.
The exceptional set is independent of both the progression and the
exponent. Controlling its mass allows arbitrarily slow divergence in
the prime test, with a different allowance at each slope.
-/

noncomputable section
open Filter Zeta23
open scoped Topology Classical
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Mass through J, with each successful slope counted once. -/
def slopeMass (P : ℕ → Prop) (p : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 4 J).filter P, 1 / (j:ℝ)^p

def pairPass (d : ℕ → ℝ) (j : ℕ) : Prop :=
  ∃ k : ℕ, expRiseWindows (testValuation j k) 2 (d j)

/-- Outside one exceptional set the two-position test is exact for all
nonnegative tolerances, including equality, on every progression. -/
theorem pairPass_exact {j : ℕ} (hj : 4 ≤ j) (hm : ¬ pairMiss j)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    expRiseWindows (testValuation j k) 2 u ↔ ∀ z ∈ modes j, rate j z ≤ u := by
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  exact ⟨fun hw z hz => le_of_not_gt fun hr => hm ⟨k,u,hu,hw,z,hz,hr⟩,
    fun h => expRiseWindows_of_le_rates hv hs hu h 2⟩

private theorem mass_step {P Q : ℕ → Prop} {M : ℕ} (hm : 2 ≤ M)
    {p s : ℝ} (hp : 0 < p)
    (h : ∀ j : ℕ, M ≤ j → P j → Q j)
    (hc : (((Finset.Icc (2*M) ((2*M)^2)).filter Q).card:ℝ) ≤ (2 * ((2*M:ℕ):ℝ))^s) :
    slopeMass P p ((2*M)^2) ≤ slopeMass P p (M^2) +
      (4:ℝ)^s / (M:ℝ)^(p+p-s) := by
  let F := (Finset.Icc 4 ((2*M)^2)).filter P
  let S := F.filter fun j => M^2 < j
  let H := (Finset.Icc 4 (M^2)).filter P
  have hs : F ⊆ H ∪ S := by
    intro j hj
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hj
    rcases le_or_gt j (M^2) with hl|hl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,hl⟩,hp'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hl⟩)
  have hd : Disjoint H S :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2.not_ge
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hsub : S ⊆ (Finset.Icc (2*M) ((2*M)^2)).filter Q := by
    intro j hj
    obtain ⟨hj',hl⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hj'
    have h2 : 2*M ≤ j := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2,(Finset.mem_Icc.mp hi).2⟩,
      h j (by omega) hp'⟩
  have hM : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold slopeMass
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  rw [Finset.sum_union hd]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _j ∈ S, 1 / ((M:ℝ)^2)^p := by
      apply Finset.sum_le_sum
      intro j hj
      have hl : M^2 < j := (Finset.mem_filter.mp hj).2
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl.le) hp.le)
    _ = (S.card:ℝ) / ((M:ℝ)^2)^p := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ (2 * ((2*M:ℕ):ℝ))^s / ((M:ℝ)^2)^p :=
      div_le_div_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc)
        (by positivity)
    _ = (4:ℝ)^s / (M:ℝ)^(p+p-s) := by
      push_cast
      rw [show 2 * (2 * (M:ℝ)) = 4 * M by ring,Real.mul_rpow (by norm_num) hM.le,
        pow_two, Real.mul_rpow hM.le hM.le, Real.rpow_sub hM, Real.rpow_add hM]
      field_simp

/-- A power saving in the quadratic bands yields bounded partial mass.
The correction term pays for every subsequent doubling. -/
theorem slopeMass_bound_of_band {P Q : ℕ → Prop} {p s : ℝ} (hp : 0 < p) (hs : s < p+p)
    (h : ∀ᶠ j in atTop, P j → Q j)
    (hc : ∀ᶠ M : ℕ in atTop, (((Finset.Icc M (M^2)).filter Q).card:ℝ) ≤ (2 * (M:ℝ))^s) :
    ∃ C : ℝ, ∀ J, slopeMass P p J ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hc)
  let d := p+p-s
  let R := (2:ℝ)^d
  let K := (4:ℝ)^s * R / (R-1)
  have hr : 1 < R := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr hs)
  have hr' : 0 < R := zero_lt_one.trans hr
  have hr'' := sub_pos.mpr hr
  have hk : 0 < K := by unfold K; positivity
  let V := fun M : ℕ => slopeMass P p (M^2) + K / (M:ℝ)^d
  have step (M : ℕ) (hm : N+2 ≤ M) : V (2*M) ≤ V M := by
    have hM : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h₁ := mass_step (P := P) (Q := Q) (by omega : 2 ≤ M) hp
      (fun j hj => (hN j (by omega)).1) (hN (2*M) (by omega)).2
    have he : (4:ℝ)^s / (M:ℝ)^d + K / ((2*M:ℕ):ℝ)^d = K / (M:ℝ)^d := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le]
      change (4:ℝ)^s / (M:ℝ)^d + K / (R * (M:ℝ)^d) = K / (M:ℝ)^d
      unfold K
      field_simp
      <;> ring
    unfold V
    unfold d at he ⊢
    linarith only [h₁,he]
  have aux (J : ℕ) : ∃ M : ℕ, N+2 ≤ M ∧ J ≤ M ∧ V M ≤ V (N+2) := by
    induction J with
    | zero => exact ⟨N+2,le_rfl,Nat.zero_le _,le_rfl⟩
    | succ J ih =>
      obtain ⟨M,hm,hj,hv⟩ := ih
      exact ⟨2*M,by omega,by omega,(step M hm).trans hv⟩
  refine ⟨V (N+2),fun J => ?_⟩
  obtain ⟨M,hm,hj,hv⟩ := aux J
  apply le_trans _ hv
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ K / (M:ℝ)^d))
  unfold slopeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro j hmem
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,by nlinarith⟩,hp'⟩

theorem slopeMass_bound_of_eventually_pairMiss {P : ℕ → Prop} {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1/2)
    (hd : u < maximalDisplacement) (h : ∀ᶠ j in atTop, P j → pairMiss j) :
    ∃ C : ℝ, ∀ J, slopeMass P (3*(1/2-u)/(3/2-u)/2) J ≤ C := by
  have hden : 0 < 3/2-u := by linarith
  have hp : 0 < 3*(1/2-u)/(3/2-u)/2 := by
    have := sub_pos.mpr hu
    positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
  obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) hden]
    linarith only [hb]
  obtain ⟨s,hs,hs'⟩ := exists_between hq
  refine slopeMass_bound_of_band (Q := pairMiss) (s := s) hp (by linarith only [hs']) h ?_
  filter_upwards [(pairMissBand_power_zero (h₀.trans hb.le) hd' hu' hs).eventually_le_const
    zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hm'
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

/-- Unconditionally the common exceptional set has finite inverse
square-root mass. If D = 0, there are no exceptions at slopes ≥ 4. -/
theorem pairMiss_mass :
    ∃ C : ℝ, ∀ J, slopeMass pairMiss (1/2) J ≤ C := by
  rcases eq_or_lt_of_le maximalDisplacement_nonneg with hd|hd
  · refine ⟨0,fun J => ?_⟩
    have he : (Finset.Icc 4 J).filter pairMiss = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hi,k,u,h₀,_,z,hz,hr⟩ := Finset.mem_filter.mp hj
      have hh := (rate_lt (Finset.mem_Icc.mp hi).1 hz).trans_le
        ((le_abs_self _).trans (displacement_le_maximal hz))
      linarith
    simp only [slopeMass,he,Finset.sum_empty,le_refl]
  · have h := slopeMass_bound_of_eventually_pairMiss (P := pairMiss) le_rfl (by norm_num) hd
      (Eventually.of_forall fun _ h => h)
    norm_num at h
    exact h

theorem slopeMass_unbounded_of_eventually {P : ℕ → Prop} {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2)
    (h : ∀ᶠ j in atTop, P j) :
    ∀ C : ℝ, ∃ J, C < slopeMass P p J := by
  intro C
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨M,hm,hM,hc⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop (4:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C+2))))).exists
  have hp' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsub : Finset.Icc M (M^2) ⊆ (Finset.Icc 4 (M^2)).filter P := by
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM.trans hl,hr⟩,hN j (hm.trans hl)⟩
  refine ⟨M^2,?_⟩
  change C+2 < (M:ℝ) at hc
  have he : ((M:ℝ)^2)^p ≤ M := by
    rw [pow_two,Real.mul_rpow hp'.le hp'.le,← Real.rpow_add hp']
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ M) : 1 ≤ (M:ℝ)) (by linarith : p+p ≤ 1)
  calc
    C < ((Finset.Icc M (M^2)).card:ℝ) / M := by
      rw [lt_div_iff₀ hp', Nat.card_Icc, Nat.cast_sub (by nlinarith : M ≤ M^2+1)]
      push_cast
      nlinarith only [hp', mul_lt_mul_of_pos_right hc hp']
    _ = ∑ _j ∈ Finset.Icc M (M^2), 1 / (M:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ∑ j ∈ Finset.Icc M (M^2), 1 / (j:ℝ)^p := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
      have : 0 < j := by omega
      exact one_div_le_one_div_of_le (by positivity)
        ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) hp.le).trans he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- One prime-only weighted test. The exponent schedule may converge
arbitrarily slowly, even from slightly below the requested strip. -/
theorem pairMass_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1/2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174/10000) / (j:ℝ)) ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (pairPass d) (3*(1/2-u)/(3/2-u)/2) J) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro hm
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    have h : ∀ᶠ j in atTop, pairPass d j → pairMiss j := by
      filter_upwards [hl,ht.eventually_lt_const hb,eventually_first (h₀.trans hb.le) hb']
        with j hj hj' hz
      rintro ⟨k,hk⟩
      obtain ⟨z,hz,hr⟩ := hz
      exact ⟨k,d j,(le_max_left _ _).trans hj,hk,z,hz.1,hj'.trans hr⟩
    obtain ⟨C,hC⟩ := slopeMass_bound_of_eventually_pairMiss h₀ hu hd h
    obtain ⟨J,hJ⟩ := hm C
    exact hJ.not_ge (hC J)
  · intro hd
    have hden : 0 < 3/2-u := by linarith
    have hp : 0 < 3*(1/2-u)/(3/2-u) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hden
    have hq : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    refine slopeMass_unbounded_of_eventually (by positivity) (by linarith) ?_
    filter_upwards [hl,eventually_ge_atTop (4:ℕ)] with j hj hj'
    obtain ⟨hv,hs⟩ := testValuation_spec hj' 0
    refine ⟨0,expRiseWindows_of_le_rates hv hs ((le_max_left _ _).trans hj) ?_ 2⟩
    intro z hz
    exact (rate_lt_clipped hj' hz).le.trans
      ((max_le_max le_rfl (by linarith only [hd])).trans hj)

theorem pairMass_iff_RH {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (pairPass d) (1/2) J) ↔ RiemannHypothesis := by
  have h := pairMass_iff_strip le_rfl (by norm_num) ht (by
    filter_upwards [hl] with j hj
    refine max_le hj ?_
    have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
    linarith)
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis :=
    ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h' maximalDisplacement_nonneg),
      fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩
  norm_num at h
  exact h.trans he

#print axioms pairMiss_mass
#print axioms pairMass_iff_strip
#print axioms pairMass_iff_RH

end RiemannResearch.Analysis.PrimeRuns
