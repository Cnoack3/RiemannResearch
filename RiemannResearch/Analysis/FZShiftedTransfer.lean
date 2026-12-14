import RiemannResearch.Analysis.FZThinWindow
import RiemannResearch.Analysis.FZActualSmoothing
import RiemannResearch.Analysis.FZProductControl
import RiemannResearch.Analysis.FZWeakProduct
import Mathlib.Tactic

/-!
# Transfer from the shifted levels with exceptional lattice nodes

The square means are unconditional. A comparison with complex values
near the critical line is still required. An exceptional set of order
T / (log T)^(1/(1-c)) may be omitted at every height and every phase.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem full_block_range {H : ℝ} (hH : 1 < H) (T : ℝ) :
    ∃ m : ℕ, blockRange H T m ∧ blockTop T m < H := by
  have h : ∃ m : ℕ, blockTop T m < H := by
    obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_gt_atTop T)).exists
    exact ⟨m,lt_trans ((div_lt_one (by positivity : (0:ℝ) < 2^m)).mpr hm) hH⟩
  exact ⟨Nat.find h,fun i hi => le_of_not_gt (Nat.find_min h (Finset.mem_range.mp hi)),
    Nat.find_spec h⟩

theorem shifted_exception_count {α : ℝ} (ha : 0 < α) :
    ∃ H B : ℝ, 1 < H ∧ 0 < B ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ z v : ℝ,
      (((nodes α T z).filter (fun j =>
        v / 2 ≤ Real.log (shiftedLevel α T z m j))).card : ℝ) * Real.exp v ≤ B*T := by
  obtain ⟨H,B,hH,hB,he⟩ := shiftedLevel_sum ha
  refine ⟨H,B,hH,hB,?_⟩
  intro T ht m hm z v
  let J := (nodes α T z).filter fun j => v / 2 ≤ Real.log (shiftedLevel α T z m j)
  refine le_trans (b:=∑ _ ∈ J, Real.exp v) (by simp [J]) ?_
  refine le_trans (b:=∑ j ∈ J, Real.exp (2 * Real.log (shiftedLevel α T z m j))) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
    linarith only [(Finset.mem_filter.mp hj).2]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => Real.exp_nonneg _)).trans (he T ht m hm z)

/-- The open comparison concerns analytic values alone. The exceptional nodes
may vary with the full stack, height and phase. -/
def ShiftedComparison (α c κ K : ℝ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ T : ℝ in atTop,
    ∀ z ∈ Icc (0:ℝ) 1, ∃ m : ℕ, blockRange H T m ∧ blockTop T m < H ∧
      ∃ E : Finset ℤ, (E.card : ℝ) * Real.exp (thinMark c T) ≤ F*T ∧
        ∀ j ∈ nodes α T z, j ∉ E →
          ProductControl T (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T)
            κ K (shiftedLevel α T z m j)

theorem localMass_of_shifted_comparison {α c κ K : ℝ}
    (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) (hk : 1 ≤ κ)
    (hK : 0 ≤ K) (hw : 1 ≤ 2*α*κ) (hcost : c*κ < 2)
    (hp : ShiftedComparison α c κ K) : ∃ A : ℝ, LocalMass α c A := by
  classical
  unfold ShiftedComparison at hp
  obtain ⟨H₀,B,h₀,hB,hb⟩ := shifted_band_unconditional ha
  obtain ⟨H,⟨F,hF,hf⟩,hH⟩ := (hp.and (eventually_ge_atTop H₀)).exists
  obtain ⟨C,hC,htube⟩ := thinTube_uniform
  obtain ⟨D,hD,hd⟩ := weak_price (zero_lt_one.trans_le hk) hc hcost
  obtain ⟨U,hU,hu⟩ := uniform_tubeCost (show 0 ≤ K+1 by positivity)
  apply (localMass_iff_thin_core hc hc').mpr
  refine ⟨C*F+U*(D*B),by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop (4:ℝ),
    (thinRadius_tendsto c).eventually_le_const (by norm_num : (0:ℝ) < 1/256),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 1 (1/α)))] with T ht hT hδ hl
  have ht' : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht'
  have hL := (le_max_left _ _).trans_lt hl
  have hL' := zero_lt_one.trans hL
  have hq := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hl)
  have hv : halfWidth α T < 1 / 2 := by
    rw [halfWidth,div_lt_iff₀ (by positivity)]
    linarith
  intro y
  let z := Int.fract y
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨m,hm,_,E,hE,hgood⟩ := ht z hz
  have hm' : blockRange H₀ T m := fun i hi => hH.trans (hm i hi)
  have hrestr : coreArc α T c (radiusCut 1 1 c T 0) y =
      coreArc α T c (radiusCut 1 1 c T 0) z := by
    simp only [z,coreArc,cell,offset_fract]
  change coreArc α T c (radiusCut 1 1 c T 0) y ≤ _
  rw [hrestr,arc_eq_lattice ha hL hv c _ hz]
  let J := nodes α T z
  let A := shiftedLevel α T z m
  let R (j : ℤ) := κ*(1+Real.log (A j))
  have hs : ∑ j ∈ J, R j * Real.exp (c * R j) ≤ D*(B*T) :=
    hd J A _ (by positivity) (hb T ht' m hm' z)
  change ∑ j ∈ J, thinRow α c T z j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not J (fun j => j ∈ E),add_mul]
  refine add_le_add ?_ ?_
  · have he : (J.filter fun j => j ∈ E) ⊆ E := fun j hj => (Finset.mem_filter.mp hj).2
    refine le_trans (b:=∑ _ ∈ J.filter (fun j => j ∈ E), C * Real.exp (thinMark c T)) ?_ ?_
    · exact Finset.sum_le_sum fun j hj => htube T hT hL.le c hc hc' _ _
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 hv
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he))
      (by positivity : 0 ≤ C * Real.exp (thinMark c T))).trans ?_
    rw [mul_left_comm, mul_assoc C F]
    exact mul_le_mul_of_nonneg_left hE hC.le
  · let J' := J.filter (fun j => j ∉ E)
    have hs' : ∑ j ∈ J', R j * Real.exp (c * R j) ≤ D*(B*T) := by
      refine le_trans ?_ hs
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j _ _
      have hA : 0 ≤ Real.log (A j) := Real.log_nonneg (shiftedLevel_ge_one h₀ hm' α z j)
      unfold R
      positivity
    rw [mul_assoc U,mul_assoc D]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs' hU)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
    have hA : 1 ≤ A j := shiftedLevel_ge_one h₀ hm' α z j
    have hr : κ ≤ R j := by unfold R; nlinarith [Real.log_nonneg hA]
    have hh : halfWidth α T ≤ R j / Real.log T := by
      unfold halfWidth
      have ha' : 0 < 2*α := by positivity
      rw [show 1 / (2*α*Real.log T) = (1 / (2*α)) / Real.log T by ring]
      exact div_le_div_of_nonneg_right (((div_le_iff₀ ha').mpr (by linarith)).trans hr) hL'.le
    refine hu hT hc (Finset.mem_filter.mp hj1).2 hv (hk.trans hr) hh ?_
    by_cases hg : 256*R j < Real.log T
    · exact Or.inr (small_disk_test ht' (by unfold halfWidth; positivity) hk hA
        (hgood j hj1 hj2) hg)
    · exact Or.inl ⟨le_of_not_gt hg,by nlinarith⟩

theorem log_of_shifted_comparison {α c κ K : ℝ}
    (ha : 0 < α) (hc : 0 < c) (hc' : c < 1) (hk : 1 ≤ κ)
    (hK : 0 ≤ K) (hw : 1 ≤ 2*α*κ) (hcost : c*κ < 2)
    (hp : ShiftedComparison α c κ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨_,h⟩ := localMass_of_shifted_comparison ha hc.le hc' hk hK hw hcost hp
  exact log_of_localMass ha hc h

#print axioms localMass_of_shifted_comparison
#print axioms log_of_shifted_comparison

end RiemannResearch.Analysis.FZInterval
