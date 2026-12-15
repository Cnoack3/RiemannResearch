import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.NegativeModeTests
import RiemannResearch.Analysis.ParetoGapCube
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of the dyadic gap law from a single fixed band

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §3, equation (10). The target avoids the resonance lattice
coordinatewise. The actual dyadic law keeps every occurrence.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoGap
open ActualOrdinatePath GapCube NegativeModes
open RiemannResearch.RH.Pareto.ResidueMellin (mode)
open InfiniteDyadicPrimePath (count_atTop)

/-- Group each finite list without requiring repeated indices in the mode tests. -/
private theorem grouped (s : List ℤ) :
    ∃ (d : ℕ) (r : Fin d → ℤ) (c : Fin d → ℝ), Function.Injective r ∧
      (∀ i, 0 ≤ c i) ∧ ∀ x : Path, (s.map x).sum = ∑ i, c i * x (r i) := by
  induction s with
  | nil =>
    exact ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
  | cons a s ih =>
    obtain ⟨d,r,c,hr,hc,he⟩ := ih
    by_cases ha : ∃ j, r j = a
    · obtain ⟨j,rfl⟩ := ha
      refine ⟨d,r,fun i => (if i = j then 1 else 0) + c i,hr,
        fun i => add_nonneg (by split <;> norm_num) (hc i),?_⟩
      intro x
      simp [he,add_mul,Finset.sum_add_distrib,ite_mul]
    refine ⟨d+1,Fin.cons a r,Fin.cons 1 c,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · intro he'
        simp only [Fin.cons_zero,Fin.cons_succ] at he'
        exact (ha ⟨_,he'.symm⟩).elim
      · intro he'
        simp only [Fin.cons_zero,Fin.cons_succ] at he'
        exact (ha ⟨_,he'⟩).elim
      · simp only [Fin.cons_succ]
        exact fun h => congrArg Fin.succ (hr h)
    · intro i
      cases i using Fin.cases
      · simp
      · simpa using hc _
    · intro x
      simp [he,Fin.sum_univ_succ]
def AvoidsLattice (b : ℝ) (Q : ProbabilityMeasure Path) :=
  ∀ᵐ x ∂(Q : Measure Path), ∀ j, osc (b*x j) ≠ 0

def NegativeTests (b : ℝ) (Q : ProbabilityMeasure Path) :=
  ∀ (d : ℕ) (r : Fin d → ℤ), Function.Injective r →
    ∀ m : Fin d → ℕ, (∀ i, 0 < m i) →
      Tendsto (fun T => frequencies b r (actualLaw T) (fun i => -(m i:ℤ)))
        atTop (𝓝 (frequencies b r Q (fun i => -(m i:ℤ))))

def FixedLower (b : ℝ) (Q : ProbabilityMeasure Path) :=
  ∀ (d : ℕ) (r : Fin d → ℤ), Function.Injective r →
    ModeArray.Lower (fun T => frequencies b r (actualLaw T)) (frequencies b r Q)

theorem FixedLower.negative {b : ℝ} {Q : ProbabilityMeasure Path} (h : FixedLower b Q) :
    NegativeTests b Q := by
  intro d r hr m _
  have ht := (fixed_band_upgrade b r Q).mp (h d r hr)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards with T
  rw [Real.dist_eq]
  exact ((frequencies_mass b r (actualLaw T)).2.summable.sub
    (frequencies_mass b r Q).2.summable).abs.le_tsum _ (fun _ _ => abs_nonneg _)

theorem fixedLower_of_law {Q : ProbabilityMeasure Path}
    (h : Tendsto actualLaw atTop (𝓝 Q)) (b : ℝ) : FixedLower b Q := by
  intro d r _ k ε he
  let f (x : Path) := ∏ i, mode (k i) (b*x (r i))
  have hf (x) : f x ∈ Icc (0 : ℝ) 1 := unit_prod _ _ fun i => mode_mem _ _
  let F := BoundedContinuousFunction.mkOfBound
    (⟨f,by unfold f mode; fun_prop⟩ : C(Path,ℝ)) 1 (by
      intro x y
      change |f x-f y| ≤ 1
      rw [abs_le]
      constructor <;> linarith [(hf x).1,(hf x).2,(hf y).1,(hf y).2])
  have ht : Tendsto (fun T => frequencies b r (actualLaw T) k)
      atTop (𝓝 (frequencies b r Q k)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  exact (ht.eventually_const_lt (sub_lt_self _ he)).mono fun _ hx => hx.le
theorem NegativeTests.law {b : ℝ} (hb : 0 < b) {Q : ProbabilityMeasure Path}
    (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) (hz : AvoidsLattice b Q)
    (h : NegativeTests b Q) : Tendsto actualLaw atTop (𝓝 Q) := by
  have ha : ∀ᶠ T in atTop, ∀ᵐ x ∂(actualLaw T : Measure Path), nonneg x := by
    filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
    exact actual_nn ht hc
  have hl (s : List ℤ) : Matches actualLaw Q (lap s) := by
    obtain ⟨d,r,c,hr,hc,he⟩ := grouped s
    let X (x : Path) (i : Fin d) := b*|x (r i)|
    have hx (x i) : 0 ≤ X x i := mul_nonneg hb.le (abs_nonneg _)
    have hm (i) : Measurable (fun x => X x i) := by unfold X; fun_prop
    have hz' : ∀ᵐ x ∂(Q : Measure Path), ∀ i, osc (X x i) ≠ 0 := by
      filter_upwards [hq,hz] with x hn ha'
      intro i
      simpa only [X,abs_of_nonneg (hn _)] using ha' (r i)
    have hn : Negative actualLaw Q X := by
      intro m hm'
      have hfreq (R : ProbabilityMeasure Path) (hp : ∀ᵐ x ∂(R : Measure Path), nonneg x) :
          (∫ x, ∏ i, mode (-(m i:ℤ)) (X x i) ∂R) =
            frequencies b r R (fun i => -(m i:ℤ)) := by
        apply integral_congr_ae
        filter_upwards [hp] with x hx'
        simp only [X,abs_of_nonneg (hx' _)]
      unfold Matches
      rw [hfreq Q hq]
      apply (h d r hr m hm').congr'
      exact ha.mono fun _ ht => (hfreq _ ht).symm
    have hp := hn.laplace hm hx hz' (fun i => c i/b) (fun i => div_nonneg (hc i) hb.le)
    have he' (R : ProbabilityMeasure Path) (hs : ∀ᵐ x ∂(R : Measure Path), nonneg x) :
        (∫ x, ∏ i, damp (c i/b) (X x i) ∂R) = ∫ x, lap s x ∂R := by
      apply integral_congr_ae
      filter_upwards [hs] with x hnon
      simp only [lap,he,damp,X,abs_of_nonneg (hnon _),← Real.exp_sum,Finset.sum_neg_distrib]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    unfold Matches at hp ⊢
    rw [he' Q hq] at hp
    exact hp.congr' (ha.mono fun _ ht => he' _ ht)
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  exact tendsto_of_laplace (P := fun n => actualLaw (t n)) (ht.eventually ha) hq
    (fun s => (hl s).comp ht)

/-- One-sided comparisons on distinct offsets at one fixed positive band.
No unbounded observable of the actual gaps occurs in the hypotheses. -/
theorem fixed_band_iff_law {b : ℝ} (hb : 0 < b) {Q : ProbabilityMeasure Path}
    (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) (hz : AvoidsLattice b Q) :
    FixedLower b Q ↔ Tendsto actualLaw atTop (𝓝 Q) :=
  ⟨fun h => h.negative.law hb hq hz,fun h => fixedLower_of_law h b⟩

theorem negative_tests_iff_law {b : ℝ} (hb : 0 < b) {Q : ProbabilityMeasure Path}
    (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) (hz : AvoidsLattice b Q) :
    NegativeTests b Q ↔ Tendsto actualLaw atTop (𝓝 Q) :=
  ⟨fun h => h.law hb hq hz,fun h => (fixedLower_of_law h b).negative⟩
theorem avoidsLattice_of_atomless {b : ℝ} (hb : 0 < b) {Q : ProbabilityMeasure Path}
    (hat : ∀ j : ℤ, ∀ t : ℝ, (Q : Measure Path) {x | x j = t} = 0) : AvoidsLattice b Q := by
  have hn : ∀ᵐ x ∂(Q : Measure Path), ∀ j : ℤ, ∀ m : ℤ, x j ≠ m/b := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro m
    simpa only [ae_iff,not_not] using hat j (m/b)
  filter_upwards [hn] with x hx
  intro j hz
  unfold osc at hz
  have hs := sq_eq_zero_iff.mp hz
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hs
  apply hx j m
  rw [eq_div_iff hb.ne']
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith only [hm]
def RetainedLower (b : ℝ) (Q : ProbabilityMeasure Path) :=
  ∀ (d : ℕ) (r : Fin d → ℤ), Function.Injective r →
    ModeArray.Lower (fun T => retained b r (actualLaw T)) (retained b r Q)

private theorem retained_eq (b : ℝ) {d : ℕ} (r : Fin d → ℤ) (m : Fin d → ℕ)
    (Q : ProbabilityMeasure Path) (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) :
    (∫ x : Path, ∏ i, adjacent (m i) (b*|x (r i)|) ∂Q) = retained b r Q m := by
  apply integral_congr_ae
  filter_upwards [hq] with x hx
  simp only [adjacent,abs_of_nonneg (hx _)]

theorem retained_iff_law {b : ℝ} (hb : 0 < b) {Q : ProbabilityMeasure Path}
    (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x) (hz : AvoidsLattice b Q) :
    RetainedLower b Q ↔ Tendsto actualLaw atTop (𝓝 Q) := by
  have ha : ∀ᶠ T in atTop, ∀ᵐ x ∂(actualLaw T : Measure Path), nonneg x := by
    filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
    exact actual_nn ht hc
  have hx (x : Path) (j : ℤ) : 0 ≤ b*|x j| := mul_nonneg hb.le (abs_nonneg _)
  constructor
  · intro h
    apply NegativeTests.law hb hq hz
    intro d r hr m hm
    let X (x : Path) (i : Fin d) := b*|x (r i)|
    have ht := (retained_upgrade hb r hq).mp (h d r hr)
    have hn : Negative actualLaw Q X := by
      apply negative_from_adjacent (fun i => by fun_prop) (fun x i => hx x (r i))
      intro k _
      have hk : Tendsto (fun T => retained b r (actualLaw T) k) atTop (𝓝 (retained b r Q k)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
        filter_upwards [ha] with T hp
        rw [Real.dist_eq]
        exact ((retained_mass hb r _ hp).2.summable.sub
          (retained_mass hb r Q hq).2.summable).abs.le_tsum _ (fun _ _ => abs_nonneg _)
      unfold Matches
      rw [retained_eq b r k Q hq]
      exact hk.congr' (ha.mono fun _ hp => (retained_eq b r k _ hp).symm)
    have hh (R : ProbabilityMeasure Path) (hp : ∀ᵐ x ∂(R : Measure Path), nonneg x) :
        (∫ x, ∏ i, mode (-(m i:ℤ)) (X x i) ∂R) =
          frequencies b r R (fun i => -(m i:ℤ)) := by
      apply integral_congr_ae
      filter_upwards [hp] with x hy
      simp only [X,abs_of_nonneg (hy _)]
    have he := hn m hm
    unfold Matches at he
    rw [hh Q hq] at he
    exact he.congr' (ha.mono fun _ hp => hh _ hp)
  · intro h d r _ k ε he
    let f (x : Path) := ∏ i, adjacent (k i) (b*|x (r i)|)
    have hf (x) : f x ∈ Icc (0 : ℝ) 1 := unit_prod _ _ fun i => adjacent_mem _ (hx x _)
    have hc : Continuous f := continuous_finsetProd _ fun i _ =>
      (adjacent_cont _).comp (show Continuous (fun x : Path => b*|x (r i)|) by fun_prop)
    let F := BoundedContinuousFunction.mkOfBound (⟨f,hc⟩ : C(Path,ℝ)) 1 (by
      intro x y
      change |f x-f y| ≤ 1
      rw [abs_le]
      constructor <;> linarith [(hf x).1,(hf x).2,(hf y).1,(hf y).2])
    have ht : Tendsto (fun T => ∫ x, f x ∂actualLaw T) atTop (𝓝 (∫ x, f x ∂Q)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
    unfold f at ht
    rw [retained_eq b r k Q hq] at ht
    filter_upwards [ha,ht.eventually_const_lt (sub_lt_self _ he)] with T hp ht'
    exact ht'.le.trans_eq (retained_eq b r k _ hp)
end RiemannResearch.Analysis.ParetoGap
