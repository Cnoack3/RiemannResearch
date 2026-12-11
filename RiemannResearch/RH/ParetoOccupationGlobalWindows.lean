import RiemannResearch.RH.ParetoOccupationWindowLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.Disjointed

/-!
# A global random measure from an exhaustion by coupled spatial windows

Source: PARETO_OCCUPATION_LAWS.md, Theorem 4 (nested window construction).
The construction uses only adjacent pair laws. Agreement on rational half-lines
is a countable family of measurable events, so every adjacent restriction
holds on a single event of full probability.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open RiemannResearch.Probability.EventLimit

/-- The right measure need not be known to be finite. -/
theorem finite_ext_rat {μ ν : Measure ℝ} (hμ : μ univ < ⊤)
    (h : ∀ q : ℚ, μ (Iic (q : ℝ)) = ν (Iic (q : ℝ))) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (n : ℝ))
    Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  · intro n
    apply Set.mem_iUnion.mpr
    exact ⟨(n : ℚ), by simp⟩
  · intro n
    exact ((measure_mono (subset_univ _)).trans_lt hμ).ne
  · intro A hA
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hA
    rw [Set.mem_singleton_iff.mp hq]
    exact h q

private theorem shell_measurable {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n))
    (n : ℕ) : MeasurableSet (disjointed B n) := by
  rw [disjointed_eq_inter_compl]
  exact (hB n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hB j).compl)

private theorem shell_restriction {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) (hcov : (⋃ n, B n) = univ) (c : ℕ → Measure ℝ)
    (hstep : ∀ n, c n = (c (n + 1)).restrict (B n)) (n : ℕ) :
    (Measure.sum (fun m => (c m).restrict (disjointed B m))).restrict (B n) = c n := by
  have hsub (i j : ℕ) (h : i ≤ j) : (c j).restrict (B i) = c i := by
    induction j, h using Nat.le_induction with
    | base =>
      calc
        _ = ((c (i + 1)).restrict (B i)).restrict (B i) :=
          congrArg (fun m : Measure ℝ => m.restrict (B i)) (hstep i)
        _ = (c (i + 1)).restrict (B i) := Measure.restrict_restrict_of_subset (subset_refl _)
        _ = c i := (hstep i).symm
    | succ j hij ih =>
      rw [← Measure.restrict_restrict_of_subset (μ := c (j + 1)) (hmono hij),← hstep j,ih]
  have he (m : ℕ) :
      ((c m).restrict (disjointed B m)).restrict (B n) = (c n).restrict (disjointed B m) := by
    rcases lt_or_ge m n with h | h
    · have hmn := (disjointed_subset B m).trans (hmono h.le)
      rw [Measure.restrict_restrict (hB n),inter_eq_self_of_subset_right hmn,
        ← hsub m n h.le,Measure.restrict_restrict_of_subset (disjointed_subset B m)]
    · rw [Measure.restrict_comm (hB n),hsub n m h]
  rw [Measure.restrict_sum _ (hB n)]
  simp_rw [he]
  rw [← Measure.restrict_iUnion (disjoint_disjointed B) (shell_measurable hB),
    iUnion_disjointed,hcov,Measure.restrict_univ]

/-- A sample consists of the successive disjoint shells taken from the coupled
windows. All restrictions and local finiteness hold simultaneously. -/
theorem exists_global_of_window_pairs {Ω : Type*} [MeasurableSpace Ω]
    (W : Measure Ω) [IsProbabilityMeasure W] {B : ℕ → Set ℝ}
    (hB : ∀ n, MeasurableSet (B n)) (hmono : Monotone B) (hcov : (⋃ n, B n) = univ)
    {P : ℕ → Measure (Measure ℝ)}
    (hsupp : ∀ n A, MeasurableSet A →
      (∀ (k : ℕ) (x : Fin k → ℝ), Function.Injective x →
        (atoms x).restrict (B n) ∈ A) → P n A = 1)
    (X : ℕ → Ω → Measure ℝ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, W.map (X n) = P n)
    (hpair : ∀ n, W.map (fun ω => (X n ω, X (n + 1) ω)) =
      (P (n + 1)).map (fun m => (m.restrict (B n), m))) :
    ∃ G : Ω → Measure ℝ, Measurable G ∧
      (∀ᵐ ω ∂W, ∀ n, (G ω).restrict (B n) = X n ω ∧ (G ω) (B n) < ⊤) ∧
      ∀ n, W.map (fun ω => (G ω).restrict (B n)) = P n := by
  have hfinite (n : ℕ) : ∀ᵐ ω ∂W, X n ω univ < ⊤ := by
    let A := {m : Measure ℝ | m univ < ⊤}
    have hA : MeasurableSet A := measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
      measurable_const
    apply (mem_ae_iff_prob_eq_one ((hX n) hA)).mpr
    rw [← Measure.map_apply (hX n) hA,hlaw]
    apply hsupp n A hA
    intro k x _
    change (atoms x).restrict (B n) univ < ⊤
    rw [Measure.restrict_apply_univ,atoms_apply (hB n)]
    exact ENNReal.natCast_lt_top _
  have htest (n : ℕ) (q : ℚ) :
      ∀ᵐ ω ∂W, X n ω (Iic (q : ℝ)) = ((X (n + 1) ω).restrict (B n)) (Iic (q : ℝ)) := by
    let A := {z : Measure ℝ × Measure ℝ |
      z.1 (Iic (q : ℝ)) = (z.2.restrict (B n)) (Iic (q : ℝ))}
    have hA : MeasurableSet A := measurableSet_eq_fun
      ((Measure.measurable_coe measurableSet_Iic).comp measurable_fst)
      ((Measure.measurable_coe measurableSet_Iic).comp
        ((measurable_restriction (hB n)).comp measurable_snd))
    have hxy : Measurable (fun ω => (X n ω, X (n + 1) ω)) := (hX n).prodMk (hX (n + 1))
    have hr : Measurable (fun m : Measure ℝ => (m.restrict (B n), m)) :=
      (measurable_restriction (hB n)).prodMk measurable_id
    apply (mem_ae_iff_prob_eq_one (hxy hA)).mpr
    rw [← Measure.map_apply hxy hA,hpair,Measure.map_apply hr hA]
    apply hsupp (n + 1) _ (hr hA)
    intro k x _
    exact rfl
  have hstep (n : ℕ) : ∀ᵐ ω ∂W, X n ω = (X (n + 1) ω).restrict (B n) := by
    filter_upwards [hfinite n,ae_all_iff.mpr (htest n)] with ω hf he
    exact finite_ext_rat hf he
  let G := fun ω => Measure.sum (fun n => (X n ω).restrict (disjointed B n))
  have hG : Measurable G := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [G,Measure.sum_apply _ hA]
    exact Measurable.tsum fun n => (Measure.measurable_coe hA).comp
      ((measurable_restriction (shell_measurable hB n)).comp (hX n))
  have hgood : ∀ᵐ ω ∂W, ∀ n, (G ω).restrict (B n) = X n ω ∧ (G ω) (B n) < ⊤ := by
    filter_upwards [ae_all_iff.mpr hstep,ae_all_iff.mpr hfinite] with ω hs hf
    intro n
    have he : (G ω).restrict (B n) = X n ω :=
      shell_restriction hB hmono hcov (fun i => X i ω) hs n
    exact ⟨he,by rw [← Measure.restrict_apply_univ,he]; exact hf n⟩
  refine ⟨G,hG,hgood,?_⟩
  intro n
  exact (Measure.map_congr (hgood.mono fun ω h => (h n).1)).trans (hlaw n)

end RiemannResearch.RH.Pareto.OccupationLaw
