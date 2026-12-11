import RiemannResearch.Analysis.SinePalmGapBlockSieve
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Equal-threshold sine Palm probabilities at every fixed rank

The Fredholm series of the first d + 1 ordered positions has a modulus obtained
by integrating its bounded determinant over a difference of nested boxes.
This calculation only concerns the model and assumes no limit law for zeros.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve
open SinePalmRankTail RiemannResearch.RH.Pareto.ResidueMellin

/-- The first d + 1 reduced Palm points lie in (0,q]. -/
def rankCDF (d : ℕ) (q : ℝ) := palmBlockSeries q (fun _ : Fin (d + 1) => q)

theorem rankCDF_eq_probability {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : AriasRodgersSpacing.SinePalmForwardLaw P) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    rankCDF d q = (P : Measure (ℕ → ℝ)).real {y | ∀ i : Fin (d + 1), y i.val ≤ q} :=
  (hP d (fun _ => q) q hq (fun _ => le_rfl)).symm

private theorem rankCoeff_nested (d r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |palmCoeff b (fun _ : Fin (d + 1) => b) r - palmCoeff a (fun _ : Fin (d + 1) => a) r| ≤
      (b^(d + 1 + r) - a^(d + 1 + r)) / r.factorial := by
  classical
  let B (u : ℝ) := Set.univ.pi (fun _ : Fin (d + 1 + r) => Ioc 0 u)
  let D (z : Fin (d + 1 + r) → ℝ) := (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det
  let S : Set (Fin (d + 1 + r) → ℝ) := {z |
    StrictMono (fun i : Fin (d + 1) => z (i.castAdd r)) ∧
    ∀ i : Fin r, z (i.natAdd (d + 1)) < z ((Fin.last d).castAdd r)}
  let f := S.indicator D
  have he (u : ℝ) : palmCoeff u (fun _ : Fin (d + 1) => u) r =
      (∫ z in B u, f z) / r.factorial := by
    unfold palmCoeff
    congr 1
    apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    intro z hz
    have hx : ∀ i : Fin (d + 1), z (i.castAdd r) ≤ u :=
      fun i => (hz (i.castAdd r) (Set.mem_univ _)).2
    simp only [hx, implies_true, true_and, f, Set.indicator, S, mem_ofPred_eq, D]
    split_ifs <;> rfl
  have hS : MeasurableSet S := by
    simp only [S, StrictMono, ofPred_and, ofPred_forall]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have cd : Continuous D := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))).sub
      ((Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))).mul
       (Real.continuous_sinc.comp (continuous_const.mul (continuous_apply j))))
  have sub : B a ⊆ B b := fun z hz i hi => ⟨(hz i hi).1,(hz i hi).2.trans hab⟩
  have subae : B a ≤ᵐ[volume] B b := ae_of_all _ fun _ hx => sub hx
  have hvol {u : ℝ} (hu : 0 ≤ u) :
      (∫ _ : Fin (d + 1 + r) → ℝ in B u, (1 : ℝ)) = u^(d + 1 + r) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simpa [B, Measure.real] using
      (Real.volume_pi_Ioc_toReal (a := fun _ : Fin (d + 1 + r) => (0 : ℝ))
        (b := fun _ => u) (fun _ => hu))
  have hp (z) : 0 ≤ f z ∧ f z ≤ 1 := by
    by_cases hz : z ∈ S
    · rw [show f z = D z from Set.indicator_of_mem hz D]
      exact ⟨(reducedSineKernel_posSemidef z).det_nonneg, reducedSineKernel_det_le_one z⟩
    · simp [f, hz]
  have hi : IntegrableOn (fun _ : Fin (d + 1 + r) → ℝ => (1 : ℝ)) (B b) :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have hf : IntegrableOn f (B b) :=
    hi.mono' (cd.measurable.indicator hS).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hp z).1] using (hp z).2)
  have hlo := setIntegral_mono_set hf (ae_of_all _ fun z => (hp z).1) subae
  have hhi := setIntegral_mono_set (hi.sub hf) (ae_of_all _ fun z => sub_nonneg.mpr (hp z).2) subae
  change (∫ z in B a, 1 - f z) ≤ ∫ z in B b, 1 - f z at hhi
  rw [integral_sub (hi.mono_set sub) (hf.mono_set sub), integral_sub hi hf,
    hvol ha, hvol (ha.trans hab)] at hhi
  rw [he b, he a, ← sub_div, abs_div, Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact div_le_div_of_nonneg_right (by linarith only [hhi]) (Nat.cast_nonneg _)

private theorem majorant (d : ℕ) (w : ℝ) :
    HasSum (fun r : ℕ => w^(d + 1 + r) / (r.factorial : ℝ)) (w^(d + 1) * Real.exp w) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [pow_add, mul_div_assoc] using
    (NormedSpace.expSeries_div_hasSum_exp w).mul_left (w^(d + 1))

private theorem signed (d : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    Summable (fun r : ℕ => (-1 : ℝ)^r * palmCoeff w (fun _ : Fin (d + 1) => w) r) := by
  apply (majorant d w).summable.of_norm_bounded
  intro r
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_palmCoeff_le hw _ r

theorem rankCDF_modulus (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |rankCDF d b - rankCDF d a| ≤ b^(d + 1)*Real.exp b - a^(d + 1)*Real.exp a := by
  have hs := (signed d (ha.trans hab)).hasSum.sub (signed d ha).hasSum
  have he := (majorant d b).sub (majorant d a)
  unfold rankCDF palmBlockSeries
  rw [← Real.norm_eq_abs, ← he.tsum_eq]
  rw [← (signed d (ha.trans hab)).tsum_sub (signed d ha)]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_le_tsum (fun r => ?_) he.summable)
  simp only [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, ← sub_div]
  exact rankCoeff_nested d r ha hab

theorem rankCDF_zero (d : ℕ) : rankCDF d 0 = 0 := by
  unfold rankCDF palmBlockSeries
  have hz : (fun r : ℕ => (-1 : ℝ)^r * palmCoeff 0 (fun _ : Fin (d + 1) => 0) r) =
      fun _ => (0 : ℝ) := by
    funext r
    have h := abs_palmCoeff_le (Q := 0) le_rfl (fun _ : Fin (d + 1) => 0) r
    rw [zero_pow (by omega : d + 1 + r ≠ 0), zero_div] at h
    rw [abs_nonpos_iff.mp h, mul_zero]
  rw [hz]
  simp

theorem rankCDF_continuousOn (d : ℕ) : ContinuousOn (rankCDF d) (Ici 0) := by
  intro a ha
  have hc : Continuous (fun b : ℝ => b^(d + 1)*Real.exp b) := by fun_prop
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := a)) ε hε
  refine ⟨δ,hδ,fun {b} hb hab => ?_⟩
  have hu := h hab
  simp only [Real.dist_eq] at hu ⊢
  rcases le_total a b with hle | hle
  · exact (rankCDF_modulus d ha hle).trans_lt ((le_abs_self _).trans_lt hu)
  · rw [abs_sub_comm]
    rw [abs_sub_comm] at hu
    exact (rankCDF_modulus d hb hle).trans_lt ((le_abs_self _).trans_lt hu)

/-- Enforcing order on only the first n coordinates already saves a
factor n!. Repeated coordinates cannot belong to two strict chambers. -/
private theorem chamber_bound (n r : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    let B := Set.univ.pi (fun _ : Fin (n + r) => Ioc 0 q)
    let S : Set (Fin (n + r) → ℝ) := {z | StrictMono (fun i : Fin n => z (i.castAdd r))}
    (∫ z in B, S.indicator (fun _ => (1 : ℝ)) z) ≤ q^(n + r) / n.factorial := by
  classical
  intro B S
  let E (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + r)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin r))).trans finSumFinEquiv)
  have ecast (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      E σ (i.castAdd r) = (σ i).castAdd r := by
    change E σ (finSumFinEquiv (Sum.inl i)) = _
    simp [E]
  let p (σ : Equiv.Perm (Fin n)) (x : Fin (n + r) → ℝ) := x ∘ E σ
  have ep (σ : Equiv.Perm (Fin n)) : p σ =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + r) => ℝ) (E σ).symm : _ → _) := by
    funext x i
    obtain ⟨j,rfl⟩ := (E σ).symm.surjective i
    change x (E σ ((E σ).symm j)) =
      (Equiv.piCongrLeft (fun _ : Fin (n + r) => ℝ) (E σ).symm) x ((E σ).symm j)
    rw [Equiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
  have hm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (p σ) (volume.restrict B) (volume.restrict B) := by
    have hm0 : MeasurePreserving (p σ) volume volume := by
      rw [ep]
      exact measurePreserving_piCongrLeft (fun _ : Fin (n + r) => (volume : Measure ℝ)) (E σ).symm
    have he : p σ ⁻¹' B = B := by
      ext z
      constructor
      · intro hz i hi
        obtain ⟨j,rfl⟩ := (E σ).surjective i
        exact hz j (mem_univ _)
      · intro hz i hi
        exact hz (E σ i) (mem_univ _)
    have h := hm0.restrict_preimage (s := B) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    rw [he] at h
    exact h
  let f := S.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet S := by
    simp only [S, StrictMono, ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hi : IntegrableOn (fun _ : Fin (n + r) → ℝ => (1 : ℝ)) B :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have hf : Integrable f (volume.restrict B) := hi.indicator hs
  have hle (x : Fin (n + r) → ℝ) :
      (∑ σ : Equiv.Perm (Fin n), f (p σ x)) ≤ 1 := by
    let y (i : Fin n) := x (i.castAdd r)
    have hstrict (σ : Equiv.Perm (Fin n)) (h : p σ x ∈ S) : StrictMono (y ∘ σ) := by
      simpa only [S, mem_ofPred_eq, p, Function.comp_def, ecast, y] using h
    by_cases h : ∃ σ, p σ x ∈ S
    · obtain ⟨σ,hσ⟩ := h
      rw [Finset.sum_eq_single σ]
      · simp [f,hσ]
      · intro τ _ hne
        apply Set.indicator_of_notMem
        intro hτ
        have he := Tuple.unique_monotone (hstrict τ hτ).monotone (hstrict σ hσ).monotone
        have hin : Function.Injective y := by
          intro i j hij
          obtain ⟨a,rfl⟩ := σ.surjective i
          obtain ⟨b,rfl⟩ := σ.surjective j
          exact congrArg σ ((hstrict σ hσ).injective hij)
        exact hne (Equiv.ext fun i => hin (congrFun he i))
      · simp
    · push Not at h
      simp [f,h]
  have hint (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) :
      Integrable (fun z => f (p σ z)) (volume.restrict B) :=
    (hm σ).integrable_comp_of_integrable hf
  have heq (σ : Equiv.Perm (Fin n)) :
      (∫ z in B, f (p σ z)) = ∫ z in B, f z := by
    apply (hm σ).integral_comp _ f
    rw [ep]
    exact (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + r) => ℝ) (E σ).symm).measurableEmbedding
  have h := integral_mono (integrable_finsetSum _ hint) hi hle
  rw [integral_finsetSum _ hint] at h
  simp_rw [heq] at h
  have hv : (∫ _ : Fin (n + r) → ℝ in B, (1 : ℝ)) = q^(n + r) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simpa [B, Measure.real] using (Real.volume_pi_Ioc_toReal
      (a := fun _ : Fin (n + r) => (0 : ℝ)) (b := fun _ => q) (fun _ => hq))
  rw [hv] at h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial), mul_comm]
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, f] using h

theorem rankCDF_factorial (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    |rankCDF d q| ≤ (q^(d + 1) / ((d + 1).factorial : ℝ)) * Real.exp q := by
  classical
  have he := (majorant d q).div_const ((d + 1).factorial : ℝ)
  unfold rankCDF palmBlockSeries
  rw [div_mul_eq_mul_div, ← Real.norm_eq_abs, ← he.tsum_eq]
  have hs := (signed d hq).norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun r => ?_) he.summable)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
  unfold palmCoeff
  rw [abs_div, Nat.abs_cast, div_right_comm (q^(d + 1 + r))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let B := Set.univ.pi (fun _ : Fin (d + 1 + r) => Ioc 0 q)
  let S : Set (Fin (d + 1 + r) → ℝ) := {z | StrictMono (fun i : Fin (d + 1) => z (i.castAdd r))}
  have hi : IntegrableOn (fun _ : Fin (d + 1 + r) → ℝ => (1 : ℝ)) B :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have hS : MeasurableSet S := by
    simp only [S, StrictMono, ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.indicator hS) ?_).trans (chamber_bound _ _ hq)
  apply ae_of_all
  intro z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef z).det_nonneg]
      exact reducedSineKernel_det_le_one z
    · simp
  · have hno : ¬ StrictMono (fun i : Fin (d + 1) => z (i.castAdd r)) := hz
    simp [hz,hno]

/-- info: 'RiemannResearch.Analysis.SinePalmGapBlockSieve.rankCDF_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rankCDF_factorial

/-- info: 'RiemannResearch.Analysis.SinePalmGapBlockSieve.rankCDF_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rankCDF_continuousOn

end RiemannResearch.Analysis.SinePalmGapBlockSieve
