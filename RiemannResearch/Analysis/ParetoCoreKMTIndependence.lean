import RiemannResearch.Analysis.ParetoCoreBrownianGridTransfer
import RiemannResearch.Analysis.ParetoCoreMarkedPassage
import RiemannResearch.Analysis.ProductBrownianPassageRows
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite arithmetic sampling and the joint compact Airy transfer

Each finite arithmetic experiment uses one zeta occurrence in every cell.
The exact Haar product used by KMT is a comparison law. A finite occurrence
experiment cannot have even one full Haar reward marginal. The three native
fields can converge jointly to the diagonal sheet using their existing
arithmetic discrepancy bounds. The scalar/field product and a joint limit
with the horizontal mark have additional joint-law obligations.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open SharedArray SharedArray.SparseCells ActualZeroOrdinate Cells

/-- The continuous Haar cosine law gives positive mass outside every finite
set. Connectedness and the checked first two moments suffice. -/
private theorem haarReward_outside_finite (F : Finset ℝ) : 0 < rewardLaw (F : Set ℝ)ᶜ := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  have hopen := F.finite_toSet.isClosed.isOpen_compl
  rw [rewardLaw, Measure.map_apply haarReward.continuous.measurable hopen.measurableSet]
  apply (hopen.preimage haarReward.continuous).measure_pos (AddCircle.haarAddCircle (T:=1))
  by_contra h
  have hmem (z) : haarReward z ∈ F := by
    by_contra hz
    exact h ⟨z,hz⟩
  let f := fun z => (⟨haarReward z,hmem z⟩ : F)
  have hf : Continuous f := haarReward.continuous.subtype_mk _
  have hsub := (isPreconnected_range hf).subsingleton
  have hconst (z) : haarReward z = haarReward 0 :=
    congrArg Subtype.val (hsub (mem_range_self z) (mem_range_self 0))
  have hmean : (∫ z, haarReward z ∂AddCircle.haarAddCircle (T:=1)) = haarReward 0 := by
    calc
      _ = ∫ _z : AddCircle (1 : ℝ), haarReward 0 ∂AddCircle.haarAddCircle (T:=1) :=
        integral_congr_ae (ae_of_all _ hconst)
      _ = _ := by simp
  have h0 : haarReward 0 = 0 := hmean.symm.trans haarReward_mean
  have hz (z) : haarReward z = 0 := (hconst z).trans h0
  have bad := haarReward_secondMoment
  simp [hz] at bad

/-- At every populated finite height a single real occurrence statistic already
distinguishes finite sampling from the continuous native Haar reward law. -/
theorem occurrence_reward_ne_haarLaw (T : ℝ) (hN : 0 < Ncount 0 T) (f : ℂ → ℝ) :
    (sampleLaw T f : Measure ℝ) ≠ rewardLaw := by
  classical
  let F := Finset.univ.image (fun c : Copies T => f c.1.1)
  have hf (c : Copies T) : f c.1.1 ∈ F := Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have h := sampleLaw_event T hN f (F : Set ℝ)ᶜ F.finite_toSet.measurableSet.compl
  have hzero : (sampleLaw T f : Measure ℝ).real (F : Set ℝ)ᶜ = 0 := by
    simpa [Set.indicator, hf] using h
  intro he
  rw [he] at hzero
  exact (ENNReal.toReal_pos (haarReward_outside_finite F).ne' (measure_ne_top _ _)).ne' hzero

/-- The recovered arithmetic reward matrix has a different law from the iid
comparison on every nonempty mesh, for either native row order. -/
theorem coreRewardArray_ne_product (θ : ℕ → ℝ) {n m : ℕ}
    (c : Fin n × Fin (3 * m)) (o : RowOrder) (T : ℝ) (hN : 0 < Ncount 0 T) :
    (sampleLaw T (fun ρ (d : Fin n × Fin (3 * m)) =>
      coreStep θ m (o.index d.1) d.2 ρ.im) : Measure (ScalarMesh n m)) ≠
        Measure.pi (fun _ => rewardLaw) := by
  let A := fun (ρ : ℂ) (d : Fin n × Fin (3 * m)) => coreStep θ m (o.index d.1) d.2 ρ.im
  intro he
  apply occurrence_reward_ne_haarLaw T hN (Function.eval c ∘ A)
  have h := congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
    (sampleLaw_map T A (Function.eval c) (measurable_pi_apply c))
  change (sampleLaw T A : Measure (ScalarMesh n m)).map (Function.eval c) = _ at h
  rw [he, (measurePreserving_eval (fun _ : Fin n × Fin (3 * m) => rewardLaw) c).map_eq] at h
  exact h.symm

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- The three fields at the same arithmetic occurrence converge jointly to
one diagonal compact field. A scalar KMT source, a single Brownian path law
and the weak limit of its product-row passage fields are the analytic inputs. -/
theorem coreThree_tendsto_of_product_brownian (θ : ℝ → ℕ → ℝ) (hθ : ∀ T j, 0 < θ T j)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t : ℝ) - 1) - w (-1)) W)
    (sheet : ProbabilityMeasure C(K, ℝ))
    (hlimit : Tendsto (productPassageLaw K W) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (coreThree K (θ T) .decreasing T)) atTop
      (𝓝 (sheet.map (f:=diagonal) (continuous_id.prodMk
        (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  simp_rw [coreThreeLaw_eq K _ (hθ _)]
  apply three_tendsto_diagonal
  have h := coreFieldLaw_tendsto_of_scalar_kmt K θ hθ (productPassageLaw K W) sheet μ hKMT
    (fun n => Measure.pi (fun _ : Fin n => W))
    (Eventually.of_forall (fun n => ⟨productBrownianRowsLaw K W hW n⟩)) hlimit
  simpa only [coreJointLaw_eq K _ (hθ _)] using h

/-- For a mark and a field read from one occurrence, their marginal limits
leave exactly the mixed-test discrepancy. This applies to the horizontal
mark (including a height-dependent scaling) and any recovered observation. -/
theorem occurrence_product_iff_mixed_tests
    (mark : ℝ → ℂ → ℝ) (field : ℝ → ℂ → C(K, ℝ))
    (markLimit : ProbabilityMeasure ℝ) (sheet : ProbabilityMeasure C(K, ℝ))
    (hmark : Tendsto (fun T => sampleLaw T (mark T)) atTop (𝓝 markLimit))
    (hfield : Tendsto (fun T => sampleLaw T (field T)) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (fun ρ => (mark T ρ, field T ρ))) atTop
      (𝓝 (markLimit.prod sheet)) ↔
    ∀ f : ℝ × C(K, ℝ) → ℝ, (∃ M, ∀ x y, dist (f x) (f y) ≤ M) →
      (∃ L, LipschitzWith L f) →
      Tendsto (fun T => (∫ z, f z ∂(sampleLaw T (fun ρ => (mark T ρ, field T ρ)))) -
        ∫ z, f z ∂((sampleLaw T (mark T)).prod (sampleLaw T (field T)))) atTop (𝓝 0) := by
  have hp : Tendsto (fun T => (sampleLaw T (mark T)).prod (sampleLaw T (field T))) atTop
      (𝓝 (markLimit.prod sheet)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hmark.prodMk_nhds hfield)
  constructor
  · intro hj f hb hL
    have h₁ := tendsto_iff_forall_lipschitz_integral_tendsto.mp hj f hb hL
    have h₂ := tendsto_iff_forall_lipschitz_integral_tendsto.mp hp f hb hL
    simpa only [sub_self] using h₁.sub h₂
  · intro hm
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f hb hL
    have h₂ := tendsto_iff_forall_lipschitz_integral_tendsto.mp hp f hb hL
    simpa only [sub_add_cancel, zero_add] using (hm f hb hL).add h₂

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
