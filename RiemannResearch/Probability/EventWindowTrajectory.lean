import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict

/-!
# Lifting consistent window laws to a common trajectory

The sample space for each window is standard Borel. The space recording
the observed configuration may be an arbitrary measurable space.
Conditional distributions sample representatives of the next window
given the preceding observation. The joint-law identity uses measurable
pushforwards throughout, with no assumption on the diagonal of the
observation space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Preorder
open scoped ProbabilityTheory

namespace RiemannResearch.Probability.EventLimit

private theorem map_observation {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel B C) [IsMarkovKernel K] {f : A → B} (hf : Measurable f) :
    (μ ⊗ₘ (K.comap f hf)).map (fun x => (f x.1,x.2)) = μ.map f ⊗ₘ K := by
  have hp : Measurable (fun x : A × C => (f x.1,x.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hp hs, Measure.compProd_apply (hs.preimage hp),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

private theorem initial_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Finset.Iic n → Ω) Ω) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => Ω) μ κ).map (fun w => w 0) = μ := by
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => Ω)
  have he : (Kernel.trajMeasure (X := fun _ => Ω) μ κ).map
      (frestrictLe (π := fun _ : ℕ => Ω) 0) = μ.map e.symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have h := congrArg (fun ν : Measure (Finset.Iic (0 : ℕ) → Ω) => ν.map e) he
  rw [Measure.map_map e.measurable (measurable_frestrictLe 0),
    Measure.map_map e.measurable e.symm.measurable,
    show e ∘ e.symm = id by funext x; exact e.apply_symm_apply x, Measure.map_id] at h
  change (Kernel.trajMeasure (X := fun _ => Ω) μ κ).map
    (fun w => w (default : Finset.Iic (0 : ℕ)).val) = μ at h
  have hz : (default : Finset.Iic (0 : ℕ)).val = 0 :=
    Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp (default : Finset.Iic (0 : ℕ)).property)
  rwa [hz] at h

/-- Adjacent projective observations on a common probability space. The
sample coordinates themselves keep their prescribed lifted marginals. -/
theorem exists_trajectory [StandardBorelSpace Ω] [Nonempty Ω]
    (P : ℕ → Measure X) (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (F : ℕ → Ω → X) (r : ℕ → X → X) (hF : ∀ n, Measurable (F n))
    (hr : ∀ n, Measurable (r n)) (hP : ∀ n, (Q n).map (F n) = P n)
    (hproj : ∀ n, (P (n + 1)).map (r n) = P n) :
    ∃ W : Measure (ℕ → Ω), IsProbabilityMeasure W ∧
      (∀ n, W.map (fun ω => ω n) = Q n) ∧
      ∀ n, W.map (fun ω => (F n (ω n), F (n + 1) (ω (n + 1)))) =
        (P (n + 1)).map (fun x => (r n x,x)) := by
  let D (n : ℕ) : Ω → X := r n ∘ F (n + 1)
  have hD (n : ℕ) : Measurable (D n) := (hr n).comp (hF (n + 1))
  let G (n : ℕ) (h : Finset.Iic n → Ω) := F n (h ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
  have hG (n : ℕ) : Measurable (G n) := (hF n).comp (measurable_pi_apply _)
  let K (n : ℕ) : Kernel X Ω := condDistrib id (D n) (Q (n + 1))
  let κ (n : ℕ) : Kernel (Finset.Iic n → Ω) Ω := (K n).comap (G n) (hG n)
  have hK (n : ℕ) : IsMarkovKernel (K n) := by unfold K; infer_instance
  have hκ (n : ℕ) : IsMarkovKernel (κ n) := by unfold κ; infer_instance
  let W := Kernel.trajMeasure (X := fun _ => Ω) (Q 0) κ
  have hW : IsProbabilityMeasure W := by unfold W; infer_instance
  have step (n : ℕ) (hn : W.map (fun ω => ω n) = Q n) :
      W.map (fun ω => (F n (ω n), ω (n + 1))) =
        (Q (n + 1)).map (fun y => (D n y,y)) := by
    let H := frestrictLe (π := fun _ : ℕ => Ω) n
    have hH : Measurable H := measurable_frestrictLe n
    have : IsProbabilityMeasure (W.map H) := Measure.isProbabilityMeasure_map hH.aemeasurable
    have ht : W.map H ⊗ₘ κ n = W.map (fun ω => (H ω,ω (n + 1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => Ω) (κ := κ) (μ₀ := Q 0) (a := n)
    have hpush : (W.map H).map (G n) = (Q (n + 1)).map (D n) := by
      rw [Measure.map_map (hG n) hH]
      change W.map (F n ∘ fun ω => ω n) = (Q (n + 1)).map (r n ∘ F (n + 1))
      rw [← Measure.map_map (hF n) (measurable_pi_apply n), hn, hP,
        ← Measure.map_map (hr n) (hF (n + 1)), hP, hproj]
    have hp : Measurable (fun x : (Finset.Iic n → Ω) × Ω => (G n x.1,x.2)) :=
      ((hG n).comp measurable_fst).prodMk measurable_snd
    calc
      _ = (W.map (fun ω => (H ω,ω (n + 1)))).map (fun x => (G n x.1,x.2)) := by
        rw [Measure.map_map hp (hH.prodMk (measurable_pi_apply (n + 1)))]
        rfl
      _ = (W.map H).map (G n) ⊗ₘ K n := by
        rw [← ht]
        exact map_observation (W.map H) (K n) (hG n)
      _ = _ := by
        rw [hpush]
        exact compProd_map_condDistrib (μ := Q (n + 1)) (X := D n)
          (show Measurable (id : Ω → Ω) from measurable_id).aemeasurable
  have hObs (n : ℕ) : Measurable (fun ω : ℕ → Ω => (F n (ω n), ω (n + 1))) :=
    ((hF n).comp (measurable_pi_apply n)).prodMk (measurable_pi_apply (n + 1))
  have hGraph (n : ℕ) : Measurable (fun y : Ω => (D n y, y)) :=
    (hD n).prodMk measurable_id
  have marg (n : ℕ) : W.map (fun ω => ω n) = Q n := by
    induction n with
    | zero => exact initial_marginal (Q 0) κ
    | succ n ih =>
      have h := congrArg (fun ν : Measure (X × Ω) => ν.map Prod.snd) (step n ih)
      rw [Measure.map_map measurable_snd
          (hObs n),
        Measure.map_map measurable_snd (hGraph n)] at h
      change W.map (fun ω => ω (n + 1)) = (Q (n + 1)).map id at h
      rwa [Measure.map_id] at h
  refine ⟨W,hW,marg,?_⟩
  intro n
  let L (x : X × Ω) := (x.1,F (n + 1) x.2)
  have hL : Measurable L := measurable_fst.prodMk ((hF (n + 1)).comp measurable_snd)
  have h := congrArg (fun ν : Measure (X × Ω) => ν.map L) (step n (marg n))
  rw [Measure.map_map hL
      (hObs n),
    Measure.map_map hL (hGraph n)] at h
  have hg : Measurable (fun x : X => (r n x, x)) := (hr n).prodMk measurable_id
  rw [← hP (n + 1), Measure.map_map hg (hF (n + 1))]
  exact h

end RiemannResearch.Probability.EventLimit
