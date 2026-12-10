import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.ProductBrownianPassageRows
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.IdentDistrib

/-!
# Coupling the native Haar rewards to certified Brownian rows

The scalar input is the finite specialization of Komlós, Major and Tusnády,
Theorem 1 (1976), https://www.renyi.hu/~major/articles/KMT2.pdf. Take a
product of the scalar couplings and disintegrate its reward matrix given its
normal matrix. Evaluating this kernel at the increments of `BrownianRowsLaw`
preserves the full Brownian experiment and the joint reward/normal grid law.
The reward marginal is the pushforward of the native finite prime torus.
The occurrence experiment at a zeta zero has a separate arithmetic comparison.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells BrownianFiniteCrossing FiniteRowProductLaws

/-- Extend a prescribed realization of the first marginal by the conditional
law of the second. Only the resampled coordinate needs a standard Borel space. -/
private theorem lift_grid_law {Ω Ξ A E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSpace E] [Nonempty E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {G : Ω → A} {X : Ω → E} {B : Ξ → A}
    (hG : AEMeasurable G P) (hX : AEMeasurable X P) (hB : AEMeasurable B ν)
    (hgrid : ν.map B = P.map G) :
    ∃ Q : Measure (Ξ × E), IsProbabilityMeasure Q ∧ MeasurePreserving Prod.fst Q ν ∧
      IdentDistrib (fun ω => (G ω, X ω)) (fun z : Ξ × E => (B z.1, z.2)) P Q := by
  let κ := condDistrib X G P
  let f := hB.mk B
  have hf : Measurable f := hB.measurable_mk
  let Q := ν ⊗ₘ κ.comap f hf
  have hfst : MeasurePreserving Prod.fst Q ν := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hfun : Measurable (fun z : Ξ × E => (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have hmap : Q.map (fun z : Ξ × E => (f z.1, z.2)) = (ν.map f) ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply hfun hs, Measure.compProd_apply (hfun hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    rfl
  have hfg : ν.map f = P.map G := (Measure.map_congr hB.ae_eq_mk.symm).trans hgrid
  rw [hfg, compProd_map_condDistrib hX] at hmap
  have hae : (fun z : Ξ × E => (B z.1, z.2)) =ᵐ[Q] (fun z => (f z.1, z.2)) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hB.ae_eq_mk] with z hz using Prod.ext hz rfl
  exact ⟨Q, inferInstance, hfst, hG.prodMk hX, hfun.aemeasurable.congr hae.symm,
    hmap.symm.trans (Measure.map_congr hae.symm)⟩

/-- Pull back whole-row independence. Coordinatewise a.e. measurability
suffices even for the uncountable time index of the path product. -/
private theorem independent_pullback {Ω Ξ I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {π : Ω → Ξ} (hπ : MeasurePreserving π μ ν)
    {b : I → Ξ → J → ℝ} (hm : ∀ i t, AEMeasurable (fun z => b i z t) ν)
    (hi : iIndepFun b ν) : iIndepFun (fun i => b i ∘ π) μ := by
  have hn (i : I) : NullMeasurable (b i) ν := by
    change @Measurable (NullMeasurableSpace Ξ ν) (J → ℝ) _ _ (b i)
    exact measurable_pi_lambda _ fun t => (hm i t).nullMeasurable.measurable'
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hs
  have hpre (i) (hiS : i ∈ S) := hn i (hs i hiS)
  have hint : NullMeasurableSet (⋂ i ∈ S, b i ⁻¹' sets i) ν :=
    NullMeasurableSet.biInter S.countable_toSet hpre
  simp only [Set.preimage_comp]
  rw [← Set.preimage_iInter₂, hπ.measure_preimage hint,
    hi.measure_inter_preimage_eq_mul S hs]
  exact Finset.prod_congr rfl fun i hiS => (hπ.measure_preimage (hpre i hiS)).symm

/-- On a product sample, keep both matrices of the scalar KMT pair together. -/
def ScalarKMTRow.copiedGridPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {C D rate : ℝ} (s : ScalarKMTRow μ m C D rate) {n : ℕ} (ω : Fin n → Ω) :
    ScalarMesh n m × ScalarMesh n m :=
  (fun c => s.normal c.2 (ω c.1), fun c => s.reward c.2 (ω c.1))

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]

/-- Independent copies of the scalar KMT pair, joined to the prescribed
Brownian paths along their common Gaussian mesh. The same-space certificate
has exactly the scalar constants. Its Brownian field has the specified law. -/
theorem productRowKMTAtMesh {n : ℕ} (hn : 0 < n)
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {C D rate : ℝ} {law : ProbabilityMeasure C(K, ℝ)}
    (s : ScalarKMTRow μ (n^3) C D rate) (b : BrownianRowsLaw K ν n law) :
    ∃ Q : Measure (Ξ × ScalarMesh n (n^3)), IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q ν ∧
      IdentDistrib s.copiedGridPair (fun z : Ξ × ScalarMesh n (n^3) =>
        (fun c => normalizedCell (fun w => b.v w c.1) c.2 z.1, z.2))
        (Measure.pi (fun _ : Fin n => μ)) Q ∧
      ∃ t : KMTAtMesh Q K n law C D rate,
        (∀ c z, t.reward c z = z.2 c) ∧ ∀ z, t.motion z = centerRows (b.v z.1) := by
  let m := n^3
  have hm : 0 < m := pow_pos hn _
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  let P := Measure.pi (fun _ : Fin n => μ)
  let X := fun (ω : Fin n → Ω) (c : Fin n × Fin (3*m)) => s.reward c.2 (ω c.1)
  let G := fun (ω : Fin n → Ω) (c : Fin n × Fin (3*m)) => s.normal c.2 (ω c.1)
  let B := fun z (c : Fin n × Fin (3*m)) => normalizedCell (fun w => b.v w c.1) c.2 z
  have heval (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  have hX : AEMeasurable X P := aemeasurable_pi_lambda _ fun c =>
    (s.rewardMeas c.2).comp_quasiMeasurePreserving (heval c.1).quasiMeasurePreserving
  have hG : AEMeasurable G P := aemeasurable_pi_lambda _ fun c =>
    (s.normalMeas c.2).comp_quasiMeasurePreserving (heval c.1).quasiMeasurePreserving
  have hXL : P.map X = Measure.pi (fun _ : Fin n × Fin (3*m) => rewardLaw) :=
    independent_copies_matrix_law μ rewardLaw s.reward s.rewardMeas s.rewardIndep s.rewardMarginal
  have hGL : P.map G = Measure.pi (fun _ : Fin n × Fin (3*m) => gaussianReal 0 1) :=
    independent_copies_matrix_law μ _ s.normal s.normalMeas s.normalIndep s.normalMarginal
  have hBL : ν.map B = P.map G :=
    (normalizedCell_matrix_law hm b.v b.standard b.independent).trans hGL.symm
  have hB : AEMeasurable B ν := aemeasurable_of_map_neZero (by rw [hBL, hGL]; infer_instance)
  obtain ⟨Q, hQ, hπ, hjoint⟩ := lift_grid_law hG hX hB hBL
  let := hQ
  let Z := Ξ × ScalarMesh n m
  have hR : HasLaw (Prod.snd : Z → ScalarMesh n m) (Measure.pi (fun _ => rewardLaw)) Q :=
    (hjoint.comp measurable_snd).hasLaw ⟨hX, hXL⟩
  have hcell (c : Fin n × Fin (3*m)) := (measurePreserving_eval (fun _ : Fin n × Fin (3*m) => rewardLaw) c).comp_hasLaw hR
  let motion := fun z : Z => centerRows (b.v z.1)
  let path := fun (i : Fin n) (w : Ξ) (t : ℝ≥0) => b.v w i ((t:ℝ)-1) - b.v w i (-1)
  have hpath (i : Fin n) (t : ℝ≥0) : AEMeasurable (fun w => path i w t) ν :=
    (b.standard i).toIsPreBrownianReal.aemeasurable t
  have he (z : Z) (i : Fin n) (t : ℝ≥0) :
      motion z i ((t:ℝ)-1) - motion z i (-1) = path i z.1 t := by simp [motion, centerRows, path]
  have hf (z : Z) : RowCoupling.field K (motion z) = RowCoupling.field K (b.v z.1) := field_centerRows _ _
  let E := fun (i : Fin n) (p : ScalarMesh n m × ScalarMesh n m) =>
    maxPartial (fun j (u : ScalarMesh n m × ScalarMesh n m) => u.2 (i,j))
      (fun j (u : ScalarMesh n m × ScalarMesh n m) => u.1 (i,j)) p
  have hE (i : Fin n) : AEMeasurable (E i) (P.map fun ω => (G ω,X ω)) :=
    maxPartial_measurable _ _ (fun j => ((measurable_pi_apply (i,j)).comp measurable_snd).aemeasurable)
      (fun j => ((measurable_pi_apply (i,j)).comp measurable_fst).aemeasurable)
  let e := fun (i : Fin n) (z : Z) => E i (B z.1,z.2) / Real.sqrt m
  refine ⟨Q, hQ, hπ, hjoint, {
    reward := fun c z => z.2 c
    rewardMeas := fun c => (hcell c).aemeasurable
    rewardIndep := ?_
    cellLaw := fun c => (hcell c).map_eq
    motion := motion
    brownian := ?_
    independent := ?_
    motionMeas := ?_
    motionLaw := ?_
    error := e
    errorMeas := ?_
    nonneg := ?_
    bound := ?_
    tail := ?_ }, fun _ _ => rfl, fun _ => rfl⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map fun c => (hcell c).aemeasurable).2
    calc
      _ = Q.map (Prod.snd : Z → ScalarMesh n m) :=
        Measure.map_congr (ae_of_all _ fun _ => funext fun _ => rfl)
      _ = _ := by simpa only [fun c => (hcell c).map_eq] using hR.map_eq
  · intro i
    simp only [he]
    exact { hasLaw := fun I => ((b.standard i).hasLaw I).fun_comp hπ.hasLaw,
            cont := hπ.quasiMeasurePreserving.ae (b.standard i).cont }
  · simp only [he]
    exact independent_pullback hπ hpath b.independent
  · simp only [hf]
    exact b.fieldMeas.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving
  · simp only [hf]
    exact ((show HasLaw (fun w => RowCoupling.field K (b.v w)) (law : Measure C(K, ℝ)) ν from
      ⟨b.fieldMeas,b.fieldLaw⟩).fun_comp hπ.hasLaw).map_eq.symm
  · exact fun i => ((hjoint.comp_of_aemeasurable (hE i)).aemeasurable_snd).div_const _
  · intro i
    exact ae_of_all _ fun z => div_nonneg ((abs_nonneg _).trans
      (prefix_le_maxPartial _ _ (B z.1,z.2) (Nat.zero_le (3*m)))) hs.le
  · apply ae_of_all
    intro z i k hk
    have hp := prefix_le_maxPartial (fun j (p : ScalarMesh n m × ScalarMesh n m) => p.2 (i,j))
      (fun j (p : ScalarMesh n m × ScalarMesh n m) => p.1 (i,j)) (B z.1,z.2) hk
    change |scalarWalk z.2 i (meshTime m k) - (b.v z.1 i (meshTime m k) - b.v z.1 i (-1))| ≤ _
    rw [row_at_mesh hm _ _ hk]
    have hprefix := normalizedCell_prefix (m:=m) (fun w => b.v w i) z.1 hk
    have hz : «prefix» (fun j => B z.1 (i,j)) k / Real.sqrt m =
        b.v z.1 i (meshTime m k) - b.v z.1 i (-1) := by
      rw [show «prefix» (fun j => B z.1 (i,j)) k = _ from hprefix]
      simp [meshTime, hs.ne']
    rw [← hz, ← sub_div, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hp hs.le
  · intro i t ht
    let u := C * Real.log (3 * (m:ℝ)) + t
    have huv := (hjoint.comp_of_aemeasurable (hE i)).measure_mem_eq (measurableSet_Ioi (a:=u))
    have hrow := maxPartial_measurable s.reward s.normal s.rewardMeas s.normalMeas
    have hcoord := (heval i).measure_preimage (hrow.nullMeasurable (measurableSet_Ioi (a:=u)))
    change Q.real {z | u < Real.sqrt m * (E i (B z.1,z.2) / Real.sqrt m)} ≤ _
    have hcancel (v : ℝ) : Real.sqrt m * (v / Real.sqrt m) = v := by field_simp [hs.ne']
    simp only [hcancel]
    calc
      _ = P.real {ω | u < maxPartial s.reward s.normal (ω i)} := congrArg ENNReal.toReal huv.symm
      _ = μ.real {w | u < maxPartial s.reward s.normal w} := congrArg ENNReal.toReal hcoord
      _ ≤ _ := s.tail t ht

section ProductProvider
variable [BorelSpace C(K, ℝ)]
local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- A single scalar KMT source and a single Brownian path law supply the
same constants for every positive cubic mesh, with its canonical field law. -/
theorem nativeProductKMTProvider {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hKMT : KMTTheoremOneAt μ rewardLaw)
    (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t:ℝ)-1)-w (-1)) W) :
    ∃ C D rate : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < rate ∧ ∀ n : ℕ, 0 < n →
      ∃ Q : Measure (RowCoupling.Rows n × ScalarMesh n (n^3)), IsProbabilityMeasure Q ∧
        MeasurePreserving Prod.fst Q (Measure.pi (fun _ : Fin n => W)) ∧
        Nonempty (KMTAtMesh Q K n (productPassageLaw K W n) C D rate) := by
  obtain ⟨C,D,rate,hC,hD,hr,⟨s⟩⟩ := hKMT kmtMomentConditions_rewardLaw
  refine ⟨C,D,rate,hC,hD,hr,?_⟩
  intro n hn
  obtain ⟨Q,hQ,hπ,_,t,_,_⟩ :=
    productRowKMTAtMesh K hn (s.toScalarRow (pow_pos hn 3)) (productBrownianRowsLaw K W hW n)
  exact ⟨Q,hQ,hπ,⟨t⟩⟩

end ProductProvider

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
