import RiemannResearch.Analysis.DyadicBinSmoothing
import RiemannResearch.Analysis.DyadicAngularCoupling

/-!
# Relabelling the angular coordinates in dyadic zero transport

The Gaussian ordinate estimate uses `Fin d`. The primal transport law uses
the subtype of `Finset.range d`. Coordinate relabelling preserves normalized
Haar, translated kernel densities, both marginals of a plan and geodesic cost.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators ENNReal
namespace RiemannResearch.Analysis.DyadicBinSmoothing
open PrimeTorusHaar DyadicZeroWasserstein ActualZeroOrdinate ActualDyadicJointLaws

variable {ι κ : Type*}

/-- The measurable equivalence induced by a permutation of coordinate labels. -/
def torusEquiv (e : ι ≃ κ) : Torus ι ≃ᵐ Torus κ :=
  MeasurableEquiv.piCongrLeft (fun _ : κ => AddCircle (1 : ℝ)) e

@[simp] theorem torusEquiv_apply_index (e : ι ≃ κ) (x : Torus ι) (i : ι) :
    torusEquiv e x (e i) = x i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => AddCircle (1 : ℝ)) e x i

theorem continuous_torusEquiv (e : ι ≃ κ) : Continuous (torusEquiv e) := by
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  simpa only [torusEquiv_apply_index] using (continuous_apply i : Continuous fun x : Torus ι => x i)

def torusContinuousMap (e : ι ≃ κ) : C(Torus ι, Torus κ) :=
  ⟨torusEquiv e, continuous_torusEquiv e⟩

@[simp] theorem torusContinuousMap_apply (e : ι ≃ κ) (x : Torus ι) :
    torusContinuousMap e x = torusEquiv e x := rfl

theorem torusEquiv_sub (e : ι ≃ κ) (x y : Torus ι) :
    torusEquiv e (x - y) = torusEquiv e x - torusEquiv e y := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [torusEquiv_apply_index, Pi.sub_apply]

theorem torusEquiv_scaleAngle (e : ι ≃ κ) (a : κ → ℝ) (γ : ℝ) :
    torusEquiv e (scaleAngle (a ∘ e) γ) = scaleAngle a γ := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [torusEquiv_apply_index]
  rfl

/-- The globally normalized mixture of translated kernels commutes with
coordinate relabelling, occurrence by occurrence. -/
theorem binDensity_torusEquiv (e : ι ≃ κ) (U l r : ℝ) (a : κ → ℝ)
    (K : C(Torus κ, ℂ)) (x : Torus ι) :
    binDensity U l r (a ∘ e) (K.comp (torusContinuousMap e)) x =
      binDensity U l r a K (torusEquiv e x) := by
  simp only [binDensity, ContinuousMap.comp_apply, torusContinuousMap_apply,
    torusEquiv_sub, torusEquiv_scaleAngle]

theorem conditionalDensity_torusEquiv (e : ι ≃ κ) (U l r : ℝ) (a : κ → ℝ)
    (K : C(Torus κ, ℂ)) (x : Torus ι) :
    conditionalDensity U l r (a ∘ e) (K.comp (torusContinuousMap e)) x =
      conditionalDensity U l r a K (torusEquiv e x) := by
  simp only [conditionalDensity, ContinuousMap.comp_apply, torusContinuousMap_apply,
    torusEquiv_sub, torusEquiv_scaleAngle]

/-- Relabel both coordinates of a joint law; either marginal may be retained
unchanged by taking its map to be the identity. -/
theorem reindex_joint_marginals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : ι ≃ κ) (π : Measure (X × Torus ι)) (f : X → Y) (hf : Measurable f) :
    (π.map (Prod.map f (torusEquiv e))).map Prod.fst = (π.map Prod.fst).map f ∧
      (π.map (Prod.map f (torusEquiv e))).map Prod.snd = (π.map Prod.snd).map (torusEquiv e) := by
  have h : Measurable (Prod.map f (torusEquiv e)) := hf.prodMap (torusEquiv e).measurable
  constructor
  · rw [Measure.map_map measurable_fst h, Measure.map_map hf measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd h, Measure.map_map (torusEquiv e).measurable measurable_snd]
    rfl

variable [Fintype ι] [Fintype κ]

theorem torusEquiv_measurePreserving (e : ι ≃ κ) :
    MeasurePreserving (torusEquiv e) (haar ι) (haar κ) :=
  measurePreserving_piCongrLeft (fun _ : κ => AddCircle.haarAddCircle (T := 1)) e

/-- A bin's angular density relative to Haar pushes forward exactly. -/
theorem torusEquiv_withDensity (e : ι ≃ κ) (f : Torus κ → ℝ≥0∞) :
    ((haar ι).withDensity (f ∘ torusEquiv e)).map (torusEquiv e) = (haar κ).withDensity f := by
  ext s hs
  rw [Measure.map_apply (torusEquiv e).measurable hs,
    withDensity_apply _ ((torusEquiv e).measurable hs), withDensity_apply _ hs]
  exact (torusEquiv_measurePreserving e).setLIntegral_comp_preimage_emb
    (torusEquiv e).measurableEmbedding f s

theorem angularCost_torusEquiv (e : ι ≃ κ) (p : Torus ι × Torus ι) :
    DyadicAngularCoupling.angularCost (Prod.map (torusEquiv e) (torusEquiv e) p) =
      DyadicAngularCoupling.angularCost p := by
  simpa only [DyadicAngularCoupling.angularCost, Prod.map_fst, Prod.map_snd,
    torusEquiv_apply_index] using
    (e.sum_comp (fun j => dist (torusEquiv e p.1 j) (torusEquiv e p.2 j))).symm

/-- The canonical equivalence from a finite index to a range subtype. -/
def rangeIndex (d : ℕ) : Fin d ≃ ↥(Finset.range d) :=
  { toFun := fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩
    invFun := fun j => ⟨j.val, Finset.mem_range.mp j.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Transport the finite Fourier support from any indexing of the angular
coordinates to the `Fin d` indexing of the raw ordinate estimates. -/
theorem equiv_summed_deviation_le_grid {ι : Type*} [Fintype ι] {d n B : ℕ}
    (e : Fin d ≃ ι) {U : ℝ} (hU : 0 < U) (l r : Fin B → ℝ)
    (hl : ∀ b, l b ∈ Icc (0 : ℝ) 1) (hr : ∀ b, r b ∈ Icc (0 : ℝ) 1)
    (hlr : ∀ b, l b ≤ r b) (a : ι → ℝ) (s : Finset (ι → ℤ))
    (hs : ∀ k ∈ s, (fun j : Fin d => k (e j)) ∈ cubeModes d n)
    (c : (ι → ℤ) → ℂ) (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) :
    (∑ b, ∫ x : Torus ι, ‖binDensity U (l b) (r b) a (packet s c) x -
      (binWeight U (l b) (r b) : ℂ)‖ ∂haar ι) ≤
      (∑ b, ∑ h ∈ frequencyGrid d n, ‖ordinateSum (U*(1+r b)) (∑ j, h j * a (e j)) -
        ordinateSum (U*(1+l b)) (∑ j, h j * a (e j))‖) / mass U := by
  classical
  let reindex := fun (k : ι → ℤ) (j : Fin d) => k (e j)
  let a' := fun j : Fin d => a (e j)
  have hi : Function.Injective reindex := by
    intro k k' eqn
    funext i
    have h := congrFun eqn (e.symm i)
    simpa only [reindex,e.apply_symm_apply] using h
  have hz : s.image reindex ⊆ cubeModes d n := by
    simpa only [Finset.image_subset_iff] using hs
  have hfr (k : ι → ℤ) : radianFrequency a' (reindex k) = radianFrequency a k := by
    exact e.sum_comp (fun i => (2 * Real.pi * (k i : ℝ)) * a i)
  have hm : 0 ≤ mass U := by unfold mass; positivity
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro b _
  apply (integral_binDensity_deviation_le hU (hl b) (hr b) (hlr b) a s c hc).trans
  apply div_le_div_of_nonneg_right _ hm
  calc
    _ = ∑ k ∈ s.image reindex, ‖ordinateSum (U*(1+r b)) (radianFrequency a' k) -
        ordinateSum (U*(1+l b)) (radianFrequency a' k)‖ := by
          rw [Finset.sum_image (fun _ _ _ _ he => hi he)]
          simp only [hfr]
    _ ≤ _ := endpoint_budget_le_grid _ _ a' (s.image reindex) hz

/-- The full arithmetic Fourier estimate holds in the range-subtype torus
used by the primal transport theorem. -/
theorem ae_range_summed_deviation_le (d : ℕ) :
    ∀ᵐ a : (↥(Finset.range d) → ℝ) ∂volume, ∀ᶠ U : ℝ in atTop, ∃ n : ℕ,
      (256 : ℝ) ^ n ≤ U ∧ U < (256 : ℝ) ^ (n + 1) ∧
      ∀ (l r : Fin ((n + 1) ^ 2) → ℝ),
        (∀ j, l j ∈ Icc (0 : ℝ) 1) → (∀ j, r j ∈ Icc (0 : ℝ) 1) →
        (∀ j, l j ≤ r j) → ∀ (s : Finset (↥(Finset.range d) → ℤ)),
        (∀ k ∈ s, (fun j => k (rangeIndex d j)) ∈ cubeModes d n) →
        ∀ (c : (↥(Finset.range d) → ℤ) → ℂ), (∀ k ∈ s, ‖c k‖ ≤ 1) →
        (∑ j, ∫ x : Torus (↥(Finset.range d)), ‖binDensity U (l j) (r j) a (packet s c) x -
          (binWeight U (l j) (r j) : ℂ)‖ ∂haar (↥(Finset.range d))) ≤
            (Real.log 256) ^ 2 / (Real.log U) ^ 2 := by
  filter_upwards [ae_range_scales_of_fin d (ae_all_real_normalized_bin_modes d)] with a ha
  filter_upwards [ha, eventually_gt_atTop (0 : ℝ)] with U h hU
  obtain ⟨n, hn, hnext, hraw⟩ := h
  refine ⟨n, hn, hnext, ?_⟩
  intro l r hl hr hlr s hs c hc
  have hendpoint (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : U * (1 + v) ∈ Icc U (2 * U) := by
    constructor <;> nlinarith [mul_nonneg hU.le hv.1, mul_nonneg hU.le (sub_nonneg.mpr hv.2)]
  exact (equiv_summed_deviation_le_grid (rangeIndex d) hU l r hl hr hlr a s hs c hc).trans
    (hraw (fun j => U * (1 + l j)) (fun j => U * (1 + r j))
      (fun j => hendpoint _ (hl j)) (fun j => hendpoint _ (hr j)))

end RiemannResearch.Analysis.DyadicBinSmoothing
