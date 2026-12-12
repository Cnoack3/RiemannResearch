import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.PassageGridLawComparison
import RiemannResearch.Analysis.PhysicalWienerPassageRows

/-!
# Distribution function comparison through a Gaussian mesh

The scalar tail in Komlós, Major and Tusnády (1976), Theorem 1, is a hypothesis.
A union bound for the actual product coupling and the Brownian bridge bound
give a horizontal error and an exceptional probability separately. No
independence between the two coupling spaces is needed. See the supplement
`PrimePhaseTracyWidomProof.tex`, “Quantitative proof via independent rows”.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

/-- Compare all real thresholds with horizontal displacement `d` and vertical error `e`. -/
def CDFBand (F G : ℝ → ℝ) (d e : ℝ) : Prop :=
  ∀ x, G (x - d) - e ≤ F x ∧ F x ≤ G (x + d) + e

theorem CDFBand.trans {F G H : ℝ → ℝ} {d e a b : ℝ}
    (h : CDFBand F G d e) (g : CDFBand G H a b) :
    CDFBand F H (d + a) (e + b) := by
  intro x
  rw [← sub_sub x d a, ← add_assoc x d a]
  constructor <;> linarith only [(h x).1, (h x).2, (g (x - d)).1, (g (x + d)).2]

theorem CDFBand.error {F G H : ℝ → ℝ} {d e L r : ℝ}
    (h : CDFBand F G d e) (hd : 0 ≤ d)
    (hG : ∀ x, |G x - H x| ≤ r) (hl : ∀ x y, |H x - H y| ≤ L * |x - y|) (x : ℝ) :
    |F x - H x| ≤ e + r + L * d := by
  have lo := hl (x - d) x
  have hi := hl (x + d) x
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd] at lo
  rw [add_sub_cancel_left, abs_of_nonneg hd] at hi
  rw [abs_le]
  constructor <;> linarith only [(h x).1, (h x).2, (abs_le.mp lo).1, (abs_le.mp hi).2,
    (abs_le.mp (hG (x - d))).1, (abs_le.mp (hG (x + d))).2]

namespace SparseCells
open Cells BrownianFiniteCrossing FiniteRowProductLaws PrimeOrbitCosine PrimeTorusHaar
open RowCoupling (Rows)

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)]

private theorem event_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (x y : Ω → ℝ) (E : Set Ω) {d e : ℝ}
    (he : μ.real E ≤ e) (h : ∀ᵐ ω ∂μ, ω ∉ E → |x ω - y ω| ≤ d) (a : ℝ) :
    μ.real {ω | x ω ≤ a} ≤ μ.real {ω | y ω ≤ a + d} + e := by
  have hincl : μ {ω | x ω ≤ a} ≤ μ ({ω | y ω ≤ a + d} ∪ E) := by
    apply measure_mono_ae
    filter_upwards [h] with ω hw hx
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    · left
      change x ω ≤ a at hx
      change y ω ≤ a + d
      linarith [(abs_le.mp (hw hE)).1]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hincl).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl he))

omit [SecondCountableTopology C(K, ℝ)] in
/-- No measurability of an arbitrary error envelope is needed to bound
the exceptional set by its outer probability. -/
private theorem row_band {n m : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w v : Ω → Rows n)
    (hw : AEMeasurable (fun ω => RowCoupling.field K (w ω)) μ)
    (hv : AEMeasurable (fun ω => RowCoupling.field K (v ω)) μ)
    {P Q : ProbabilityMeasure C(K, ℝ)}
    (hP : μ.map (fun ω => RowCoupling.field K (w ω)) = (P : Measure _))
    (hQ : μ.map (fun ω => RowCoupling.field K (v ω)) = (Q : Measure _))
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    (bad : Fin n → Set Ω) {A p : ℝ} (hp : ∀ i, μ.real (bad i) ≤ p)
    (herr : ∀ᵐ ω ∂μ, ∀ i, ω ∉ bad i → ∀ t, t ∈ Icc (-1 : ℝ) 2 →
      |w ω i t - v ω i t| ≤ A * Real.log (2 + (m : ℝ)) / Real.sqrt m)
    (k : K) :
    CDFBand (fieldCDF K k P) (fieldCDF K k Q) (2 * A * brownianError n m) (n * p) := by
  let E := ⋃ i, bad i
  have he : μ.real E ≤ n * p := by
    refine (measureReal_iUnion_fintype_le bad).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans_eq (by simp)
  let x := fun ω => RowCoupling.field K (w ω) k
  let y := fun ω => RowCoupling.field K (v ω) k
  let d := 2 * A * brownianError n m
  have hd : ∀ᵐ ω ∂μ, ω ∉ E → |x ω - y ω| ≤ d := by
    filter_upwards [herr] with ω h hE
    let e := fun _ : Fin n => A * Real.log (2 + (m : ℝ)) / Real.sqrt m
    have hc := RowCoupling.pair_dist_le K hn (w ω) (v ω) e hclock
      (fun i => h i (fun hi => hE (mem_iUnion.mpr ⟨i, hi⟩)))
    have hb := RowCoupling.kmt_row_budget (m := m) hn (C := A) 1 e (fun _ => le_rfl)
    simp only [NNReal.coe_one, one_mul, mul_one] at hb
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := RowCoupling.field K (w ω))
      (g := RowCoupling.field K (v ω)) k).trans ((le_max_right _ _).trans (hc.trans hb))
  have ht (a : ℝ) : MeasurableSet {g : C(K, ℝ) | g k ≤ a} :=
    measurableSet_le (continuous_eval_const _).measurable measurable_const
  have h1 (a : ℝ) : fieldCDF K k P a = μ.real {ω | x ω ≤ a} := by
    rw [fieldCDF, ← hP, Measure.real, Measure.map_apply_of_aemeasurable hw (ht a)]
    rfl
  have h2 (a : ℝ) : fieldCDF K k Q a = μ.real {ω | y ω ≤ a} := by
    rw [fieldCDF, ← hQ, Measure.real, Measure.map_apply_of_aemeasurable hv (ht a)]
    rfl
  intro a
  rw [h1, h2, h2]
  refine ⟨sub_le_iff_le_add.mpr ?_, event_le x y E he hd a⟩
  have hr : ∀ᵐ ω ∂μ, ω ∉ E → |y ω - x ω| ≤ d := by
    filter_upwards [hd] with ω h hE
    rw [abs_sub_comm]
    exact h hE
  simpa only [sub_add_cancel] using event_le y x E he hr (a - d)

/-- Finite KMT tail comparison. The two product matrices have the precise
Haar reward and normal laws with no condition on their mutual dependence. -/
theorem kmt_grid_band {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C D rate A t : ℝ} (s : ScalarKMTRow μ m C D rate) (ht : 0 < t)
    (hA : C * Real.log (3 * (m : ℝ)) + t ≤ A * Real.log (2 + (m : ℝ)))
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    (k : K) :
    CDFBand (fieldCDF K k (gridLaw K n m rewardLaw))
      (fieldCDF K k (gridLaw K n m (gaussianReal 0 1)))
      (2 * A * brownianError n m) (n * (D * Real.exp (-rate * t))) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let X := fun (ω : Fin n → Ω) (c : Fin n × Fin (3 * m)) => s.reward c.2 (ω c.1)
  let G := fun (ω : Fin n → Ω) (c : Fin n × Fin (3 * m)) => s.normal c.2 (ω c.1)
  have hP (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  have hx : AEMeasurable X ν := aemeasurable_pi_lambda _ fun c =>
    (s.rewardMeas c.2).comp_quasiMeasurePreserving (hP c.1).quasiMeasurePreserving
  have hg : AEMeasurable G ν := aemeasurable_pi_lambda _ fun c =>
    (s.normalMeas c.2).comp_quasiMeasurePreserving (hP c.1).quasiMeasurePreserving
  have hXL := gridLaw_of_matrix K rewardLaw X hx (independent_copies_matrix_law μ rewardLaw
    s.reward s.rewardMeas s.rewardIndep s.rewardMarginal)
  have hGL := gridLaw_of_matrix K (gaussianReal 0 1) G hg (independent_copies_matrix_law μ
    (gaussianReal 0 1) s.normal s.normalMeas s.normalIndep s.normalMarginal)
  let u := C * Real.log (3 * (m : ℝ)) + t
  let Z := maxPartial s.reward s.normal
  let bad := fun i : Fin n => {ω : Fin n → Ω | u < Z (ω i)}
  have hbad (i : Fin n) : ν.real (bad i) ≤ D * Real.exp (-rate * t) := by
    have hz : AEMeasurable Z μ :=
      maxPartial_measurable s.reward s.normal s.rewardMeas s.normalMeas
    have he := (hP i).measureReal_preimage
      (show NullMeasurableSet (Z ⁻¹' Ioi u) μ from hz.nullMeasurable measurableSet_Ioi)
    exact he.le.trans (s.tail t ht)
  refine row_band K (m := m) hn ν (fun ω => scalarWalk (X ω)) (fun ω => scalarWalk (G ω))
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hx)
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hg)
    hXL hGL hclock bad hbad ?_ k
  refine ae_of_all _ fun ω i h t' ht' => ?_
  have hu : Z (ω i) ≤ u := le_of_not_gt h
  exact scalar_pair_clock_error hm (X ω) (G ω) i
    (fun j hj => (prefix_le_maxPartial s.reward s.normal (ω i) hj).trans (hu.trans hA)) ht'

/-- Read the normal matrix off the Brownian paths and bound the interpolation
error by a union over all physical cells. -/
theorem brownian_grid_band {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {law : ProbabilityMeasure C(K, ℝ)} (s : BrownianRowsLaw K μ n law)
    {A u : ℝ} (hu : u ≤ A * Real.log (2 + (m : ℝ)))
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    (k : K) :
    CDFBand (fieldCDF K k (gridLaw K n m (gaussianReal 0 1))) (fieldCDF K k law)
      (2 * A * brownianError n m) (n * ((3 * m : ℕ) * (4 * Real.exp (1 / 2 - u / 2)))) := by
  let mat := fun ω (c : Fin n × Fin (3 * m)) => normalizedCell (fun z => s.v z c.1) c.2 ω
  have hAL : μ.map mat = Measure.pi (fun _ : Fin n × Fin (3 * m) => gaussianReal 0 1) :=
    normalizedCell_matrix_law hm s.v s.standard s.independent
  have hAm : AEMeasurable mat μ := aemeasurable_of_map_neZero (by rw [hAL]; infer_instance)
  have hGL := gridLaw_of_matrix K (gaussianReal 0 1) mat hAm hAL
  let v' := fun ω => centerRows (s.v ω)
  have hz : (fun ω => RowCoupling.field K (v' ω)) = (fun ω => RowCoupling.field K (s.v ω)) :=
    funext fun ω => field_centerRows K _
  have hc : AEMeasurable (fun ω => RowCoupling.field K (v' ω)) μ := by rw [hz]; exact s.fieldMeas
  have hVL : μ.map (fun ω => RowCoupling.field K (v' ω)) = (law : Measure C(K, ℝ)) := by
    rw [hz, s.fieldLaw]
  let Z := fun i : Fin n =>
    bridgeMaximum (fun r : Fin (3 * m) => standardCell m r (fun z => s.v z i))
  let bad := fun i : Fin n => {ω | u < Z i ω}
  have hbad (i : Fin n) : μ.real (bad i) ≤ (↑(3 * m : ℕ) : ℝ) * (4 * Real.exp (1 / 2 - u / 2)) :=
    bridgeMaximum_tail (k := 3 * m) (by omega)
      (fun r : Fin (3 * m) => standardCell_brownian hm r _ (s.standard i)) u
  refine row_band K (m := m) hn μ (fun ω => scalarWalk (mat ω)) v'
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hAm) hc hGL hVL
    hclock bad hbad ?_ k
  filter_upwards [normal_grid_clock_error hm s.v s.standard] with ω h i hi t ht
  have hb : Z i ω ≤ u := le_of_not_gt hi
  exact (h i t ht).trans (div_le_div_of_nonneg_right (hb.trans hu) (Real.sqrt_nonneg _))

/-- Cubic-mesh comparison with the canonical Wiener product. The only
coupling input here concerns one scalar reward sequence. -/
theorem haar_wiener_cubic_band {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hKMT : KMTTheoremOneAt μ rewardLaw) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ k : K,
      CDFBand (fieldCDF K k (gridLaw K n (n ^ 3) rewardLaw))
        (fieldCDF K k (productPassageLaw K physicalWienerLaw n))
        (A * brownianError n (n ^ 3)) (B / (n : ℝ) ^ 3) := by
  obtain ⟨C, D, r, hC, hD, hr, ⟨s⟩⟩ := hKMT kmtMomentConditions_rewardLaw
  let A := 2 * C + 4 / r
  refine ⟨2 * A + 28, D + 12 * Real.exp (1 / 2), by dsimp [A]; positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), RowCoupling.eventually_endpoints K]
    with n hn hc k
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hm := pow_pos hn0 3
  have hn' : (0 : ℝ) < n := by linarith
  let m := n ^ 3
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log n ≤ Real.log (2 + (m : ℝ)) := by
    apply Real.log_le_log hn'
    dsimp only [m]
    push_cast
    nlinarith only [h1, mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith)
      (show 0 ≤ (n : ℝ) * ((n : ℝ) + 1) by positivity)]
  let t := 4 / r * Real.log n
  have ht : 0 < t := mul_pos (by positivity) (Real.log_pos h1)
  have hA : C * Real.log (3 * (m : ℝ)) + t ≤ A * Real.log (2 + (m : ℝ)) := by
    have h := Real.log_le_log (by positivity : 0 < 3 * (m : ℝ))
      (show 3 * (m : ℝ) ≤ (2 + (m : ℝ)) * (2 + (m : ℝ)) by nlinarith)
    rw [Real.log_mul (by positivity : 2 + (m : ℝ) ≠ 0) (by positivity)] at h
    unfold A t
    linarith only [mul_le_mul_of_nonneg_left h hC,
      mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 4 / r)]
  have hk := kmt_grid_band K hn0 hm μ (s.toScalarRow hm) ht hA hc k
  have hb := brownian_grid_band K hn0 hm _ (nativeWienerRows K n)
    (A := 14) (u := 14 * Real.log n) (mul_le_mul_of_nonneg_left hlog (by norm_num)) hc k
  have hx : Real.exp (-r * t) = 1 / (n : ℝ) ^ 4 := by
    rw [show -r * t = -Real.log ((n : ℝ) ^ 4) by
      rw [Real.log_pow]; dsimp [t]; field_simp,
      Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hy : Real.exp (1 / 2 - 14 * Real.log n / 2) = Real.exp (1 / 2) / (n : ℝ) ^ 7 := by
    rw [Real.exp_sub, show 14 * Real.log n / 2 = Real.log ((n : ℝ) ^ 7) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  rw [hx] at hk
  rw [hy] at hb
  have h := hk.trans hb
  convert h using 1
  · ring
  · push_cast
    field_simp
    ring

end SparseCells
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
