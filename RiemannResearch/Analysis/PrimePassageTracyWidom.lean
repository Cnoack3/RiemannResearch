import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.GUEHermiteSoftEdge
import RiemannResearch.Analysis.JointStopLossRamps

/-!
# One-ordinate prime passage at the Tracy–Widom soft edge

The observable is averaged over actual zero copies. A scalar Brownian–GUE
identity and the Hermite soft-edge asymptotics suffice. No limiting law for
the whole endpoint field occurs in the theorem statement. The row coupling
and the two classical model identifications are explicit inputs.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology NNReal

namespace RiemannResearch.Analysis.GUEHermite.SoftEdge

/-- The real Airy contour on rays of angle ±π/3 (DLMF 9.5.4). -/
def airyAi (x : ℝ) : ℝ :=
  (Real.pi)⁻¹ * ∫ r in Ioi (0:ℝ), Real.exp (-(r^3)/3 - x*r/2) *
    Real.sin (Real.pi/3 - Real.sqrt 3*x*r/2)

def airyKernel (x y : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), airyAi (x+t) * airyAi (y+t)

def airyTerm (s : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k / (k.factorial : ℝ) * ∫ x : Fin k → ℝ,
    (Matrix.of fun i j => airyKernel (x i) (x j)).det
      ∂(Measure.pi fun _ : Fin k => volume.restrict (Ioi s))

def airyFredholm (s : ℝ) : ℝ := ∑' k, airyTerm s k

/-- Classical analytic input at this normalization. The Fredholm series is
required to converge to the same continuous function as the Hermite CDFs. -/
structure ClassicalSoftEdge (F : ℝ → ℝ) : Prop where
  continuous : Continuous F
  series : ∀ s, HasSum (airyTerm s) (F s)
  hermite : ∀ s, Tendsto (fun n : ℕ => gapCDF n (threshold n s)) atTop (𝓝 (F s))

end RiemannResearch.Analysis.GUEHermite.SoftEdge

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate JointStopLossRamps GUEHermite.SoftEdge
open Cells SparseCells

def originScore (T γ : ℝ) : ℝ := edgeField (rows T) (mesh T) γ 0 0 .decreasing

/-- Lower-orthant frequency of any score on the same occurrence labels. -/
def copyCDF (T : ℝ) (score : Copies T → ℝ) (s : ℝ) : ℝ :=
  (∑ c : Copies T, if score c ≤ s then (1:ℝ) else 0) / (Ncount 0 T : ℝ)

/-- Changing a specified finite set of occurrence scores costs at most
its share of the total count at every threshold. -/
theorem copyCDF_edit_bound (T s : ℝ) (f g : Copies T → ℝ) (E : Finset (Copies T))
    (he : ∀ c, c ∉ E → f c = g c) :
    |copyCDF T f s - copyCDF T g s| ≤ (E.card : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  let d (c : Copies T) := (if f c ≤ s then (1:ℝ) else 0) - (if g c ≤ s then 1 else 0)
  have hd (c : Copies T) : |d c| ≤ if c ∈ E then (1:ℝ) else 0 := by
    by_cases hc : c ∈ E
    · by_cases hf : f c ≤ s <;> by_cases hg : g c ≤ s <;> norm_num [d,hc,hf,hg]
    · simp [d,hc,he c hc]
  have hcount : (0:ℝ) ≤ Ncount 0 T := Nat.cast_nonneg _
  rw [copyCDF,copyCDF,← sub_div,abs_div,abs_of_nonneg hcount,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |∑ c, d c| ≤ (E.card : ℝ)
  calc
    _ ≤ ∑ c, |d c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Copies T, if c ∈ E then (1:ℝ) else 0 := Finset.sum_le_sum (fun c _ => hd c)
    _ = E.card := by
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun c : Copies T => c ∈ E) = E := by ext c; simp
      rw [hfilter]
      simp

/-- Empirical CDF over occurrences, with every zero counted with multiplicity. -/
def occurrenceCDF (T s : ℝ) : ℝ := copyCDF T (fun c => originScore T c.1.1.im) s

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

def fieldCDF (k : K) (P : ProbabilityMeasure C(K, ℝ)) (s : ℝ) : ℝ :=
  (P : Measure C(K, ℝ)).real {g : C(K, ℝ) | g k ≤ s}

omit [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] in
private theorem eval_lip (k : K) : LipschitzWith 1 (fun g : C(K, ℝ) => g k) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa using (ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) k)

private theorem field_event (k : K) (s : ℝ) : MeasurableSet {g : C(K, ℝ) | g k ≤ s} :=
  measurableSet_le (eval_lip K k).continuous.measurable measurable_const

theorem occurrenceCDF_eq_fieldCDF (hK : (0, 0) ∈ K) {T : ℝ} (hN : 0 < Ncount 0 T) (s : ℝ) :
    occurrenceCDF T s = fieldCDF K ⟨(0, 0), hK⟩
      (sampleLaw T (observation K .orbit .decreasing T)) s := by
  classical
  let k : K := ⟨(0, 0), hK⟩
  let obs := observation K .orbit .decreasing T
  let E : Set C(K, ℝ) := {g | g k ≤ s}
  have hp := sampleLaw_event T hN obs E (field_event K k s)
  change copyCDF T (fun c => originScore T c.1.1.im) s = (sampleLaw T obs : Measure C(K, ℝ)).real E
  refine Eq.trans ?_ hp.symm
  unfold copyCDF
  apply congrArg (fun y : ℝ => y / (Ncount 0 T : ℝ))
  apply Finset.sum_congr rfl
  intro c _
  have he : obs c.1.1 k = originScore T c.1.1.im := by
    dsimp only [obs]
    rw [observation_orbit]; rfl
  by_cases hc : originScore T c.1.1.im ≤ s
  · have hm : obs c.1.1 ∈ E := he.le.trans hc
    rw [if_pos hc, Set.indicator_of_mem hm]
  · have hm : obs c.1.1 ∉ E := fun h => hc (he.ge.trans h)
    rw [if_neg hc, Set.indicator_of_notMem hm]

private theorem ramp_lip (a : ℝ) {h : ℝ} (hh : 0 < h) :
    LipschitzWith ⟨1/h, by positivity⟩ (ramp a h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |ramp a h x - ramp a h y| ≤ (1/h : ℝ) * |x-y|
  simp only [ramp, ← sub_div, abs_div, abs_of_pos hh,
    div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff_of_pos_right hh).2
  simp only [abs_le, max_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]

private theorem ramp_sandwich (k : K) (P : ProbabilityMeasure C(K, ℝ))
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    fieldCDF K k P a ≤ (∫ g : C(K, ℝ), ramp a h (g k) ∂P) ∧
      (∫ g : C(K, ℝ), ramp a h (g k) ∂P) ≤ fieldCDF K k P (a+h) := by
  classical
  let E (s : ℝ) : Set C(K, ℝ) := {g | g k ≤ s}
  let ind (s : ℝ) := (E s).indicator (fun _ => (1:ℝ))
  have hi (s : ℝ) : Integrable (ind s) (P : Measure _) :=
    (integrable_const _).indicator (field_event K k s)
  have hI (s : ℝ) : (∫ g, ind s g ∂P) = fieldCDF K k P s := by
    rw [show (∫ g, ind s g ∂P) = ∫ g in E s, (1:ℝ) ∂P from integral_indicator (field_event K k s),
      setIntegral_one_eq_measureReal]
    rfl
  have hInd (s : ℝ) (g : C(K, ℝ)) : ind s g = if g k ≤ s then 1 else 0 := by
    by_cases hm : g ∈ E s
    · exact (Set.indicator_of_mem hm _).trans (if_pos (show g k ≤ s from hm)).symm
    · exact (Set.indicator_of_notMem hm _).trans (if_neg (show ¬g k ≤ s from hm)).symm
  have hr : Integrable (fun g : C(K, ℝ) => ramp a h (g k)) (P : Measure _) := by
    apply (integrable_const (1:ℝ)).mono'
      ((ramp_lip a hh).continuous.comp (eval_lip K k).continuous).aestronglyMeasurable
    exact ae_of_all _ fun g => by
      change |ramp a h (g k)| ≤ 1
      rw [abs_of_nonneg (ramp_nonneg a (g k) hh)]; exact ramp_le_one _ _ hh
  rw [← hI, ← hI]
  constructor
  · apply integral_mono (hi a) hr
    intro g
    change ind a g ≤ ramp a h (g k)
    rw [hInd]
    by_cases hg : g k ≤ a
    · rw [if_pos hg, ramp_eq_one hh hg]
    · rw [if_neg hg]; exact ramp_nonneg _ _ hh
  · apply integral_mono hr (hi (a+h))
    intro g
    change ramp a h (g k) ≤ ind (a+h) g
    rw [hInd]
    by_cases hg : g k ≤ a+h
    · rw [if_pos hg]; exact ramp_le_one _ _ hh
    · rw [if_neg hg, ramp_eq_zero hh (le_of_not_ge hg)]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (brownian : ℝ → ProbabilityMeasure C(K, ℝ))

/-- Vanishing discrepancy of fixed bounded Lipschitz tests of the occurrence
field and the finite Brownian model. -/
def TestDiscrepancy : Prop :=
  ∀ {L : ℝ≥0} (f : C(K, ℝ) → ℝ), LipschitzWith L f →
    (∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) →
    Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (observation K .orbit .decreasing T))) -
      ∫ x, f x ∂(brownian T)) atTop (𝓝 0)

private theorem strongRows_discrepancy
    (coupling : CubicStrongRows μ K (cubicHaarField K .decreasing) brownian) :
    TestDiscrepancy K brownian := by
  intro L f hf hb
  obtain ⟨A,_,ha⟩ := actual_orbit_haar_bound K .decreasing f hf hb
  have hr := cubicStrongRows_test_bound μ K _ brownian coupling f hf hb
  have lim := ((cubic_schedule_limits.smoothing.add cubic_schedule_limits.modes).const_mul A).add
    (cubic_schedule_limits.coupling.const_mul (2 * (L:ℝ) * coupling.constant))
  simp only [add_zero, mul_zero] at lim
  apply squeeze_zero_norm' _ lim
  filter_upwards [ha,hr] with T h₁ h₂
  change |(∫ x, f x ∂_) - ∫ x, f x ∂_| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

private theorem ramp_discrepancy (comparison : TestDiscrepancy K brownian)
    (k : K) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun T =>
      (∫ g : C(K, ℝ), ramp a h (g k) ∂(sampleLaw T (observation K .orbit .decreasing T))) -
      ∫ g : C(K, ℝ), ramp a h (g k) ∂(brownian T)) atTop (𝓝 0) := by
  let f : C(K, ℝ) → ℝ := fun g => ramp a h (g k)
  have hf := (ramp_lip a hh).comp (eval_lip K k)
  have hb : ∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M := by
    refine ⟨1, fun x y => ?_⟩
    rw [Real.dist_eq, abs_le]; dsimp [f]
    constructor <;> linarith [ramp_nonneg a (x k) hh, ramp_le_one a (x k) hh,
      ramp_nonneg a (y k) hh, ramp_le_one a (y k) hh]
  exact comparison f hf hb

/-- Scalar transfer at a continuity point. Only Brownian origin CDFs occur. -/
theorem occurrenceCDF_tendsto_of_brownian_origin (hK : (0, 0) ∈ K)
    (comparison : TestDiscrepancy K brownian)
    (F : ℝ → ℝ) (s : ℝ) (hc : ContinuousAt F s)
    (hb : ∀ a, Tendsto (fun T => fieldCDF K ⟨(0, 0), hK⟩ (brownian T) a) atTop (𝓝 (F a))) :
    Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (F s)) := by
  let k : K := ⟨(0, 0), hK⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp hc) (ε/3) he
  let h := δ/2
  have hh : 0 < h := half_pos hδ
  have near₁ : dist (s-h) s < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
    dsimp [h]; linarith
  have near₂ : dist (s+h) s < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
    dsimp [h]; linarith
  have hl := hd near₁
  have hu := hd near₂
  rw [Real.dist_eq, abs_lt] at hl hu
  filter_upwards [eventually_count_pos,
    (Metric.tendsto_nhds.mp (hb (s-h))) (ε/3) he, (Metric.tendsto_nhds.mp (hb (s+h))) (ε/3) he,
    (Metric.tendsto_nhds.mp (ramp_discrepancy K brownian comparison k (s-h) hh)) (ε/3) he,
    (Metric.tendsto_nhds.mp (ramp_discrepancy K brownian comparison k s hh)) (ε/3) he]
      with T hN b₁ b₂ d₁ d₂
  rw [occurrenceCDF_eq_fieldCDF K hK hN]
  have al := (ramp_sandwich K k (sampleLaw T (observation K .orbit .decreasing T)) (s-h) hh).2
  rw [sub_add_cancel] at al
  have au := (ramp_sandwich K k (sampleLaw T (observation K .orbit .decreasing T)) s hh).1
  have bl := (ramp_sandwich K k (brownian T) (s-h) hh).1
  have bu := (ramp_sandwich K k (brownian T) s hh).2
  simp only [Real.dist_eq, sub_zero, abs_lt] at b₁ b₂ d₁ d₂ ⊢
  change -ε < fieldCDF K k _ s - F s ∧ fieldCDF K k _ s - F s < ε
  constructor <;> linarith [b₁.1,b₂.2,d₁.1,d₂.2,hl.1,hu.2]

/-- The finite Brownian–GUE identity is stated in terms of the actual
probability of the labelled Hermite ensemble at the scaled threshold. -/
def BrownianOriginGUE (B : ℝ → ProbabilityMeasure C(K, ℝ)) (hK : (0, 0) ∈ K) : Prop :=
  ∀ a : ℝ, ∀ᶠ T : ℝ in atTop, fieldCDF K ⟨(0, 0), hK⟩ (B T) a =
    (ensemble (rows T) : Measure (Fin (rows T) → ℝ)).real
      {x : Fin (rows T) → ℝ | ∀ i, x i ≤ threshold (rows T) a}

private theorem airy_of_test_discrepancy (hK : (0, 0) ∈ K)
    (comparison : TestDiscrepancy K brownian)
    (hGUE : BrownianOriginGUE K brownian hK) {F : ℝ → ℝ}
    (edge : ClassicalSoftEdge F) (s : ℝ) :
    Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s)) := by
  rw [airyFredholm, (edge.series s).tsum_eq]
  apply occurrenceCDF_tendsto_of_brownian_origin K brownian hK comparison F s
    edge.continuous.continuousAt
  intro a
  apply ((edge.hermite a).comp cubic_schedule_limits.rows_atTop).congr'
  filter_upwards [hGUE a] with T hT
  rw [hT, all_le_probability]
  rfl

theorem occurrenceCDF_tendsto_airyFredholm (hK : (0, 0) ∈ K)
    (coupling : CubicStrongRows μ K (cubicHaarField K .decreasing) brownian)
    (hGUE : BrownianOriginGUE K brownian hK) {F : ℝ → ℝ}
    (edge : ClassicalSoftEdge F) (s : ℝ) :
    Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s)) :=
  airy_of_test_discrepancy K brownian hK (strongRows_discrepancy K μ brownian coupling) hGUE edge s

/-- Paper form. The scalar KMT theorem is applied to the actual cosine reward
law. The repository constructs independent finite row products and controls
Brownian bridge interpolation from the Brownian rows' finite law. -/
theorem occurrenceCDF_tendsto_airyFredholm_of_kmt (hK : (0, 0) ∈ K)
    (B : ℕ → ProbabilityMeasure C(K, ℝ)) (hKMT : KMTTheoremOneAt μ rewardLaw)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (ν : (n : ℕ) → Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (B n)))
    (hGUE : BrownianOriginGUE K (fun T => B (rows T)) hK) {F : ℝ → ℝ}
    (edge : ClassicalSoftEdge F) (s : ℝ) :
    Tendsto (fun T => occurrenceCDF T s) atTop (𝓝 (airyFredholm s)) := by
  apply airy_of_test_discrepancy K (fun T => B (rows T)) hK _ hGUE edge s
  obtain ⟨C,D,rate,hC,hD,hr,⟨coupled⟩⟩ := hKMT kmtMomentConditions_rewardLaw
  intro L f hf hb
  apply orbit_brownian_grid_test_discrepancy K B (Ω:=fun _ => Ω) (fun _ => μ) ν
    hC hD hr _ hRows f hf hb
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ⟨coupled.toScalarRow (pow_pos hn 3)⟩

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
