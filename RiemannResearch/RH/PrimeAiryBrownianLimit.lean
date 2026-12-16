import RiemannResearch.RH.PrimeAiryBrownianClock
import RiemannResearch.RH.PrimeAiryFiniteBounds
import RiemannResearch.RH.PrimeAiryMeshLimit
import RiemannResearch.RH.PrimeAiryThreshold

/-!
# A scalar input for all finite Brownian grid costs

The first-block barrier probabilities have subsequential limits by compactness.
The same subsequence works for every positive return duration, since the primary
block does not depend on that duration. The rate only uses scalar convergence.
No joint process limit or uniqueness of the subsequential grid laws is asserted.

For the intended scalar input see Dauvergne, Ortmann and Virág,
arXiv:1812.00309, Theorem 2.1 at zero. For the left tail see Baik, Buckingham
and DiFranco, arXiv:0704.3636, equation (16). These asymptotic inputs remain
hypotheses. The threshold criterion uses the prime-grid rates of C. Noack.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def OnePoint (F : ℝ → ℝ) : Prop :=
  ∀ y, Tendsto (fun k => law.real {ω | chi k ω ≤ y}) atTop (𝓝 (F y))

variable {F : ℝ → ℝ}

theorem sharp_of_scalar (h : OnePoint F) (ht : TailLimit F) : SharpLeft F := by
  have mon : Monotone F := by
    intro a b hab
    refine le_of_tendsto_of_tendsto (h a) (h b) (Eventually.of_forall fun k => ?_)
    exact measureReal_mono (fun _ hω => le_trans hω hab)
  refine ⟨?_,mon,ht⟩
  intro a
  unfold TailLimit at ht
  obtain ⟨x,hx,hy⟩ := ((eventually_ge_atTop (-a)).and
    (ht.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))).exists
  have hn : F (-x) ≠ 0 := by
    intro hz
    simp [hz] at hy
  have hp : 0 ≤ F (-x) :=
    ge_of_tendsto (h _) (Eventually.of_forall fun _ => measureReal_nonneg)
  exact (lt_of_le_of_ne hp (Ne.symm hn)).trans_le (mon (by linarith : -x ≤ a))

theorem moving_cdf (h : OnePoint F) (hf : Continuous F)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {y : ℕ → ℝ} {b : ℝ}
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun r => law.real {ω | chi (k r) ω ≤ y r}) atTop (𝓝 (F b)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have h' : Tendsto F (𝓝[<] b) (𝓝 (F b)) :=
      (hf.tendsto b).mono_left nhdsWithin_le_nhds
    have hu' : ∀ᶠ u in 𝓝[<] b, u < b := self_mem_nhdsWithin
    obtain ⟨u,hu,hau⟩ := (hu'.and (h'.eventually (lt_mem_nhds ha))).exists
    filter_upwards [hy.eventually (lt_mem_nhds (show u < b from hu)),
      ((h u).comp hk).eventually (lt_mem_nhds hau)] with r hr he
    exact he.trans_le (measureReal_mono (fun _ hω => le_trans hω hr.le))
  · intro a ha
    have h' : Tendsto F (𝓝[>] b) (𝓝 (F b)) :=
      (hf.tendsto b).mono_left nhdsWithin_le_nhds
    have hu' : ∀ᶠ u in 𝓝[>] b, b < u := self_mem_nhdsWithin
    obtain ⟨u,hu,hau⟩ := (hu'.and (h'.eventually (gt_mem_nhds ha))).exists
    filter_upwards [hy.eventually (gt_mem_nhds (show b < u from hu)),
      ((h u).comp hk).eventually (gt_mem_nhds hau)] with r hr he
    exact lt_of_le_of_lt (measureReal_mono (fun _ hω => le_trans hω hr.le)) he

/-- One unit-time limit supplies every shifted block, including moving row offsets. -/
theorem centered_limit (h : OnePoint F) (hf : Continuous F)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {d : ℝ} (hd : 0 < d) (hr : Tendsto (fun r => ratio r (k r)) atTop (𝓝 d))
    (i : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ᶠ r in atTop, 0 ≤ a r) (z y : ℝ) :
    Tendsto (fun r => law.real {ω | centered r (i r) (k r) (a r) z ω ≤ y})
      atTop (𝓝 (F ((y + z^2 / d) / d^(1/3 : ℝ)))) := by
  have hy := (tendsto_const_nhds (x := y)).add (correction_limit hr hd z)
  apply (moving_cdf h hf hk (hy.div (slope_limit hr hd z) (by positivity))).congr'
  filter_upwards [eventually_gt_atTop 0, hk.eventually (eventually_gt_atTop 0),
    ha, (duration_limit hr z).eventually (lt_mem_nhds hd)] with r hr' hk' ha' hc
  exact (centered_cdf hr' hk' (i r) ha' hc y).symm

theorem first_limit (h : OnePoint F) (hf : Continuous F) (x y : ℝ) :
    Tendsto (fun r => law.real {ω | first r ω x ≤ y}) atTop (𝓝 (F y)) := by
  have hr : Tendsto (fun r => ratio r r) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (ratio_self hr).symm
  have hh := centered_limit h hf (k := fun r => r) tendsto_id zero_lt_one hr
    (fun _ => 0) (fun _ => 0) (Eventually.of_forall fun _ => le_rfl) x (y - x^2)
  simpa only [first, ← le_sub_iff_add_le, div_one, sub_add_cancel, Real.one_rpow] using hh

theorem last_limit (h : OnePoint F) (hf : Continuous F) {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Tendsto (fun r => law.real {ω | lastBlock r (extra τ r) x ω ≤ y}) atTop
      (𝓝 (F ((y + x^2 / τ) / τ^(1/3 : ℝ)))) := by
  have ha : ∀ᶠ r in atTop, 0 ≤ 1 + 2 * offset r x :=
    Eventually.of_forall fun r => by unfold offset; positivity
  simpa only [lastBlock, neg_sq] using centered_limit h hf (extra_top hτ) hτ (extra_ratio hτ)
    (fun r => r) (fun r => 1 + 2 * offset r x) ha (-x) y

theorem whole_limit (h : OnePoint F) (hf : Continuous F) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    Tendsto (fun r => law.real {ω | whole r (extra τ r) ω ≤ y}) atTop
      (𝓝 (F (y / (1+τ)^(1/3 : ℝ)))) := by
  have hk : Tendsto (fun r => r + extra τ r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_add_right r _) tendsto_id
  have hr : Tendsto (fun r => ratio r (r + extra τ r)) atTop (𝓝 (1+τ)) := by
    apply ((tendsto_const_nhds (x := (1:ℝ))).add (extra_ratio hτ)).congr'
    filter_upwards [eventually_gt_atTop 0] with r h'
    exact (ratio_add h' _).symm
  simpa [whole] using centered_limit h hf hk (by positivity : 0 < 1+τ) hr
    (fun _ => 0) (fun _ => 0) (Eventually.of_forall fun _ => le_rfl) 0 y

def GridCluster (s n : ℕ) (p : ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (finiteCDF s n ∘ φ) atTop (𝓝 p)

theorem exists_grid_cluster (s n : ℕ) : ∃ p ∈ Icc (0:ℝ) 1, GridCluster s n p :=
  isCompact_Icc.tendsto_subseq (x := finiteCDF s n)
    (fun r => show finiteCDF s n r ∈ Icc (0:ℝ) 1 from ⟨measureReal_nonneg, measureReal_le_one⟩)

theorem cluster_mesh (h : OnePoint F) (hf : Continuous F) {s n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : GridCluster s n p) {τ : ℝ} (hτ : 0 < τ) :
    MeshApprox law s n F p τ := by
  obtain ⟨φ,hφ,hu⟩ := hp
  have ht := hφ.tendsto_atTop
  refine ⟨fun k => first (φ k),
    fun k ω j => lastBlock (φ k) (extra τ (φ k)) ((j : ℝ) / n) ω,
    fun k => whole (φ k) (extra τ (φ k)), ?_, hu, ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually (eventually_comparison hτ)] with k hk ω j hj
    exact hk ω _ ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).mpr
      (Nat.cast_le.mpr hj)⟩
  · exact fun j _ y => (first_limit h hf ((j : ℝ) / n) y).comp ht
  · exact fun j _ y => (last_limit h hf hτ (by positivity : (0:ℝ) ≤ (j:ℝ) / n) y).comp ht
  · exact fun y => (whole_limit h hf hτ y).comp ht

/-- The joint first-slice law is unnecessary for this rate. Each grid can use
a different subsequence, and every such selection has the same exponent. -/
theorem cluster_rates (h : OnePoint F) (hf : Continuous F) (ht : TailLimit F)
    {p : ℕ → ℕ → ℝ} (hp : ∀ s n, GridCluster s n (p s n)) : HasGridRates p := by
  intro s hs
  refine mesh_cost law hs (sharp_of_scalar h ht) ?_ ?_
  · obtain ⟨φ,_,hu⟩ := hp s 0
    exact le_of_tendsto hu (Eventually.of_forall fun _ => measureReal_le_one)
  · exact fun n hn _ hτ => cluster_mesh h hf hn (hp s n) hτ

theorem exists_grid_array : ∃ p : ℕ → ℕ → ℝ, ∀ s n, GridCluster s n (p s n) := by
  choose p hp using fun s n => (exists_grid_cluster s n).imp fun _ h => h.2
  exact ⟨p, hp⟩

/-- The remaining arithmetic lower bound is precisely the coarse threshold
test at every positive price. This theorem assumes the scalar asymptotics. -/
theorem cluster_costs_iff (h : OnePoint F) (hf : Continuous F) (ht : TailLimit F)
    {p : ℕ → ℕ → ℝ} (hp : ∀ s n, GridCluster s n (p s n)) :
    (∀ ε : ℝ, 0 < ε → CoarseTest p ε) ↔ RiemannHypothesis :=
  all_costs_iff (cluster_rates h hf ht hp)

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.sharp_of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_of_scalar
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.moving_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moving_cdf
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.centered_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.first_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.last_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms last_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.whole_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whole_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.exists_grid_cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_grid_cluster
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.cluster_mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_mesh
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.cluster_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_rates
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.exists_grid_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_grid_array
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.cluster_costs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cluster_costs_iff
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
