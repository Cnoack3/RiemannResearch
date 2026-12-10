import RiemannResearch.RH.ParetoOccupationCutCorrelations
import RiemannResearch.Probability.ConfigurationInclusionExclusion

/-! # Count generating functions with a locally summable occupation budget

The finite cutoff laws converge on every bounded disk in the complex count
variable. The estimate retains the local masses of the omitted modes, even
when the global occupation sum is infinite.
-/
noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Topology ComplexConjugate BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Probability.FiniteSelection

/-- Keep the local mass of every label in the determinant bound. -/
theorem minor_norm_le_local_product (B : Set ℝ) (s : Finset ℕ) :
    ‖minor B s‖ ≤ ∏ j ∈ s, localMellinModeMass B j := by
  let v := fun j : s => restriction B (vector j.val)
  have he : labelledGram B s = Matrix.gram ℂ v := by
    ext i j
    rw [Matrix.gram_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [restricted_vector_ae B i.val,restricted_vector_ae B j.val] with x hi hj
    change conj (modeFeature i.val x)*modeFeature j.val x = inner ℂ (restriction B (vector i.val) x) (restriction B (vector j.val) x)
    rw [hi,hj]
    simp [RCLike.inner_apply,mul_comm]
  unfold minor
  rw [he]
  simpa only [v,restricted_vector_sq,Finset.prod_coe_sort] using gram_det_bound v

def localFredholmTerm (p : ℕ → ℝ) (B : Set ℝ) (w : ℂ) (s : Finset ℕ) : ℂ :=
  (∏ j ∈ s, p j) • (w^s.card*minor B s)

theorem local_term_bound (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (B : Set ℝ) {w : ℂ} {D : ℝ}
    (hw : ‖w‖ ≤ D) (s : Finset ℕ) :
    ‖localFredholmTerm p B w s‖ ≤ ∏ j ∈ s, D*(p j*localMellinModeMass B j) := by
  have hm (j : ℕ) : 0 ≤ localMellinModeMass B j := by rw [← restricted_vector_sq]; positivity
  have hD := (norm_nonneg w).trans hw
  rw [localFredholmTerm,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg (fun j _ => hp j)),
    norm_mul,norm_pow,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const]
  calc
    _ ≤ (∏ j ∈ s, p j)*(D^s.card*∏ j ∈ s, localMellinModeMass B j) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw _) (minor_norm_le_local_product B s)
          (norm_nonneg _) (pow_nonneg hD _)) (Finset.prod_nonneg (fun j _ => hp j))
    _ = _ := by ring

theorem localFredholm_absolute (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (B : Set ℝ)
    (hlocal : Summable (fun j => p j*localMellinModeMass B j)) (w : ℂ) :
    Summable (fun s : Finset ℕ => ‖localFredholmTerm p B w s‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => local_term_bound p hp B le_rfl s)
  apply summable_products _ _ (hlocal.mul_left ‖w‖)
  intro j
  rw [← restricted_vector_sq]
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (hp j) (sq_nonneg _))

/-- Exact finite original-label principal-minor formula for an arbitrary
occupation schedule at each cutoff. -/
theorem truncation_pgf_local_sum (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (N : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z^count B c ∂truncation p hp N) = ∑ s ∈ (Finset.range N).powerset, localFredholmTerm p B (z-1) s := by
  let b := finiteSchedule p hp N
  rw [truncation_eq_finite_schedule,pgf_principal_minors _ hB z]
  change (∑' s : Finset ℕ, term b B (z-1) s) = _
  have hzero (s : Finset ℕ) (hs : s ∉ (Finset.range N).powerset) : term b B (z-1) s=0 := by
    have hn : ¬s ⊆ Finset.range N := fun h => hs (Finset.mem_powerset.mpr h)
    obtain ⟨j,hj,hout⟩ := Finset.not_subset.mp hn
    have hz : b.weight j=0 := if_neg (fun h => hout (Finset.mem_range.mpr h))
    rw [term,Finset.prod_eq_zero hj hz,zero_smul]
  rw [(hasSum_sum_of_ne_finset_zero (s := (Finset.range N).powerset) hzero).tsum_eq]
  apply Finset.sum_congr rfl
  intro s hs
  unfold term localFredholmTerm
  have he : (∏ j ∈ s, b.weight j) = ∏ j ∈ s, p j := Finset.prod_congr rfl
    (fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_powerset.mp hs hj)))
  rw [he]

/-- The entire local count series is the limit of the genuine cutoff PGFs. -/
theorem truncation_pgf_tendsto (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) (hlocal : Summable (fun j => p j*localMellinModeMass B j)) (z : ℂ) :
    Tendsto (fun N => ∫ c, z^count B c ∂truncation p hp N) atTop
      (𝓝 (∑' s : Finset ℕ, localFredholmTerm p B (z-1) s)) := by
  simp only [truncation_pgf_local_sum p hp _ hB]
  exact (localFredholm_absolute p (fun j => (hp j).1) B hlocal (z-1)).of_norm.hasSum.comp range_cofinal

/-- Uniform on any disk about one, with the exact finite product
majorant for the difference between cutoff PGFs. -/
theorem truncation_pgf_product_error (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) {N M : ℕ} (hNM : N ≤ M) {z : ℂ} {D : ℝ} (hz : ‖z-1‖ ≤ D) :
    ‖(∫ c, z^count B c ∂truncation p hp M)-(∫ c, z^count B c ∂truncation p hp N)‖ ≤
      (∏ j ∈ Finset.range M, (1+D*(p j*localMellinModeMass B j))) -
        ∏ j ∈ Finset.range N, (1+D*(p j*localMellinModeMass B j)) := by
  let a := fun s : Finset ℕ => localFredholmTerm p B (z-1) s
  let b := fun s : Finset ℕ => ∏ j ∈ s, D*(p j*localMellinModeMass B j)
  let P := fun n => (Finset.range n).powerset
  have hs : P N ⊆ P M := Finset.powerset_mono.mpr (Finset.range_mono hNM)
  have hsum {E : Type} [AddCommGroup E] (f : Finset ℕ → E) :
      (∑ s ∈ P M, f s)-(∑ s ∈ P N, f s) = ∑ s ∈ P M \ P N, f s :=
    sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hs).symm
  simp only [truncation_pgf_local_sum p hp _ hB]
  change ‖(∑ s ∈ P M, a s)-(∑ s ∈ P N, a s)‖ ≤ _
  rw [hsum a]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ s ∈ P M \ P N, b s := Finset.sum_le_sum (fun s _ => local_term_bound p (fun j => (hp j).1) B hz s)
    _ = (∑ s ∈ P M, b s)-(∑ s ∈ P N, b s) := (hsum b).symm
    _ = _ := by dsimp only [P,b]; rw [Finset.prod_one_add,Finset.prod_one_add]

theorem truncation_pgf_mass_error (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) {N M : ℕ} (hNM : N ≤ M) {z : ℂ} {D : ℝ} (hz : ‖z-1‖ ≤ D) :
    ‖(∫ c, z^count B c ∂truncation p hp M)-(∫ c, z^count B c ∂truncation p hp N)‖ ≤
      Real.exp (D*∑ j ∈ Finset.range M, p j*localMellinModeMass B j) *
        (D*∑ j ∈ Finset.Ico N M, p j*localMellinModeMass B j) := by
  let a := fun j => p j*localMellinModeMass B j
  have ha (j : ℕ) : 0 ≤ a j := by
    dsimp only [a]
    rw [← restricted_vector_sq]
    exact mul_nonneg (hp j).1 (sq_nonneg _)
  have hD := (norm_nonneg _).trans hz
  have h := RiemannResearch.Probability.ConfigurationDifference.product_cutoff_bound hNM
    (fun j => (D/2)*a j) (fun j => mul_nonneg (by positivity) (ha j))
  have he (j : ℕ) : 2*((D/2)*a j) = D*a j := by ring
  simp only [he,← Finset.mul_sum] at h
  have hs : 2*((D/2)*∑ j ∈ Finset.range M, a j) = D*∑ j ∈ Finset.range M, a j := by ring
  rw [hs] at h
  apply (truncation_pgf_product_error p hp hB hNM hz).trans
  change (∏ j ∈ Finset.range M, (1+D*a j))-(∏ j ∈ Finset.range N, (1+D*a j)) ≤ _
  change _ ≤ Real.exp (D*∑ j ∈ Finset.range M, a j)*(D*∑ j ∈ Finset.Ico N M, a j)
  linarith

theorem harmonic_cut_pgf_tendsto {B : Set ℝ} (hB : MeasurableSet B) [IsFiniteMeasure (frequencyMeasure.restrict B)]
    (z : ℂ) : Tendsto (fun N => ∫ c, z^count B c ∂harmonicCut N) atTop
      (𝓝 (∑' s : Finset ℕ, localFredholmTerm harmonicOccupation B (z-1) s)) :=
  truncation_pgf_tendsto harmonicOccupation _ hB (harmonic_local_mass_summable B) z

end RiemannResearch.RH.Pareto.OccupationLaw
