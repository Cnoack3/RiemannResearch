import RiemannResearch.RH.PrimeMellinWindowMass
import RiemannResearch.RH.MellinFrequencyWindowEscape
import RiemannResearch.RH.ResidueOrthonormalCoordinates
import RiemannResearch.RH.ParetoOrdinateCosineCompleteness
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-cell synthesis and its orthonormalization

Source: the user's proposed operator A on reciprocal prime cells. Work in
the coordinates of their normalized indicators. A column is the square
root of the cell mass times the actual Pareto residue. We use ordered
Gram-Schmidt, so every finite prefix span is preserved.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.PrimeCell
open CoefficientStabilization MellinFrequency
open RiemannResearch.Analysis.FiniteHilbertGram

def prime (j : ℕ) := Nat.nth Nat.Prime j

theorem isPrime (j : ℕ) : (prime j).Prime := Nat.prime_nth_prime j

theorem increasing : StrictMono prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime

def mass (j : ℕ) : ℝ := 1 / ((prime j : ℝ) * (prime j + 1 : ℝ))

theorem mass_pos (j : ℕ) : 0 < mass j := by
  have hp := (isPrime j).pos
  unfold mass
  positivity

def raw (j : ℕ) := actualPrimeGenerator (prime j)

def column (j : ℕ) := Real.sqrt (mass j) • raw j

theorem raw_eq (j : ℕ) : raw j = residueAtom (prime j - 2) := by
  have hp := (isPrime j).two_le
  unfold raw residueAtom
  rw [actualPrimeGenerator_eq_normalizedResidue _ (isPrime j).pos]
  congr 1
  omega

theorem independent : LinearIndependent ℝ raw := by
  have hi : Function.Injective (fun j => prime j - 2) := by
    intro i j he
    have := (isPrime i).two_le
    have := (isPrime j).two_le
    apply increasing.injective
    dsimp at he
    omega
  rw [show raw = residueAtom ∘ (fun j => prime j - 2) from funext raw_eq]
  exact residueAtom_linearIndependent.comp _ hi

theorem column_independent : LinearIndependent ℝ column :=
  independent.units_smul (fun j => Units.mk0 _ (Real.sqrt_pos.mpr (mass_pos j)).ne')

def mode := InnerProductSpace.gramSchmidtNormed ℝ column

theorem orth : Orthonormal ℝ mode :=
  InnerProductSpace.gramSchmidtNormed_orthonormal column_independent

def primeSpan (n : ℕ) := synthesisSpan (fun i : Fin n => mode i.val)

theorem primeSpan_eq (n : ℕ) :
    primeSpan n = Submodule.span ℝ (column '' Set.Iio n) := by
  have him : Set.range (fun i : Fin n => mode i.val) = mode '' Set.Iio n := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  unfold primeSpan synthesisSpan
  rw [him]
  exact (InnerProductSpace.span_gramSchmidtNormed column (Set.Iio n)).trans
    (InnerProductSpace.span_gramSchmidt_Iio ℝ column n)

theorem primeSpan_le (n : ℕ) : primeSpan n ≤ finiteSpace (prime n) := by
  rw [primeSpan_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  rw [column, raw_eq]
  apply Submodule.smul_mem
  have hm : prime i < prime n := increasing hi
  exact Submodule.subset_span ⟨(⟨prime i - 2, by omega⟩ : Fin (prime n)), rfl⟩

theorem mode_bounded (j : ℕ) :
    ∃ C : ℝ, ∀ k, |hilbertSequence (mode j) k| ≤ C := by
  apply finiteSpace_sequence_bounded (prime (j+1))
  apply primeSpan_le
  exact Submodule.subset_span ⟨(⟨j, by omega⟩ : Fin (j + 1)), rfl⟩

theorem scaled_mem (j : ℕ) : scaledGenerator (prime j) ∈ primeSpan (j+1) := by
  rw [primeSpan_eq]
  refine Submodule.smul_mem _ _ ?_
  have h : column j ∈ Submodule.span ℝ (column '' Set.Iio (j+1)) :=
    Submodule.subset_span ⟨j, Nat.lt_succ_self j, rfl⟩
  have hm := Submodule.smul_mem _ (Real.sqrt (mass j))⁻¹ h
  rwa [column, inv_smul_smul₀ (Real.sqrt_pos.mpr (mass_pos j)).ne'] at hm

/-- Reciprocal cell in the unit Fourier band. -/
def cell (p : ℕ) : Set ℝ := Set.Ioc (1 / ((p : ℝ) + 1)) (1 / (p : ℝ))

theorem cell_mass (j : ℕ) : volume.real (cell (prime j)) = mass j := by
  have hp : (0 : ℝ) < prime j := by exact_mod_cast (isPrime j).pos
  have he : 1 / (prime j : ℝ) - 1 / (prime j + 1 : ℝ) = mass j := by
    unfold mass
    field_simp
    ring
  rw [Measure.real, cell, Real.volume_Ioc, he, ENNReal.toReal_ofReal (mass_pos j).le]

theorem disjoint_cell (i j : ℕ) (h : i < j) : Disjoint (cell i) (cell j) := by
  by_cases hi : i = 0
  · subst i
    simp [cell]
  apply Set.disjoint_left.mpr
  intro u hu hv
  have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
  exact hu.1.not_ge (hv.2.trans (one_div_le_one_div_of_le (by positivity) he))

theorem mass_le (j : ℕ) : mass j ≤ paretoWeight j := by
  have h : j + 1 ≤ prime j := by
    induction j with
    | zero => exact (isPrime 0).pos
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (increasing (Nat.lt_succ_self j)))
  have h' : (j : ℝ) + 1 ≤ prime j := by exact_mod_cast h
  unfold mass paretoWeight
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul h' (by linarith) (by positivity) (by positivity))

theorem raw_norm (j : ℕ) : ‖raw j‖ ≤ 1 := by
  have hs : ‖raw j‖ ^ 2 ≤ 1 := by
    rw [hilbert_norm_sq, ← paretoWeight_tsum]
    apply (hilbert_coordinate_square_summable _).tsum_le_tsum _ paretoWeight_hasSum.summable
    intro k
    rw [← hilbertSequence_weighted_square, positiveWeight_succ, raw,
      actualPrimeGenerator_sequence, ArithmeticCumulative.residueFraction]
    have h : ((k+1 : ℕ) % prime j : ℕ) < prime j := Nat.mod_lt _ (isPrime j).pos
    have h1 : (((k+1) % prime j : ℕ) : ℝ) / prime j ≤ 1 := by
      rw [div_le_iff₀ (by exact_mod_cast (isPrime j).pos), one_mul]
      exact_mod_cast h.le
    exact mul_le_of_le_one_right (paretoWeight_pos k).le
      (pow_le_one₀ (by positivity) h1)
  nlinarith

/-- The original A on coordinates of normalized prime-cell indicators. -/
def original (x : ThresholdHilbert) : ThresholdHilbert := ∑' j, x j • column j

theorem column_sq (j : ℕ) : ‖column j‖ ^ 2 ≤ paretoWeight j := by
  rw [column, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mass_pos j).le]
  exact (mul_le_of_le_one_right (mass_pos j).le
    (pow_le_one₀ (norm_nonneg _) (raw_norm j))).trans (mass_le j)

theorem summable_original (x : ThresholdHilbert) :
    Summable (fun j => x j • column j) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((hilbert_coordinate_square_summable x).add paretoWeight_hasSum.summable)
  intro j
  rw [norm_smul, Real.norm_eq_abs]
  change |x j| * ‖column j‖ ≤ (x j)^2 + paretoWeight j
  nlinarith [sq_abs (x j), sq_nonneg (|x j| - ‖column j‖), column_sq j,
    norm_nonneg (column j), abs_nonneg (x j)]

theorem read_original (x : ThresholdHilbert) (j : ℕ) :
    coefficientCLM (prime j) (original x) = x j * Real.sqrt (mass j) := by
  rw [original, ContinuousLinearMap.map_tsum _ (summable_original x)]
  have he (k : ℕ) : coefficientCLM (prime j) (raw k) = if j = k then 1 else 0 := by
    rw [raw, actualPrimeGenerator_eq_normalizedResidue _ (isPrime k).pos,
      coefficient_normalizedResidue _ _ (isPrime j).one_lt]
    simp only [increasing.injective.eq_iff]
  rw [tsum_eq_single j]
  · simp [column, he]
  · intro k hk
    simp [column, he, Ne.symm hk]

theorem original_injective : Function.Injective original := by
  intro x y h
  ext j
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr (mass_pos j)).ne'
  rw [← read_original, ← read_original, h]

/-- The literal integral formula before normalization. -/
def bandA (h : ℝ → ℝ) : ThresholdHilbert :=
  ∑' j, (∫ u in cell (prime j), h u) • raw j

theorem bandA_of_coeff (h : ℝ → ℝ) (x : ThresholdHilbert)
    (hx : ∀ j, ∫ u in cell (prime j), h u = x j * Real.sqrt (mass j)) :
    bandA h = original x := by
  unfold bandA original
  apply tsum_congr
  intro j
  rw [hx, column, mul_smul]

theorem cell_pair (p q : ℕ) :
    (∫ u in cell p, (cell q).indicator (1 : ℝ → ℝ) u) =
      if p = q then volume.real (cell p) else 0 := by
  by_cases he : p = q
  · subst q
    simp [cell, MeasureTheory.setIntegral_indicator, measurableSet_Ioc]
  have hd : Disjoint (cell p) (cell q) := by
    rcases lt_or_gt_of_ne he with h | h
    · exact disjoint_cell p q h
    · exact (disjoint_cell q p h).symm
  rw [if_neg he,
    MeasureTheory.setIntegral_indicator (show MeasurableSet (cell q) from measurableSet_Ioc),
    hd.inter_eq]
  simp

theorem first_cell_killed :
    bandA ((cell 1).indicator (1 : ℝ → ℝ)) = 0 := by
  unfold bandA
  have hz : (∑' _ : ℕ, (0 : ThresholdHilbert)) = 0 := by simp
  refine Eq.trans ?_ hz
  apply tsum_congr
  intro j
  rw [cell_pair, if_neg (isPrime j).ne_one, zero_smul]

theorem prime_cell_image (i : ℕ) :
    bandA ((cell (prime i)).indicator (1 : ℝ → ℝ)) = mass i • raw i := by
  unfold bandA
  rw [tsum_eq_single i]
  · rw [cell_pair, if_pos rfl, cell_mass]
  · intro j hj
    rw [cell_pair,
      if_neg (increasing.injective.ne hj), zero_smul]

/-- Normalized synthesis in the prime-cell orthonormal basis. -/
def synth (x : ThresholdHilbert) : ThresholdHilbert :=
  ∑' j, x j • mode j

theorem summable_mode (x : ThresholdHilbert) : Summable (fun j => x j • mode j) := by
  apply (orth.orthogonalFamily.summable_iff_norm_sq_summable (fun j => x j)).mpr
  simpa only [Real.norm_eq_abs, sq_abs] using hilbert_coordinate_square_summable x

theorem mode_read (x : ThresholdHilbert) (i : ℕ) :
    inner ℝ (mode i) (synth x) = x i := by
  change innerSL ℝ (mode i) (∑' j, x j • mode j) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_mode x), tsum_eq_single i]
  · simp [innerSL_apply_apply, orth.1 i]
  · intro j hj
    simp [innerSL_apply_apply, orth.2 hj.symm]

theorem synth_norm (x : ThresholdHilbert) : ‖synth x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, hilbert_norm_sq]
  change innerSL ℝ (synth x) (∑' j, x j • mode j) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_mode x)]
  apply tsum_congr
  intro j
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, mode_read, pow_two]

def transport : ThresholdHilbert →ₗᵢ[ℝ] ThresholdHilbert where
  toFun := synth
  map_add' x y := by
    unfold synth
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (summable_mode x).tsum_add (summable_mode y)
  map_smul' a x := by
    change synth (a • x) = a • synth x
    unfold synth
    rw [← (summable_mode x).tsum_const_smul a]
    apply tsum_congr
    intro j
    simp [smul_smul]
  norm_map' := synth_norm

theorem transport_single (i : ℕ) :
    transport (lp.single 2 i 1) = mode i := by
  change (∑' j, (lp.single 2 i 1 : ThresholdHilbert) j • mode j) = _
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]

def primeSpace : Submodule ℝ ThresholdHilbert :=
  (Submodule.span ℝ (Set.range raw)).topologicalClosure

theorem mode_span :
    Submodule.span ℝ (Set.range mode) = Submodule.span ℝ (Set.range raw) := by
  have h : Submodule.span ℝ (Set.range mode) = Submodule.span ℝ (Set.range column) :=
    (InnerProductSpace.span_gramSchmidtNormed_range column).trans
      (InnerProductSpace.span_gramSchmidt ℝ column)
  rw [h]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hm : column j ∈ Submodule.span ℝ (Set.range column) := Submodule.subset_span ⟨j,rfl⟩
    have he := Submodule.smul_mem _ (Real.sqrt (mass j))⁻¹ hm
    rwa [column, inv_smul_smul₀ (Real.sqrt_pos.mpr (mass_pos j)).ne'] at he

theorem transport_range : LinearMap.range transport.toLinearMap = primeSpace := by
  unfold primeSpace
  rw [← mode_span]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (summable_mode x).hasSum (Eventually.of_forall (fun s =>
        Submodule.le_topologicalClosure _ (Submodule.sum_mem _ (fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)))))
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨lp.single 2 i 1, transport_single i⟩
    · exact transport.isometry.isClosedEmbedding.isClosed_range

theorem transport_prefix (n : ℕ) (x : ThresholdHilbert) :
    (synthesisSpan (fun i : Fin n => mode i.val)).starProjection (transport x) =
      ∑ i : Fin n, x i.val • mode i.val := by
  have h := projection_eq_orthonormal_sum
    (orth.comp (fun i : Fin n => i.val) Fin.val_injective) (transport x)
  change (synthesisSpan (fun i : Fin n => mode i.val)).starProjection (transport x) =
    ∑ i : Fin n, inner ℝ (mode i.val) (synth x) • mode i.val at h
  simpa only [mode_read] using h

/-- Every raw prime occurs, independently of its position in the enumeration. -/
theorem all_primes :
    Set.range raw = actualPrimeGenerator '' {p | Nat.Prime p} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨prime i, isPrime i, rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨Nat.count Nat.Prime p, by rw [raw, prime, Nat.nth_count (show Nat.Prime p from hp)]⟩

theorem original_single (i : ℕ) :
    original (lp.single 2 i 1) = column i := by
  change (∑' j, (lp.single 2 i 1 : ThresholdHilbert) j • column j) = _
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]

theorem original_span :
    (Submodule.span ℝ (Set.range original)).topologicalClosure = primeSpace := by
  have hV : IsClosed (primeSpace : Set ThresholdHilbert) := Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ hV
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hV.mem_of_tendsto (summable_original x).hasSum (Eventually.of_forall (fun s =>
      primeSpace.sum_mem (fun j _ =>
        primeSpace.smul_mem _ (primeSpace.smul_mem _ (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨j,rfl⟩))))))
  · unfold primeSpace
    rw [← mode_span, show Submodule.span ℝ (Set.range mode) =
        Submodule.span ℝ (Set.range column) from
      (InnerProductSpace.span_gramSchmidtNormed_range column).trans
        (InnerProductSpace.span_gramSchmidt ℝ column)]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_, original_single j⟩

/-- No bounded postcomposition turns the unnormalized columns into unit vectors. -/
theorem no_bounded_normalizer (B : ThresholdHilbert →L[ℝ] ThresholdHilbert) :
    ¬ ∀ j, ‖B (column j)‖ = 1 := by
  intro h
  have ht : Tendsto (fun j => ‖B‖ ^ 2 * paretoWeight j) atTop (𝓝 0) := by
    simpa using paretoWeight_hasSum.summable.tendsto_atTop_zero.const_mul (‖B‖ ^ 2)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have he := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (column j)) 2
  rw [h, mul_pow, one_pow] at he
  exact hj.not_ge (he.trans (mul_le_mul_of_nonneg_left (column_sq j) (sq_nonneg _)))

open OrdinateCosine
/-- The arithmetic log-cosine probes use actual zero occurrences.
Their normalized images are total. No statistical limit is asserted here. -/
theorem ordinate_synthesis :
    (Submodule.span ℝ (Set.range (fun c => transport (actualRow c)))).topologicalClosure =
      primeSpace := by
  let S := Submodule.span ℝ (Set.range actualRow)
  let B := Submodule.span ℝ (Set.range (fun c => transport (actualRow c)))
  let W := B.topologicalClosure
  rw [← transport_range]
  apply le_antisymm
  · apply B.topologicalClosure_minimal _ transport.isometry.isClosedEmbedding.isClosed_range
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact ⟨actualRow c,rfl⟩
  · have hs : S ≤ W.comap transport.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact B.le_topologicalClosure (Submodule.subset_span ⟨c,rfl⟩)
    have hc : IsClosed ((W.comap transport.toLinearMap : Submodule ℝ ThresholdHilbert) :
        Set ThresholdHilbert) := B.isClosed_topologicalClosure.preimage transport.continuous
    have ht := S.topologicalClosure_minimal hs hc
    change (Submodule.span ℝ (Set.range actualRow)).topologicalClosure ≤ _ at ht
    rw [actualRow_span_dense] at ht
    rintro _ ⟨x,rfl⟩
    exact ht (show x ∈ (⊤ : Submodule ℝ ThresholdHilbert) from by trivial)

end RiemannResearch.RH.Pareto.PrimeCell
