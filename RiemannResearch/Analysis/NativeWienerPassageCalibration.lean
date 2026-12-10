import RiemannResearch.Analysis.CubicStrongRowProduct
import RiemannResearch.Analysis.FiniteKMTKernelMoment
import RiemannResearch.Analysis.PhysicalWienerPassageRows

/-! # Finite calibration of the native Brownian passage fields

At every rank the independent Brownian rows have the same law when read in
reverse. The one-row field at the origin fixes the shift and variance on the
native chart. A finite scalar Markov kernel gives a strong coupling across
all heights when its Gaussian marginal and prefix moment are known.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells

local instance nativePassagePathMeasurable : MeasurableSpace C(ℝ, ℝ) := borel _
local instance nativePassagePathBorel : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩
variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]

/-- An independent product of identical row laws gives the same passage
distribution after any row permutation. In particular the Brownian chart can
read the rows in the decreasing indexing convention of DOV Theorem 1.3. -/
theorem productPassageLaw_permute (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (Measure.pi (fun _ : Fin n => W)).map
        (fun w : RowCoupling.Rows n => RowCoupling.field K (fun i => w (e i))) =
      (productPassageLaw K W n : Measure C(K, ℝ)) := by
  let r := MeasurableEquiv.piCongrLeft (fun _ : Fin n => C(ℝ, ℝ)) e.symm
  have hπ := measurePreserving_piCongrLeft (fun _ : Fin n => W) e.symm
  have he (w : RowCoupling.Rows n) : (fun i => w (e i)) = r w := by
    funext i
    simp [r, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  change _ = (Measure.pi (fun _ : Fin n => W)).map (RowCoupling.field K)
  calc
    _ = (Measure.pi (fun _ : Fin n => W)).map (RowCoupling.field K ∘ r) :=
      Measure.map_congr (ae_of_all _ fun w => congrArg (RowCoupling.field K) (he w))
    _ = ((Measure.pi (fun _ : Fin n => W)).map r).map (RowCoupling.field K) :=
      (Measure.map_map (continuous_passage_rows K n).measurable r.measurable).symm
    _ = _ := by rw [show (Measure.pi (fun _ : Fin n => W)).map r = _ from hπ.map_eq]

theorem productPassageLaw_decreasing (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W] (n : ℕ) :
    (Measure.pi (fun _ : Fin n => W)).map (fun w : RowCoupling.Rows n =>
        RowCoupling.field K (fun i => w (RowOrder.decreasing.index i))) =
      (productPassageLaw K W n : Measure C(K, ℝ)) :=
  productPassageLaw_permute K W n ⟨Fin.rev, Fin.rev, fun i => by simp, fun i => by simp⟩

/-- At the origin the one-row normalization is the single unit Brownian
increment minus two. This fixes both the location and the variance of the
finite-rank observable on the physical chart. -/
theorem productPassageLaw_one_origin (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t:ℝ)-1)-w (-1)) W)
    (h0 : ((0, 0) : ℝ × ℝ) ∈ K) :
    HasLaw (fun f : C(K, ℝ) => f ⟨(0, 0), h0⟩) (gaussianReal (-2) 1)
      (productPassageLaw K W 1 : Measure C(K, ℝ)) := by
  let P := Measure.pi (fun _ : Fin 1 => W)
  have hfield (w : RowCoupling.Rows 1) :
      RowCoupling.field K w ⟨(0, 0), h0⟩ = w 0 1 - w 0 0 - 2 := by
    have hp := exists_max_score (Nat.zero_lt_succ 0) (fun i t => w i t)
      (fun i => (w i).continuous) 0 1
    obtain ⟨s, hs, he, _⟩ := hp
    have hs0 : s 0 = 0 := hs.1
    have hs1 : s (Fin.last 1) = 1 := hs.2.1
    have hpass : passage (fun i t => w i t) 0 1 = w 0 1 - w 0 0 := by
      rw [he, score, Fin.sum_univ_one]
      change w 0 (cutTime 0 1 (s (Fin.last 1))) - w 0 (cutTime 0 1 (s 0)) = _
      rw [hs1, hs0]
      simp [cutTime]
    simpa [RowCoupling.field, RowCoupling.left, RowCoupling.right, hpass]
  have hsub := ((productBrownianRowsLaw K W hW 1).standard 0).hasLaw_sub 2 1
  have hvar : nndist (2 : ℝ≥0).1 (1 : ℝ≥0).1 = (1 : ℝ≥0) := by
    ext
    change dist (2 : ℝ) 1 = 1
    norm_num [Real.dist_eq]
  rw [hvar] at hsub
  have hgauss := gaussianReal_sub_const hsub 2
  have hobs : HasLaw (fun w : RowCoupling.Rows 1 => RowCoupling.field K w ⟨(0,0), h0⟩)
      (gaussianReal (-2) 1) P := by
    apply (show HasLaw _ (gaussianReal (-2) 1) P from by simpa only [zero_sub] using hgauss).congr
    apply ae_of_all
    intro w
    calc
      _ = w 0 1 - w 0 0 - 2 := hfield w
      _ = _ := by
        change w 0 1 - w 0 0 - 2 =
          (w 0 (2-1) - w 0 (-1) - (w 0 (1-1) - w 0 (-1))) - 2
        norm_num <;> ring
  refine ⟨(continuous_eval_const _).measurable.aemeasurable, ?_⟩
  change (P.map (RowCoupling.field K)).map (fun f : C(K, ℝ) => f ⟨(0,0),h0⟩) = _
  rw [Measure.map_map (continuous_eval_const _).measurable (continuous_passage_rows K 1).measurable]
  exact hobs.map_eq


theorem nativeWienerPassage_one_origin (h0 : ((0, 0) : ℝ × ℝ) ∈ K) :
    HasLaw (fun f : C(K, ℝ) => f ⟨(0, 0), h0⟩) (gaussianReal (-2) 1)
      (productPassageLaw K physicalWienerLaw 1 : Measure C(K, ℝ)) :=
  productPassageLaw_one_origin K physicalWienerLaw physicalWienerLaw_standard h0

variable [SecondCountableTopology C(K, ℝ)]

/-- A family of bounded scalar KMT kernels supplies the strong row coupling on
the physical Wiener chart. Only its Gaussian output law and its iterated
finite prefix moment enter the statement. -/
theorem exists_native_cubicStrongRows_of_markov_kernels
    (κ : (n : ℕ) → Kernel (Fin (3 * n ^ 3) → ℝ) (Fin (3 * n ^ 3) → ℝ))
    [∀ n, IsMarkovKernel (κ n)]
    (hG : ∀ n, 0 < n → (Measure.pi fun _ : Fin (3 * n ^ 3) => rewardLaw).bind (κ n) =
      Measure.pi fun _ : Fin (3 * n ^ 3) => gaussianReal 0 1)
    {rate A : ℝ} (hr : 0 < rate) (hA : 0 ≤ A) (a : ℕ)
    (hmom : ∀ n, 0 < n →
      (∫⁻ x, ∫⁻ g, ENNReal.ofReal (Real.exp (rate *
        maxPartial (fun i (p : (Fin (3 * n ^ 3) → ℝ) × (Fin (3 * n ^ 3) → ℝ)) => p.1 i)
          (fun i p => p.2 i) (x, g))) ∂(κ n x) ∂(Measure.pi fun _ : Fin (3 * n ^ 3) => rewardLaw))
        ≤ ENNReal.ofReal (A * ((3 * n ^ 3 : ℕ) : ℝ) ^ a)) :
    ∃ P : Measure CubicRowExperiments, IsProbabilityMeasure P ∧
      Nonempty (CubicStrongRows P K (cubicHaarField K .decreasing)
        (fun T => productPassageLaw K physicalWienerLaw (rows T))) :=
  exists_cubicStrongRows_of_finite_kmt K
    (fun n => (Measure.pi fun _ : Fin (3 * n ^ 3) => rewardLaw) ⊗ₘ κ n)
    (div_nonneg (Nat.cast_nonneg _) hr.le) hA hr
    (fun n hn => ⟨scalarKMTRow_of_markov_kernel (pow_pos hn 3) (κ n)
      (hG n hn) hr hA a (hmom n hn)⟩) physicalWienerLaw physicalWienerLaw_standard

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
