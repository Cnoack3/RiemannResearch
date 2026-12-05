import RiemannResearch.Analysis.ConsecutivePositivePrimeEnergy
import RiemannResearch.Analysis.DyadicOrdinateBlockTransfer
import RiemannResearch.Analysis.ConsecutiveRatioOrbitLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Bases

/-! # One test of all consecutive prime-phase vectors in a dyadic height window

The starting occurrence is uniform among every label in (T,2T]. All future
coordinates use its original successors even when they cross 2T. On the full
product path the limit is a single diagonal Haar vector. Selecting a different
prime coordinate from each successive slot instead produces independent
uniform circles. Both statements apply to one continuous observable of all
coordinates at once.
-/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace Zeta23
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.InfiniteDyadicPrimePath
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactGaugeOrbitLaw
open DyadicOrdinateBlockTransfer RatioChainHaar
open scoped RiemannResearch.Analysis.RatioChainHaar

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

abbrev Path := ℕ → PrimeTorus

def proj (d : ℕ) (v : Path) (i : Fin (d+1)) := v i.val

theorem continuous_proj (d : ℕ) : Continuous (proj d) := continuous_pi fun _ => continuous_apply _

/-- Prefixes whose entire cylinder lies in G, with open interior in the finite product. -/
private def goodPrefix (G : Set (ℕ → PrimeTorus)) (d : ℕ) : Set (Fin (d + 1) → PrimeTorus) :=
  interior {v | ∀ z, proj d z = v → z ∈ G}

private theorem cylinder_subset (G : Set (ℕ → PrimeTorus)) (d : ℕ) :
    proj d ⁻¹' goodPrefix G d ⊆ G :=
  fun x hx => (interior_subset hx : ∀ z, proj d z = proj d x → z ∈ G) x rfl

private theorem cylinders_monotone (G : Set (ℕ → PrimeTorus)) :
    Monotone (fun d => proj d ⁻¹' goodPrefix G d) := by
  intro d e hde x hx
  let trim (v : Fin (e + 1) → PrimeTorus) (i : Fin (d + 1)) : PrimeTorus :=
    v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hde)⟩
  have ht : Continuous trim := continuous_pi fun _ => continuous_apply _
  have hs : trim ⁻¹' goodPrefix G d ⊆ {v | ∀ z, proj e z = v → z ∈ G} := by
    intro v hv z he
    apply cylinder_subset G d
    change trim (proj e z) ∈ goodPrefix G d
    change trim v ∈ goodPrefix G d at hv
    rw [he]
    exact hv
  exact interior_maximal hs (isOpen_interior.preimage ht) (show trim (proj e x) ∈
    goodPrefix G d from hx)

private theorem open_eq_union_cylinders {G : Set (ℕ → PrimeTorus)} (hG : IsOpen G) :
    G = ⋃ d, proj d ⁻¹' goodPrefix G d := by
  classical
  apply Subset.antisymm _ (iUnion_subset (cylinder_subset G))
  intro x hx
  have hB := isTopologicalBasis_pi (X := fun _ : ℕ => PrimeTorus) (fun _ => isTopologicalBasis_opens)
  obtain ⟨_, ⟨U, s, ho, rfl⟩, hxs, hsub⟩ := hB.exists_subset_of_mem_open hx hG
  let d := s.sup id
  have bound (i : s) : i.val < d + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let V : Set (Fin (d + 1) → PrimeTorus) :=
    ⋂ i : s, (fun v => v ⟨i.val, bound i⟩) ⁻¹' U i.val
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    (show IsOpen (U i.val) from ho i.val i.property).preimage (continuous_apply _)
  have hinside : V ⊆ {v | ∀ z, proj d z = v → z ∈ G} := by
    intro v hv z he
    apply hsub
    intro i hi
    let k : s := ⟨i, hi⟩
    have hvk : v ⟨i, bound k⟩ ∈ U i := (mem_iInter.mp hv k)
    have hzk : z i = v ⟨i, bound k⟩ := congrFun he ⟨i, bound k⟩
    exact hzk.symm ▸ hvk
  apply mem_iUnion.mpr
  refine ⟨d, interior_maximal hinside hV ?_⟩
  exact mem_iInter.mpr fun i => hxs i.val i.property

/-- Weak convergence of every finite prefix implies weak convergence of the prime-torus sequences
in their countable product topology. The prescribed limit is a probability on the full product. -/
theorem tendsto_of_prefix_laws (μ : ℝ → ProbabilityMeasure (ℕ → PrimeTorus))
    (ν : ProbabilityMeasure (ℕ → PrimeTorus))
    (h : ∀ d, Tendsto (fun n => (μ n).map (continuous_proj d).measurable.aemeasurable)
      atTop (𝓝 (ν.map (continuous_proj d).measurable.aemeasurable))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  calc
    (ν : Measure (ℕ → PrimeTorus)) G = ⨆ d,
        (ν : Measure (ℕ → PrimeTorus)) (proj d ⁻¹' goodPrefix G d) := by
      conv_lhs => rw [open_eq_union_cylinders hG]
      exact (cylinders_monotone G).measure_iUnion
    _ ≤ _ := by
      apply iSup_le
      intro d
      have ho : IsOpen (goodPrefix G d) := isOpen_interior
      have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h d) ho
      simp only [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (continuous_proj d).measurable ho.measurableSet] at hl
      exact hl.trans (Filter.liminf_le_liminf
        (Eventually.of_forall fun n => measure_mono (μ := (μ n : Measure _)) (cylinder_subset G d)))

def future (j : ℕ) (r : ℕ) : PrimeTorus := phasePoint (ThreePrimeFirstGap.ordinate (j+r))

def constantPath (z : PrimeTorus) : Path := fun _ => z

theorem continuous_constantPath : Continuous constantPath := continuous_pi fun _ => continuous_id

def count (T : ℝ) := Ncount T (2*T)

theorem count_eq_difference {T : ℝ} (hT : 0 ≤ T) : count T = Ncount 0 (2*T) - Ncount 0 T := by
  have h := Ncount_add (a := 0) (b := T) (c := 2*T) hT (by linarith)
  unfold count
  omega

def empiricalPath (T : ℝ) : ProbabilityMeasure Path :=
  UniformLabels.law (count T) (fun j => future (Ncount 0 T+j))

def limitPath : ProbabilityMeasure Path := primeHaar.map continuous_constantPath.measurable.aemeasurable

theorem count_atTop : Tendsto count atTop atTop := by
  change Tendsto (fun T : ℝ => Ncount T (2*T)) atTop atTop
  simpa only [validStarts, Nat.sub_zero] using validStarts_atTop 0

/-- Restoring the last d roots of a bounded dyadic mean preserves its limit.
The restored roots may have successors beyond the top of the height window. -/
theorem restore_dyadic_mean {g : ℕ → ℝ} {L B : ℝ} (hg : ∀ j, |g j| ≤ B) (d : ℕ)
    (hblock : Tendsto (fun T => blockMean g (Ncount 0 T) (count T-d)) atTop (𝓝 L)) :
    Tendsto (fun T => blockMean g (Ncount 0 T) (count T)) atTop (𝓝 L) := by
  let a T := Ncount 0 T
  let m T := count T
  let tail (T : ℝ) := (∑ j ∈ Finset.range d, g (a T + (m T - d + j))) / (m T : ℝ)
  have hn : Tendsto m atTop atTop := count_atTop
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have htail : Tendsto tail atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hr :
      Tendsto (fun T => ((d:ℝ)*B)/(m T:ℝ)) atTop (𝓝 0))
    apply Eventually.of_forall
    intro t
    dsimp only [tail]
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ =>
      hg (a t + (m t - d+j)))).trans_eq (by simp))
  have hfrac : Tendsto (fun T => ((m T - d : ℕ):ℝ)/(m T:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop hr : Tendsto (fun T => (d:ℝ)/(m T:ℝ)) atTop (𝓝 0))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hn.eventually_ge_atTop (d+1)] with T hT
    have hm : (m T:ℝ) ≠ 0 := by exact_mod_cast (show m T ≠ 0 by omega)
    rw [Nat.cast_sub (by omega : d ≤ m T)]
    field_simp
  have h := (hfrac.mul hblock).add htail
  rw [one_mul,add_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually_ge_atTop (d+1)] with T hT
  have hm : ((m T-d : ℕ):ℝ) ≠ 0 := by exact_mod_cast (show m T-d ≠ 0 by omega)
  have hm' : (m T:ℝ) ≠ 0 := by exact_mod_cast (show m T ≠ 0 by omega)
  change ((m T-d : ℕ):ℝ)/(m T:ℝ)*blockMean g (a T) (m T-d) + tail T = blockMean g (a T) (m T)
  have he := Finset.sum_range_add (fun j => g (a T+j)) (m T-d) d
  rw [Nat.sub_add_cancel (by omega : d ≤ m T)] at he
  simp only [blockMean,tail]
  rw [he]
  field_simp [hm,hm'] <;> ring

/-- Finite cylinder test on all starting labels, with only the starting
label required to be inside the dyadic height window. -/
theorem full_dyadic_block_haar (d : ℕ) (f : C((Fin (d+1) → PrimeTorus), ℝ)) :
    Tendsto (fun T => blockMean (fun j => f (proj d (future j))) (Ncount 0 T) (count T))
      atTop (𝓝 (∫ z, f (proj d (constantPath z)) ∂primeHaar)) := by
  apply restore_dyadic_mean (B := ‖f‖) (fun j => f.norm_coe_le_norm _) d
  exact dyadic_chronological_block_haar d f

/-- The weak law of the entire raw forward trajectory in the height window.
An arbitrary fixed bounded continuous observable can use infinitely many
prime coordinates and infinitely many successive zero occurrences. -/
theorem empiricalPath_tendsto : Tendsto empiricalPath atTop (𝓝 limitPath) := by
  apply tendsto_of_prefix_laws
  intro d
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro f
  have hc := (continuous_proj d).measurable
  have ht := full_dyadic_block_haar d f.toContinuousMap
  have he : (∫ x, f x ∂(limitPath.map hc.aemeasurable)) =
      ∫ z, f (proj d (constantPath z)) ∂primeHaar := by
    calc
      _ = ∫ z, f (proj d z) ∂limitPath := integral_map hc.aemeasurable f.continuous.aestronglyMeasurable
      _ = _ := integral_map continuous_constantPath.measurable.aemeasurable
        (f.continuous.comp (continuous_proj d)).aestronglyMeasurable
  rw [he]
  apply ht.congr'
  filter_upwards [count_atTop.eventually_gt_atTop 0] with T hT
  rw [empiricalPath, UniformLabels.map_law _ _ hc]
  exact (UniformLabels.integral_law _ hT _ _ f.continuous.measurable).symm

/-- The literal single scalar mean, divided by the number of zeros in (T,2T]. -/
theorem single_observable (F : Path →ᵇ ℝ) :
    Tendsto (fun T => blockMean (fun j => F (future j)) (Ncount 0 T) (count T))
      atTop (𝓝 (∫ z, F (constantPath z) ∂primeHaar)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp empiricalPath_tendsto F
  have he : (∫ x, F x ∂limitPath) = ∫ z, F (constantPath z) ∂primeHaar :=
    integral_map continuous_constantPath.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [he] at h
  apply h.congr'
  filter_upwards [count_atTop.eventually_gt_atTop 0] with T hT
  exact UniformLabels.integral_law _ hT _ _ F.continuous.measurable

/-- In slot r read prime number r in the ordered prime sequence. -/
def separatePrimes (x : Path) : Chain := fun r => x r (orderedPrime r)

theorem continuous_separatePrimes : Continuous separatePrimes := continuous_pi fun r =>
  (continuous_apply (orderedPrime r)).comp (continuous_apply r)

theorem enumeration_haar : (primeHaar : Measure PrimeTorus).map enumerateCoordinates = productHaar := by
  have : Measure.IsMulLeftInvariant (primeHaar : Measure PrimeTorus) := by
    constructor
    intro x
    exact congrArg ProbabilityMeasure.toMeasure (primeHaar_translation x)
  exact map_eq_productHaar _ _ (continuous_pi fun i => continuous_apply (orderedPrime i))
    enumerateCoordinates_surjective

/-- A single observable of infinitely many distinct-prime slots has the
independent, uniform product integral with the requested dyadic denominator. -/
theorem independent_uniform_distinct_prime_slots (F : Chain →ᵇ ℝ) :
    Tendsto (fun T => blockMean (fun j => F (separatePrimes (future j))) (Ncount 0 T) (count T))
      atTop (𝓝 (∫ y, F y ∂productHaar)) := by
  let G := F.compContinuous (⟨separatePrimes, continuous_separatePrimes⟩ : C(Path, Chain))
  have h := single_observable G
  have he : (∫ z, G (constantPath z) ∂primeHaar) = ∫ y, F y ∂productHaar := by
    rw [← enumeration_haar]
    exact (integral_map (show Continuous enumerateCoordinates from
      continuous_pi fun i => continuous_apply (orderedPrime i)).measurable.aemeasurable
      F.continuous.aestronglyMeasurable).symm
  rw [he] at h
  exact h

/-- The positive chord energy uses exactly the same dyadic denominator as the
infinite-path result, including the final starting root in the window. -/
theorem positive_pair_energy_all_starts (p q : Nat.Primes) :
    Tendsto (fun T => blockMean (fun j => ConsecutivePositivePrimeEnergy.energy
      (Real.log (p:ℕ)) (Real.log (q:ℕ)) (ThreePrimeFirstGap.ordinate j)
      (ThreePrimeFirstGap.ordinate (j+1))) (Ncount 0 T) (count T)) atTop (𝓝 2) := by
  apply restore_dyadic_mean (B := 4) _ 1
  · exact ConsecutivePositivePrimeEnergy.dyadic_positive_prime_energy_tendsto_two p q
  · intro j
    rw [abs_of_nonneg (ConsecutivePositivePrimeEnergy.energy_bounds ..).1]
    exact (ConsecutivePositivePrimeEnergy.energy_bounds ..).2

#print axioms positive_pair_energy_all_starts
#print axioms empiricalPath_tendsto
#print axioms independent_uniform_distinct_prime_slots
end RiemannResearch.Analysis.InfiniteDyadicPrimePath
