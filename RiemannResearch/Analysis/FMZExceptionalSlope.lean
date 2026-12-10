import RiemannResearch.Analysis.FMZEndpointArithmetic
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# Dense two-dimensional ordinate orbits admitting an unbounded critical test

For every rational r the exceptional neighborhoods may have arbitrarily small
positive radius. Each union of neighborhoods is nevertheless dense. The Baire
argument is the one used for Liouville numbers in mathlib, with exponential
radii chosen to match the critical Sobolev weight in the FMZ problem.
-/

noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZExceptionalSlope
open GeneralFrequencyFMZ FMZEndpointArithmetic ActualZeroOrdinate

/-- Angular frequencies of this direction are exactly k₀ + θ k₁. -/
def direction (θ : ℝ) : Fin 2 → ℝ := ![1 / (2 * Real.pi), θ / (2 * Real.pi)]

private def mode (r : ℚ) : Fin 2 → ℤ := ![-r.num, (r.den : ℤ)]

private lemma frequency_mode (θ : ℝ) (r : ℚ) :
    angularFrequency (direction θ) (mode r) = (r.den : ℝ) * (θ - (r : ℝ)) := by
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  simp [angularFrequency, direction, mode, Fin.sum_univ_two, Rat.cast_def]
  <;> field_simp [Real.pi_ne_zero, hd] <;> ring

private def neighborhood (j : ℕ) (r : ℚ) : Set ℝ :=
  ball (r : ℝ)
    (Real.exp (-((j : ℝ) * Real.sqrt (weight (mode r)))) / (r.den : ℝ))

private def approximable (θ : ℝ) : Prop :=
  ∀ j : ℕ, ∃ r : ℚ, θ ∈ neighborhood j r

private theorem dense_approximable :
    Dense {θ : ℝ | Irrational θ ∧ approximable θ} := by
  apply dense_of_mem_residual
  apply eventually_residual_irrational.and
  apply eventually_countable_forall.mpr
  intro j
  change {θ : ℝ | ∃ r : ℚ, θ ∈ neighborhood j r} ∈ residual ℝ
  have he : {θ : ℝ | ∃ r : ℚ, θ ∈ neighborhood j r} = ⋃ r : ℚ, neighborhood j r := by
    ext; simp
  rw [he]
  apply residual_of_dense_open
  · exact isOpen_iUnion (fun _ => isOpen_ball)
  · apply Rat.isDenseEmbedding_coe_real.dense.mono
    rintro _ ⟨r, rfl⟩
    exact mem_iUnion.2 ⟨r, mem_ball_self (div_pos (Real.exp_pos _) (by exact_mod_cast r.pos))⟩

private theorem no_bound {θ : ℝ} (hirr : Irrational θ) (ha : approximable θ) :
    ¬ ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X →
      X^2 * smallFrequencyInverseMass (angularFrequency (direction θ)) X ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨C, _, hf⟩ := exponential_floor_of_bounded_inverseMass _ hK
  obtain ⟨j, hj⟩ := exists_nat_gt C
  obtain ⟨r, hr⟩ := ha j
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hv : angularFrequency (direction θ) (mode r) ≠ 0 := by
    rw [frequency_mode]
    exact mul_ne_zero hd.ne' (sub_ne_zero.mpr (hirr.ne_rat r))
  have hW : 0 < Real.sqrt (weight (mode r)) := by unfold weight; positivity
  change dist θ (r : ℝ) < _ at hr
  rw [Real.dist_eq] at hr
  have hsmall : |angularFrequency (direction θ) (mode r)| <
      Real.exp (-((j : ℝ) * Real.sqrt (weight (mode r)))) := by
    rw [frequency_mode, abs_mul, abs_of_pos hd, mul_comm]
    exact (lt_div_iff₀ hd).1 hr
  have hexp := Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_right hj hW))
  exact (not_lt_of_ge (hf (mode r) hv)) (hsmall.trans hexp)

/-- The standard-torus orbit t ↦ t α for α = (1,θ)/(2π). -/
def slopeOrbit (θ t : ℝ) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (↑(t * direction θ 0), ↑(t * direction θ 1))

/-- Integer translates of the first coordinate give an irrational rotation in
the second coordinate, hence the full real orbit is dense in the two-torus. -/
theorem denseRange_slopeOrbit {θ : ℝ} (hirr : Irrational θ) : DenseRange (slopeOrbit θ) := by
  let Circle := AddCircle (1 : ℝ)
  have hz : DenseRange (fun n : ℤ => n • (θ : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)
  rintro ⟨a,b⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  let z : Circle := ↑(x*θ)
  let F := fun y : Circle => ((x : Circle), z + y)
  have hc : Continuous F := continuous_const.prodMk (continuous_const_add z)
  have hall (y : Circle) : F y ∈ closure (range (slopeOrbit θ)) := by
    apply hz.induction_on (p := fun y => F y ∈ closure (range (slopeOrbit θ))) y
    · exact isClosed_closure.preimage hc
    · intro n
      apply subset_closure
      refine ⟨(x+(n:ℝ)) * (2*Real.pi), ?_⟩
      have hi : ((n : ℝ) : AddCircle (1:ℝ)) = 0 := by
        rw [show (n : ℝ) = n • (1:ℝ) by simp [zsmul_eq_mul],
          AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      have h₁ : ((x + n) * (2*Real.pi)) * direction θ 0 = x+n := by
        simp [direction] <;> field_simp [Real.pi_ne_zero] <;> ring
      have h₂ : ((x + n) * (2*Real.pi)) * direction θ 1 = x*θ+n•θ := by
        simp [direction, zsmul_eq_mul] <;> field_simp [Real.pi_ne_zero] <;> ring
      change ((↑(((x+n)*(2*Real.pi)) * direction θ 0) : Circle),
        (↑(((x+n)*(2*Real.pi)) * direction θ 1) : Circle)) =
        ((x : Circle), (↑(x*θ) : Circle) + n • (θ : Circle))
      rw [h₁, h₂, AddCircle.coe_add, AddCircle.coe_add, hi, add_zero, AddCircle.coe_zsmul]
  have hz' : z + (b - z) = b := by abel
  simpa only [F, hz'] using hall (b - z)

/-- In every nonempty open interval there is an irrational slope whose dense
two-torus orbit admits a single finite-energy, height-normalized counterexample. -/
theorem exists_dense_orbit_unbounded_critical_test {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ θ ∈ U, Irrational θ ∧ DenseRange (slopeOrbit θ) ∧
      ∃ (a : (Fin 2 → ℤ) → ℂ) (T : ℕ → ℝ), Summable (FMZCriticalSobolev.energy a) ∧
        Tendsto T atTop atTop ∧ ¬ BddAbove (Set.range fun n =>
          ‖(ActualZeroOrdinate.sum (T n) (fun ρ =>
            centeredOrbitTest a (angularFrequency (direction θ)) ρ.im)) / (T n : ℂ)‖) := by
  obtain ⟨θ, ⟨hirr, ha⟩, hθ⟩ := dense_approximable.exists_mem_open hU hne
  exact ⟨θ, hθ, hirr, denseRange_slopeOrbit hirr,
    unbounded_critical_test_of_unbounded_inverse_mass _ (no_bound hirr ha)⟩

end RiemannResearch.Analysis.FMZExceptionalSlope
