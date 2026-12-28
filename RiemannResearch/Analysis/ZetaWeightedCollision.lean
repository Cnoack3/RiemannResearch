import RiemannResearch.Analysis.WeightedCollision
import RiemannResearch.Analysis.CompanionPoisson
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A single decreasing energy for the entire zeta multiset
Source: *Prime powers, zeta ordinates and the twin-prime surplus*, pp. 11, 31.
We index every copy of every nontrivial zero and include both signs.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology
namespace RiemannResearch.Analysis.ZetaWeightedCollision
open WeightedCollision ActualZeroOrdinate

abbrev Occ := Σ ρ : NontrivialZero, Fin (zeroMult ρ.val)

def height (i : Occ) := i.1.val.im

def test := energy height (fun i => weight (height i))

theorem summable (rh : RiemannHypothesis) :
    Summable (fun i : Occ => (1 + height i ^ 2)⁻¹) := by
  refine (summable_sigma_of_nonneg (fun i : Occ =>
    show 0 ≤ (1 + height i ^ 2)⁻¹ by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [height, CompanionPoisson.pulse, tsum_fintype, Finset.sum_const,
    nsmul_eq_mul, one_div] using
      (CompanionPoisson.full_sum rh (q := 1) (by norm_num)).summable

theorem height_injective_iff (rh : RiemannHypothesis) :
    Function.Injective height ↔ ∀ ρ : NontrivialZero, zeroMult ρ.val = 1 := by
  constructor
  · intro h ρ
    have hmin : 1 ≤ zeroMult ρ.val := by exact_mod_cast CompanionPoisson.mult_ge_one ρ
    by_contra hn
    have hbig : 1 < zeroMult ρ.val := by omega
    let a : Fin (zeroMult ρ.val) := ⟨0, hmin⟩
    let b : Fin (zeroMult ρ.val) := ⟨1, hbig⟩
    have he : (Sigma.mk ρ a : Occ) = Sigma.mk ρ b := h rfl
    have hc : 0 = (1 : ℕ) := congrArg (fun i : Occ => i.2.val) he
    omega
  · rintro h ⟨ρ, i⟩ ⟨τ, j⟩ he
    have eq : ρ = τ := Subtype.ext (Complex.ext
      ((RH_implies_on_line rh ρ.property).trans (RH_implies_on_line rh τ.property).symm) he)
    subst τ
    have hij : i = j := Fin.ext (by have := h ρ; omega)
    rw [hij]

theorem decreasing (rh : RiemannHypothesis) : Antitone test :=
  energy_antitone height (fun i => weight_pos (height i)) (weight_summable (summable rh))

theorem zeta_simple_iff (rh : RiemannHypothesis) :
    (∀ ρ : NontrivialZero, zeroMult ρ.val = 1) ↔ Tendsto test atTop (𝓝 0) :=
  (height_injective_iff rh).symm.trans
    (simple_iff height (fun i => weight_pos (height i)) (weight_summable (summable rh)))

end RiemannResearch.Analysis.ZetaWeightedCollision
