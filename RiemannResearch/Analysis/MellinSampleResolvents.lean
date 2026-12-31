import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resolvent density for the fixed-width Cauchy readings

An alternative to the pointwise argument bound on p. 7 of
*Mellin sampling at zeta ordinates*. On the compact coordinate
x = 1/(1+t²), varying the Cauchy width generates 1/(1+s x).
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleCauchy

def coord : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

def resolvent (s : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun x => 1 / (1 + s.val*x.val), continuous_const.div
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (fun x => (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg s.property.1 x.property.1)).ne')⟩

def basisSpace := Submodule.span ℝ (range resolvent)

theorem basis_mem (s : unitInterval) : resolvent s ∈ basisSpace :=
  Submodule.subset_span (mem_range_self s)

theorem basis_one : (1 : C(unitInterval, ℝ)) ∈ basisSpace := by
  have he : resolvent 0 = 1 := by ext; simp [resolvent]
  rw [← he]
  exact basis_mem _

theorem coord_mul_basis {s : unitInterval} (hs : 0 < s.val) :
    coord * resolvent s ∈ basisSpace := by
  have he : coord * resolvent s = s.val⁻¹ • (1 - resolvent s) := by
    ext x
    change x.val * (1 / (1 + s.val * x.val)) =
      s.val⁻¹ * (1 - 1 / (1 + s.val*x.val))
    have h := x.property.1
    field_simp
    ring
  rw [he]
  exact basisSpace.smul_mem _ (basisSpace.sub_mem basis_one (basis_mem s))

theorem coord_mem : coord ∈ basisSpace.topologicalClosure := by
  change coord ∈ closure (basisSpace : Set C(unitInterval,ℝ))
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let s : unitInterval :=
    ⟨min (ε/2) 1, (lt_min (half_pos hε) one_pos).le, min_le_right _ _⟩
  have hs : 0 < s.val := lt_min (half_pos hε) one_pos
  refine ⟨coord * resolvent s, coord_mul_basis hs, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show s.val < ε by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  apply (ContinuousMap.norm_le _ hs.le).mpr
  intro x
  rw [Real.norm_eq_abs]
  change |x.val - x.val * (1 / (1 + s.val*x.val))| ≤ s.val
  have hx := x.property.1
  have hx' := x.property.2
  have hd : 0 < 1 + s.val*x.val := by positivity
  rw [show x.val - x.val * (1 / (1 + s.val*x.val)) =
        s.val * x.val^2 / (1 + s.val*x.val) by field_simp; ring, abs_div, abs_of_pos hd,
    div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [mul_nonneg hs.le (sq_nonneg x.val),
    mul_nonneg (sq_nonneg s.val) hx, mul_le_mul_of_nonneg_left (show x.val^2 ≤ 1 by
      nlinarith) hs.le]

theorem coord_invariant (g : C(unitInterval, ℝ)) (hg : g ∈ basisSpace.topologicalClosure) :
    coord * g ∈ basisSpace.topologicalClosure := by
  let V := basisSpace.topologicalClosure
  let S : Set C(unitInterval, ℝ) := {f | coord*f ∈ V}
  have hs : IsClosed S :=
    basisSpace.isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)
  refine closure_minimal (s := (basisSpace : Set C(unitInterval, ℝ))) ?_ hs hg
  intro f hf
  change coord * f ∈ V
  change f ∈ Submodule.span ℝ (range resolvent) at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s,rfl⟩ := hg
    rcases s.property.1.eq_or_lt with h | h
    · have he : resolvent s = 1 := by ext; simp [resolvent, ← h]
      rw [he, mul_one]
      exact coord_mem
    · exact basisSpace.le_topologicalClosure (coord_mul_basis h)
  | zero => rw [mul_zero]; exact V.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact V.smul_mem c hx

theorem resolvent_dense : Dense (basisSpace : Set C(unitInterval, ℝ)) := by
  let V := basisSpace.topologicalClosure
  let p := fun f : C(unitInterval, ℝ) => ∀ g ∈ V, f * g ∈ V
  have hid : p coord := coord_invariant
  have hstar : p (star coord) := by
    have he : star coord = coord := by ext; simp
    rwa [he]
  intro f
  have hp : p f := by
    apply ContinuousMap.induction_on_of_compact (p := p) _ hid hstar _ _ _ f
    · intro r g hg
      have he : ContinuousMap.const unitInterval r * g = r • g := by ext; rfl
      rw [he]
      exact V.smul_mem r hg
    · intro x y hx hy g hg
      rw [add_mul]
      exact V.add_mem (hx g hg) (hy g hg)
    · intro x y hx hy g hg
      rw [mul_assoc]
      exact hx _ (hy _ hg)
    · intro x hx g hg
      have hc : IsClosed {z : C(unitInterval, ℝ) | z*g ∈ V} :=
        basisSpace.isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)
      exact hc.mem_of_frequently_of_tendsto (hx.mono fun z hz => hz g hg) tendsto_id
  have ho : (1 : C(unitInterval,ℝ)) ∈ V := basisSpace.le_topologicalClosure basis_one
  change f ∈ V
  simpa only [mul_one] using hp 1 ho

end RiemannResearch.Analysis.MellinSampleCauchy
