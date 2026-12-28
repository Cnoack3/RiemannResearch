import RiemannResearch.RH.ParetoPacketGreenGram
import RiemannResearch.RH.RamanujanOrdinatePhases
import RiemannResearch.RH.RamanujanFiniteIdentities
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cyclic powers grouped by exact order

The divisor decomposition of the roots of unity below connects the finite
character calculation to the Ramanujan formula. See also the proof of
`RiemannResearch.RH.Pareto.ramanujanSum_eq_primitive_powers`.
-/

namespace RiemannResearch.Analysis.AllConductorPrimorial

/-- Group the powers of a generator by exact order, retaining the term of order one. -/
theorem powers_sum_eq_primitive (f k : ℕ) (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) :
    (∑ j ∈ Finset.range f, (ζ ^ j) ^ k) =
      ∑ d ∈ f.divisors, ∑ w ∈ primitiveRoots d ℂ, w ^ k := by
  classical
  let : NeZero f := ⟨hf.ne'⟩
  have h : (Finset.range f).image (ζ ^ ·) = Polynomial.nthRootsFinset f (1 : ℂ) := by
    ext w
    rw [Finset.mem_image, Polynomial.mem_nthRootsFinset hf]
    constructor
    · rintro ⟨i, _, rfl⟩
      rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    · intro hw
      obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one hw
      exact ⟨i, Finset.mem_range.mpr hi, e⟩
  rw [← Finset.sum_image (f := fun w : ℂ ↦ w ^ k) hζ.injOn_pow, h,
    IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    Finset.sum_biUnion (fun _ _ _ _ hne ↦ IsPrimitiveRoot.disjoint hne)]

open RiemannResearch.RH.Pareto

/-- The cyclic sum is an arithmetic sum over the exact orders dividing f.
Here ramanujanSum d k uses the Möbius formula, also for d = 1. -/
theorem powers_sum_eq_ramanujan (f k : ℕ) (hf : 0 < f) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ f) :
    (∑ j ∈ Finset.range f, (ζ ^ k) ^ j) =
      ∑ d ∈ f.divisors, (ramanujanSum d k : ℂ) := by
  calc
    _ = ∑ j ∈ Finset.range f, (ζ ^ j) ^ k :=
      Finset.sum_congr rfl fun j _ => pow_right_comm ζ k j
    _ = _ := by
      rw [powers_sum_eq_primitive f k hf hζ]
      refine Finset.sum_congr rfl fun d hd => ?_
      exact (ramanujanSum_eq_primitive_powers d k (Nat.pos_of_mem_divisors hd)).symm

open Classical in
/-- Ramanujan's divisor sum selects the identity among all f-th roots.
Keeping the d = 1 term makes this valid for the trivial group. -/
theorem ramanujan_projector (f : ℕ) (hf : 0 < f) {u : ℂ} (hu : u ^ f = 1) :
    (∑ j ∈ Finset.range f, u ^ j) = if u = 1 then (f : ℂ) else 0 := by
  let : NeZero f := ⟨hf.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / f)
  have hζ : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp _ hf.ne'
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hu
  rw [← hk, powers_sum_eq_ramanujan f k hf hζ, ← Complex.ofReal_sum,
    ramanujanSum_divisor_sum f k hf]
  by_cases hd : f ∣ k
  · rw [if_pos hd, if_pos ((hζ.pow_eq_one_iff_dvd k).mpr hd), Complex.ofReal_natCast]
  · rw [if_neg hd, if_neg (mt (hζ.pow_eq_one_iff_dvd k).mp hd), Complex.ofReal_zero]

end RiemannResearch.Analysis.AllConductorPrimorial
