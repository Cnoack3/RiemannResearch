import RiemannResearch.RH.PrimePhaseCRT
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windows of the modular prime-phase coordinate

Christian Noack proposed using modular windows. The period of the first
coordinate of `PrimePhaseCRT.modularMap p q` defines a partition of the
physical height line. We use open-left, closed-right windows so that
differences of inclusive prefixes count their occurrences. Keeping the
integer window index makes the local coordinate a lifted height.
-/

noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.RH.PrimePhaseCRT

theorem primePeriod_pos {p : ℕ} (hp : p.Prime) : 0 < primePeriod p :=
  div_pos (by positivity) (Real.log_pos (by exact_mod_cast hp.one_lt))

/-- Physical height of an endpoint of a translated period lattice. -/
def endpoint (p : ℕ) (o : ℝ) (k : ℤ) : ℝ := o + k * primePeriod p

/-- The cell whose right endpoint has index `k`. -/
def periodWindow (p : ℕ) (o : ℝ) (k : ℤ) : Set ℝ :=
  Ioc (endpoint p o (k - 1)) (endpoint p o k)

theorem mem_periodWindow_iff {p : ℕ} (hp : p.Prime) (o t : ℝ) (k : ℤ) :
    t ∈ periodWindow p o k ↔ ⌈(t - o) / primePeriod p⌉ = k := by
  have h := primePeriod_pos hp
  rw [Int.ceil_eq_iff, lt_div_iff₀ h, div_le_iff₀ h]
  simp only [periodWindow, endpoint, mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- All of the real height line is covered, with unique ownership of each boundary. -/
theorem existsUnique_periodWindow {p : ℕ} (hp : p.Prime) (o t : ℝ) :
    ∃! k : ℤ, t ∈ periodWindow p o k :=
  ⟨⌈(t - o) / primePeriod p⌉, (mem_periodWindow_iff hp o t _).mpr rfl,
    fun _ hk => ((mem_periodWindow_iff hp o t _).mp hk).symm⟩

theorem modularMap_fst_eq_iff (p q : ℕ) (t u : ℝ) :
    (modularMap p q t).1 = (modularMap p q u).1 ↔ ∃ m : ℤ, (m : ℝ) * primePeriod p = t - u := by
  change (↑t : ℝ ⧸ periodSubgroup p) = ↑u ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, periodSubgroup, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]

/-- A single residue of the modular map decodes height within a known window. -/
theorem modularMap_fst_injOn {p : ℕ} (hp : p.Prime) (q : ℕ) (o : ℝ) (k : ℤ) :
    Set.InjOn (fun t => (modularMap p q t).1) (periodWindow p o k) := by
  intro t ht u hu he
  obtain ⟨m, hm⟩ := (modularMap_fst_eq_iff _ _ _ _).mp he
  have hL := primePeriod_pos hp
  simp only [periodWindow, mem_Ioc, endpoint, Int.cast_sub, Int.cast_one] at ht hu
  have hlt : (m : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ hL.le
    rw [hm, one_mul]
    linarith [ht.2, hu.1]
  have hgt : (-1 : ℝ) < m := by
    apply lt_of_mul_lt_mul_right _ hL.le
    rw [hm, neg_one_mul]
    linarith [ht.1, hu.2]
  have h₁ : m < 1 := by exact_mod_cast hlt
  have h₂ : -1 < m := by exact_mod_cast hgt
  rw [show m = 0 by omega, Int.cast_zero, zero_mul] at hm
  exact sub_eq_zero.mp hm.symm

/-- Every height has exactly one representative in any chosen modular window. -/
theorem existsUnique_modular_lift {p : ℕ} (hp : p.Prime) (q : ℕ) (o : ℝ) (k : ℤ) (t : ℝ) :
    ∃! u, u ∈ periodWindow p o k ∧ (modularMap p q u).1 = (modularMap p q t).1 := by
  obtain ⟨j, hj, _⟩ := existsUnique_periodWindow hp o t
  let u := t + (↑(k - j) : ℝ) * primePeriod p
  have hu : u ∈ periodWindow p o k := by
    simp only [u, periodWindow, endpoint, mem_Ioc, Int.cast_sub, Int.cast_one] at hj ⊢
    constructor <;> linarith [hj.1, hj.2]
  have he : (modularMap p q u).1 = (modularMap p q t).1 :=
    (modularMap_fst_eq_iff p q u t).mpr ⟨k - j, by dsimp [u]; ring⟩
  exact ⟨u, ⟨hu, he⟩, fun _ hv => modularMap_fst_injOn hp q o k hv.1 hu (hv.2.trans he.symm)⟩

theorem exists_endpoint_ge {p : ℕ} (hp : p.Prime) (o t : ℝ) :
    ∃ n : ℕ, t ≤ endpoint p o n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - o) / primePeriod p)
  have h := (div_lt_iff₀ (primePeriod_pos hp)).mp hn
  refine ⟨n, ?_⟩
  simp only [endpoint, Int.cast_natCast]
  linarith

/-- Complete windows before the window containing `t`, followed by the partial window.
At the initial endpoint the partial window has length zero. -/
def precedingWindows (p : ℕ) (o t : ℝ) : ℕ := (⌈(t - o) / primePeriod p⌉ - 1).toNat

theorem mem_current_window {p : ℕ} (hp : p.Prime) {o t : ℝ} (ht : o < t) :
    t ∈ periodWindow p o ((precedingWindows p o t : ℤ) + 1) := by
  apply (mem_periodWindow_iff hp o t _).mpr
  have hpos : 0 < (t - o) / primePeriod p := div_pos (sub_pos.mpr ht) (primePeriod_pos hp)
  have hceil : 0 < ⌈(t - o) / primePeriod p⌉ := Int.ceil_pos.mpr hpos
  unfold precedingWindows
  omega

/-- Signed increments built from a common prefix have the same reading at both
sides of every shared endpoint. -/
def windowIncrementSum (p : ℕ) (o : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  let n := precedingWindows p o t
  let z := fun k : ℕ => F (endpoint p o k)
  (∑ k ∈ Finset.range n, (z (k + 1) - z k)) + (F t - z n)

theorem windowIncrementSum_eq (p : ℕ) (o : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    windowIncrementSum p o F t = F t - F o := by
  let n := precedingWindows p o t
  let z := fun k : ℕ => F (endpoint p o k)
  change (∑ k ∈ Finset.range n, (z (k + 1) - z k)) + (F t - z n) = _
  rw [Finset.sum_range_sub]
  have hz : z 0 = F o := by simp [z, endpoint]
  rw [hz]
  abel

end RiemannResearch.RH.PrimePhaseCRT
