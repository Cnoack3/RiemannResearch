import RiemannResearch.Analysis.FZFejerCompression
import Mathlib.Tactic

/-!
# The phase-local theorem from any fixed positive logarithmic bandwidth

At most S^(2παδ) is needed for the multiplicative frequency when
the block size is the ceiling of δ log S.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- No cost is imposed on separate Fourier coefficients, including exact resonances. -/
def ShortTwists (α δ l u : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop, ∃ X : ℕ,
    1 < X ∧ l * Real.log S ≤ Real.log X ∧ Real.log X ≤ u * Real.log S ∧
    ∀ v : ℝ, twistBlock α S X v ⌈δ * Real.log S⌉₊ 0 ≤
      (⌈δ * Real.log S⌉₊ : ℝ) * (B*S)

theorem short_block_cover {α δ S : ℝ} (ha : 0 < α) (hd : 0 < δ) (hs : 1 ≤ S) :
    ⌈10 * Real.log S / twistRate α⌉ ≤
      (⌈(10/twistRate α)/δ⌉₊ : ℤ) * (⌈δ * Real.log S⌉₊ : ℤ) := by
  apply Int.ceil_le.mpr
  push_cast
  have hk : 0 < twistRate α := by unfold twistRate; positivity
  have hl := Real.log_nonneg hs
  refine le_trans ?_ (mul_le_mul (Nat.le_ceil ((10/twistRate α)/δ)) (Nat.le_ceil (δ*Real.log S))
    (by positivity) (by positivity))
  field_simp
  exact le_rfl

theorem short_frequency {α δ S : ℝ} (ha : 0 < α) {i j : ℕ}
    (hi : i ∈ Finset.range ⌈δ * Real.log S⌉₊) (hj : j ∈ Finset.range ⌈δ * Real.log S⌉₊)
    (hs : 1 < S) :
    Real.exp (2 * π * α * |(j:ℝ)-i|) < S ^ (2 * π * α * δ) := by
  have hi' := Nat.lt_ceil.mp (Finset.mem_range.mp hi)
  have hj' := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
  have hh : |(j:ℝ)-i| < δ * Real.log S :=
    abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hs), Real.exp_lt_exp]
  exact (mul_lt_mul_of_pos_left hh (by positivity : 0 < 2 * π * α)).trans_eq (by ring)


theorem signed_of_short {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ) (hu : u ≤ 1 / 2)
    (h : ShortTwists α δ l u) : SignedTwists α l u := by
  obtain ⟨B,hb,hB⟩ := h
  obtain ⟨A,ha',hA⟩ := trace_compression ha
  let r := ⌈(10/twistRate α)/δ⌉₊
  refine ⟨(2*(r:ℝ)+1)*B+A, by positivity, ?_⟩
  filter_upwards [hB, eventually_ge_atTop (2 : ℝ)] with S hS hs
  obtain ⟨X,hx,hl,hX,he⟩ := hS
  have hs' : 1 < S := by linarith
  have hl' := Real.log_pos hs'
  have hh : (X : ℝ)^2 ≤ S := by
    have hx' : 0 < (X : ℝ) := by exact_mod_cast zero_lt_one.trans hx
    apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    nlinarith
  let M := ⌈δ * Real.log S⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  refine ⟨X,hx,hl,hX,fun v => ?_⟩
  have h1 := (hA hs hx hh v r M (short_block_cover ha hd hs'.le)).trans
    (mul_le_mul_of_nonneg_left (he v) (by positivity))
  have h2 : (twistTrace α S X v).re - A ≤ (2*(r:ℝ)+1)*B*S := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by exact_mod_cast hm)
    exact h1.trans_eq (by unfold M; ring)
  nlinarith

theorem phaseSelberg_of_short {α δ l u v w b W : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hu : u < v) (hu' : u ≤ 1 / 2) (hw : w ≤ 1 / 2) (hW : 0 ≤ W) (hb : 0 ≤ b)
    (hb' : b < 1) (hl : b < 2 * l) (h1 : ShortTwists α δ l u) (h2 : ShortTwists α δ v w) :
    PhaseSelberg α W b :=
  phaseSelberg_of_signed ha hu (by linarith) (by linarith) hW hb hb' hl
    (signed_of_short ha hd hu' h1) (signed_of_short ha hd hw h2)

#print axioms phaseSelberg_of_short


end RiemannResearch.Analysis.FZInterval
