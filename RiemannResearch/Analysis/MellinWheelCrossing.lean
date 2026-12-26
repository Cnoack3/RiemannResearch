import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.MellinTwinResidual
import RiemannResearch.Analysis.TwinEulerSurplus
import RiemannResearch.Analysis.GallagherCRTMean
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Wheel comparison for the signed local Gram residual

Use CRT coordinates b_p = n + 3 mod p. The two forbidden coordinates are
1 and 3. The per-cell inputs below concern single primes and all integers.
No correlation theorem is hidden in the definition of the comparison.
-/

open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.MellinTwinResidual
noncomputable section
open Gallagher CalibratedTwins TiltedPrimeOrdinate PrimeTupleCountLaws

def valid (y n : ℕ) : Prop := ∀ p : primesThrough y, ¬p.val.val ∣ n

def weight (y : ℕ) : ℝ := (period (primesThrough y) : ℝ) / slots (primesThrough y)

open Classical in
def wheel (y n : ℕ) : ℝ := if valid y n then weight y else 0

def cell (y n : ℕ) := coord (primesThrough y) (n + 3)

def good {y : ℕ} (b : Cells (primesThrough y)) := twin ⊆ allowed b 3

theorem valid_prime {p y : ℕ} (hp : p.Prime) (hy : y < p) : valid y p := by
  intro q hd
  have hle := (mem_primesThrough q.val y).mp q.property
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact q.val.property.ne_one h
  · omega

theorem good_iff (y n : ℕ) : good (cell y n) ↔ valid y n ∧ valid y (n + 2) := by
  have h₃ (p : primesThrough y) : coord (primesThrough y) 3 p = cell y n p ↔
      p.val.val ∣ n := by
    rw [Fin.ext_iff]
    change 3 ≡ n + 3 [MOD p.val.val] ↔ _
    rw [Nat.modEq_iff_dvd' (by omega : 3 ≤ n + 3), Nat.add_sub_cancel]
  have h₁ (p : primesThrough y) : coord (primesThrough y) 1 p = cell y n p ↔
      p.val.val ∣ n + 2 := by
    rw [Fin.ext_iff]
    change 1 ≡ n + 3 [MOD p.val.val] ↔ _
    rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ n + 3), show n + 3 - 1 = n + 2 by omega]
  have e : good (cell y n) ↔ 1 ∈ allowed (cell y n) 3 ∧ 3 ∈ allowed (cell y n) 3 := by
    constructor
    · intro h
      exact ⟨h (by simp [twin]), h (by simp [twin])⟩
    · rintro ⟨ha,hb⟩ i hi
      simp only [twin, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
  rw [e]
  simp only [allowed, mem_filter, Ne, h₁, h₃, valid, mem_Ioc]
  norm_num [and_comm]

open Classical in
theorem wheel_head (y : ℕ) :
    floorHead 2 y =
      (∑ b : Cells (primesThrough y), if good b then (1 : ℝ) else 0) *
        (weight y ^ 2 / period (primesThrough y)) := by
  have he : headProduct twin y = floorHead 2 y := by
    apply prod_congr rfl
    intro p _
    have hp := p.property.two_le
    have hv : (residues twin p).card = capacity 2 p := by
      by_cases h : p.val = 2
      · simp [residues, twin, capacity, h]
      · have hn : 1 % p.val ≠ 3 % p.val := by
          intro hm
          have hd : p.val ∣ 3 - 1 :=
            (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3)).mp (show 1 ≡ 3 [MOD p.val] from hm)
          have := Nat.le_of_dvd (by decide : 0 < 3 - 1) hd
          omega
        have he : capacity 2 p = 2 := min_eq_left (by omega)
        simp [residues, twin, hn, he]
    simp only [localFactor, leastFactor, hv, show twin.card = 2 by simp [twin]]
  rw [← he, headProduct_count (D := twin) (H := 3) (by decide) y, show twin.card = 2 by simp [twin]]
  unfold good weight
  rw [div_eq_mul_inv _ ((_ / _) ^ 2), ← inv_pow, inv_div, div_mul_eq_mul_div, mul_div_assoc]
  refine congrArg (fun u : ℝ => u * (((period (primesThrough y) : ℝ) / slots (primesThrough y)) ^ 2 /
    period (primesThrough y))) ?_
  apply sum_congr rfl
  intro b _
  by_cases hb : twin ⊆ allowed b 3 <;> simp only [hb, if_true, if_false]

open Classical in
def onCell (X y : ℕ) (b : Cells (primesThrough y)) :=
  (Ioc X (2 * X)).filter (fun n => cell y n = b)

def cellTerm (X y : ℕ) (b : Cells (primesThrough y)) :=
  ∑ n ∈ onCell X y b,
    (primeWeight X n * weight y + weight y * primeWeight X (n + 2) - weight y ^ 2)

open Classical in
theorem term_exact {X y : ℕ} (hy : y ≤ X) :
    singleTerm X (wheel y) =
      (∑ b : Cells (primesThrough y), if good b then cellTerm X y b else 0) / X := by
  unfold singleTerm corr
  rw [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  have hcell (b : Cells (primesThrough y)) :
      (if good b then cellTerm X y b else 0) =
        ∑ n ∈ Ioc X (2 * X), if cell y n = b then
          if good b then
            primeWeight X n * weight y + weight y * primeWeight X (n + 2) - weight y ^ 2
          else 0 else 0 := by
    by_cases h : good b
    · simp only [if_pos h, cellTerm, onCell, sum_filter]
    · simp [h]
  simp only [hcell]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single (cell y n)]
  · have hx := hy.trans_lt (mem_Ioc.mp hn).1
    have hz {k : ℕ} (h : y < k) (h' : ¬valid y k) : primeWeight X k = 0 := by
      have hp : ¬ k.Prime := fun hk => h' (valid_prime hk h)
      simp [primeWeight, CalibratedTwins.indicator, hp]
    by_cases hl : valid y n
    · by_cases hr : valid y (n + 2)
      · simp [wheel, good_iff, hl, hr, sq]
      · simp [wheel, good_iff, hl, hr, hz (by omega) hr]
    · simp [wheel, good_iff, hl, hz hx hl]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp


def mass (X y : ℕ) : ℝ := X * (weight y ^ 2 / period (primesThrough y))

/-- Only one prime at a time is counted here. The last bound counts all integers. -/
def CellBounds (X y : ℕ) : Prop :=
  ∀ b : Cells (primesThrough y), good b →
    (Real.log X - 1) * mass X y ≤ Real.log X *
      (∑ n ∈ onCell X y b, primeWeight X n * weight y) ∧
    (Real.log X - 1) * mass X y ≤ Real.log X *
      (∑ n ∈ onCell X y b, weight y * primeWeight X (n + 2)) ∧
    Real.log X * (∑ _n ∈ onCell X y b, weight y ^ 2) ≤
      (Real.log X + 1) * mass X y

theorem single_lower {X y : ℕ} (hx : 0 < X) (hy : y ≤ X) (hb : CellBounds X y) :
    (Real.log X - 3) * floorHead 2 y ≤ Real.log X * singleTerm X (wheel y) := by
  classical
  rw [term_exact hy, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < X)]
  rw [wheel_head, show (Real.log X - 3) *
      ((∑ b : Cells (primesThrough y), if good b then (1 : ℝ) else 0) *
        (weight y ^ 2 / period (primesThrough y))) * X =
      (∑ b : Cells (primesThrough y), if good b then (1 : ℝ) else 0) *
        ((Real.log X - 3) * mass X y) by unfold mass; ring, sum_mul, mul_sum]
  apply sum_le_sum
  intro b _
  by_cases h : good b
  · rw [if_pos h, if_pos h, one_mul, cellTerm, sum_sub_distrib, sum_add_distrib]
    obtain ⟨h₁,h₂,h₃⟩ := hb b h
    linarith only [h₁,h₂,h₃]
  · simp [h]

def Lower (X : ℕ) : Prop :=
  Real.log X * (floorHead 2 (logCut X) - seriesFloor 2) - 6 ≤
    Real.log X * (singleTerm X (wheel (logCut X)) - seriesFloor 2)

theorem adjusted_lower (X : ℕ) (hx : 1 < X) (hy : 2 ≤ logCut X)
    (hb : CellBounds X (logCut X)) : Lower X := by
  unfold Lower
  linarith only [single_lower (by omega) (logCut_le X) hb, head_bound hy]

def residual (m : ℕ → ℕ) (X : ℕ) : ℝ :=
  signedGram X (m X) (wheel (logCut X))

/-- A positive fraction of the finite Euler surplus suffices.
The signed lower bound is an explicit arithmetic hypothesis. -/
theorem twins_of_fraction (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X)
    (hb : ∀ᶠ X in atTop, Lower X) {η : ℝ} (hη : 0 < η) (C : ℝ)
    (hr : ∃ᶠ X : ℕ in atTop, -C ≤ Real.log X * (residual m X + seriesFloor 2 +
      (1 - η) * (floorHead 2 (logCut X) - seriesFloor 2))) : Twins := by
  rw [infinite_iff_crossing m hm (fun X => wheel (logCut X))]
  have he : ∀ᶠ X : ℕ in atTop, 1 < X ∧ Lower X ∧
      (C + 6) / η < Real.log X * (floorHead 2 (logCut X) - seriesFloor 2) :=
    (eventually_gt_atTop 1).and
      (hb.and (log_surplus_top.eventually (eventually_gt_atTop _)))
  refine (hr.and_eventually he).mono ?_
  rintro X ⟨hr',hx,hg,hs⟩
  have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
  have hu := (div_lt_iff₀ hη).mp hs
  unfold Lower at hg
  change -singleTerm X (wheel (logCut X)) < residual m X
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith only [hr',hu,hg]

theorem twins_of_signed_floor (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X)
    (hb : ∀ᶠ X in atTop, Lower X) (C : ℝ)
    (hr : ∃ᶠ X : ℕ in atTop, -C ≤ Real.log X * (residual m X + seriesFloor 2)) : Twins := by
  apply twins_of_fraction m hm hb zero_lt_one C
  simpa only [sub_self, zero_mul, add_zero] using hr

/-- Finite gain before any passage to a subsequence. -/
theorem fraction_count (m : ℕ → ℕ) {X : ℕ} (hm : m X ≤ X) (hb : Lower X)
    (η C : ℝ) (hr : -C ≤ Real.log X * (residual m X + seriesFloor 2 +
      (1 - η) * (floorHead 2 (logCut X) - seriesFloor 2))) :
    η * Real.log X * (floorHead 2 (logCut X) - seriesFloor 2) - C - 6 ≤
      Real.log X * (TwinPowerTransfer.onePair X * count (TwinPowerTransfer.block X)) := by
  rw [← signed_count hm (wheel (logCut X))]
  unfold Lower at hb
  unfold residual at hr
  linarith only [hb,hr]

/-- In the absence of any twins in the block, the residual loses the
whole Euler surplus up to the one-prime comparison error. -/
theorem empty_upper (m : ℕ → ℕ) {X : ℕ} (hm : m X ≤ X) (hb : Lower X)
    (hc : count (TwinPowerTransfer.block X) = 0) :
    Real.log X * (residual m X + seriesFloor 2) ≤
      6 - Real.log X * (floorHead 2 (logCut X) - seriesFloor 2) := by
  have h := signed_count hm (wheel (logCut X))
  rw [hc, Nat.cast_zero, mul_zero] at h
  unfold Lower at hb
  unfold residual
  linarith only [hb, congrArg (fun z : ℝ => Real.log X * z) h]

/-- The weaker aggregate estimates only involve one prime in each sum. -/
def Aggregate (X : ℕ) : Prop :=
  let g := wheel (logCut X)
  let s := floorHead 2 (logCut X)
  |corr X (primeWeight X) g - s| ≤ 2 / Real.log X ∧
  |corr X g (primeWeight X) - s| ≤ 2 / Real.log X ∧
  |corr X g g - s| ≤ 2 / Real.log X

theorem single_error {X : ℕ} (ha : Aggregate X) :
    |singleTerm X (wheel (logCut X)) - floorHead 2 (logCut X)| ≤ 6 / Real.log X := by
  obtain ⟨h₀,h₂,hg⟩ := ha
  rw [abs_le] at h₀ h₂ hg ⊢
  unfold singleTerm
  rw [show 6 / Real.log X = 3 * (2 / Real.log X) by ring]
  constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2,hg.1,hg.2]

theorem lower_of_aggregate {X : ℕ} (hx : 1 < X) (ha : Aggregate X) : Lower X := by
  have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
  have h := (abs_le.mp (single_error ha)).1
  rw [← neg_div, div_le_iff₀ hl] at h
  unfold Lower
  linarith only [h]

theorem head_limit :
    Tendsto (fun X => floorHead 2 (logCut X)) atTop (𝓝 (seriesFloor 2)) := by
  have ht : Tendsto primesThrough atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup (fun p => p.val))] with y hy
    intro p hp
    exact (mem_primesThrough p y).mpr
      ((Finset.le_sup (f := fun q : Nat.Primes => q.val) hp).trans hy)
  exact (hasProd_floor 2).comp (ht.comp logCut_top)

theorem wheel_hl_iff (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X)
    (ha : ∀ᶠ X in atTop, Aggregate X) :
    HardyLittlewood twin ↔ Tendsto (residual m) atTop (𝓝 0) := by
  apply hl_iff_zero m hm (fun X => wheel (logCut X))
  rw [twin_series_eq_floor]
  have hz : Tendsto (fun X : ℕ => 6 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₁ := head_limit.sub hz
  have h₂ := head_limit.add hz
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [ha] with X hx
    linarith only [(abs_le.mp (single_error hx)).1]
  · filter_upwards [ha] with X hx
    linarith only [(abs_le.mp (single_error hx)).2]

/-- Two placements on a sparse cell can share both marginal counts while
one has no overlap and the other has the largest possible overlap. -/
theorem cell_placements (n a b : ℕ) (hs : a + b ≤ n) :
    ∃ A B B' : Finset ℕ, A ⊆ range n ∧ B ⊆ range n ∧ B' ⊆ range n ∧
      A.card = a ∧ B.card = b ∧ B'.card = b ∧
      (A ∩ B).card = 0 ∧ (A ∩ B').card = min a b := by
  have he : range a ∩ Ico a (a + b) = ∅ := by
    ext i
    simp only [mem_inter, mem_range, mem_Ico, notMem_empty, iff_false]
    omega
  have hf : range a ∩ range b = range (min a b) := by
    ext i
    simp only [mem_inter, mem_range, lt_min_iff]
  refine ⟨range a, Ico a (a + b), range b, ?_, ?_, ?_, card_range _, ?_, card_range _, ?_, ?_⟩
  · intro i hi
    exact mem_range.mpr ((mem_range.mp hi).trans_le (by omega))
  · intro i hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hs)
  · intro i hi
    exact mem_range.mpr ((mem_range.mp hi).trans_le (by omega))
  · rw [Nat.card_Ico]
    omega
  · rw [he, card_empty]
  · rw [hf, card_range]

end
end RiemannResearch.Analysis.MellinTwinResidual

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinTwinResidual.valid_prime,
      ``RiemannResearch.Analysis.MellinTwinResidual.good_iff,
      ``RiemannResearch.Analysis.MellinTwinResidual.wheel_head,
      ``RiemannResearch.Analysis.MellinTwinResidual.term_exact,
      ``RiemannResearch.Analysis.MellinTwinResidual.single_lower,
      ``RiemannResearch.Analysis.MellinTwinResidual.adjusted_lower,
      ``RiemannResearch.Analysis.MellinTwinResidual.twins_of_fraction,
      ``RiemannResearch.Analysis.MellinTwinResidual.twins_of_signed_floor,
      ``RiemannResearch.Analysis.MellinTwinResidual.fraction_count,
      ``RiemannResearch.Analysis.MellinTwinResidual.empty_upper,
      ``RiemannResearch.Analysis.MellinTwinResidual.single_error,
      ``RiemannResearch.Analysis.MellinTwinResidual.lower_of_aggregate,
      ``RiemannResearch.Analysis.MellinTwinResidual.head_limit,
      ``RiemannResearch.Analysis.MellinTwinResidual.wheel_hl_iff,
      ``RiemannResearch.Analysis.MellinTwinResidual.cell_placements] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
