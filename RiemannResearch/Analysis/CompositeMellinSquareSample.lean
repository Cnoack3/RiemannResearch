import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinSquarePacket
import RiemannResearch.Analysis.CompositeMellinSquare
import RiemannResearch.Analysis.CompositeMellinZero
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinJointNeighbours
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Recovering the width-zero count from a single sample

The one-sign packet is coherent at low height. The ceiling of its real
part recovers the number of prime-square starts. This is a different
readout from the linear subtraction of the mean square in screenedTrace.
-/

noncomputable section
open Finset Filter Zeta23

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace ZeroOrdinate ActualZeroOrdinate

theorem square_sample_loss {X : ℕ} (hx : 6 ≤ X) (t : ℝ) :
    ((squareStarts X).card : ℝ) - (packet (screened X 0) imbalance t).re =
      ∑ n ∈ squareStarts X, (1 - Real.cos (freq n * t)) := by
  rw [square_packet hx, Complex.re_sum, sum_sub_distrib]
  simp only [ZeroOrdinate.phase, Complex.exp_ofReal_mul_I_re, sum_const, nsmul_eq_mul, mul_one]

private theorem sample_freq_bounds {X n : ℕ} (hx : 6 ≤ X) (hn : X < n) :
    0 ≤ freq n ∧ freq n ≤ 2 / (X : ℝ) := by
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxn : (X : ℝ) < n := by exact_mod_cast hn
  have hn0 := hx0.trans hxn
  unfold freq
  constructor
  · exact Real.log_nonneg ((one_le_div hn0).mpr (by linarith))
  calc
    _ ≤ ((n : ℝ) + 2) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 2 / (n : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hx0 hxn.le

/-- At low height every off-diagonal term of the original power is nonnegative. -/
theorem square_trace_le_count {X : ℕ} (hx : 6 ≤ X) {T : ℝ} (hn : 0 < Ncount 0 T)
    (ht : T ≤ Real.pi * X / 4) :
    screenedTrace X 0 T ≤ ((twinSites X).card : ℝ) := by
  rw [square_trace_exact hx hn]
  refine sub_le_self _ (div_nonneg (sum_nonneg fun n hn' =>
    sum_nonneg fun m hm => ?_) (Nat.cast_nonneg _))
  by_cases he : n = m
  · subst m
    simp [cross]
  rw [cross, if_neg he, sub_zero, ordinateSum, sum_eq_copies, Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  have hi : 0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h (j : ℕ) (hj : j ∈ squareStarts X) :
      0 ≤ freq j * copyOrdinate T i ∧ freq j * copyOrdinate T i ≤ Real.pi / 2 := by
    obtain ⟨hl, hu⟩ := sample_freq_bounds hx ((mem_squareStarts hx).mp hj).1
    refine ⟨mul_nonneg hl hi.1.le, ?_⟩
    exact (mul_le_mul hu (hi.2.trans ht) hi.1.le (by positivity)).trans_eq
      (by field_simp <;> ring)
  change 0 ≤ (ZeroOrdinate.phase (freq n - freq m) (copyOrdinate T i)).re
  rw [ZeroOrdinate.phase, Complex.exp_ofReal_mul_I_re, sub_mul]
  obtain ⟨ha, hb⟩ := h n hn'
  obtain ⟨hc, hd⟩ := h m hm
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

theorem square_sample_bound {X : ℕ} (hx : 6 ≤ X) (t : ℝ) :
    0 ≤ ((squareStarts X).card : ℝ) - (packet (screened X 0) imbalance t).re ∧
    ((squareStarts X).card : ℝ) - (packet (screened X 0) imbalance t).re ≤
      2 * t ^ 2 * (squareStarts X).card / (X : ℝ) ^ 2 := by
  rw [square_sample_loss hx]
  refine ⟨sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
  calc
    _ ≤ ∑ _n ∈ squareStarts X, (2 * t ^ 2 / (X : ℝ) ^ 2) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := sample_freq_bounds hx ((mem_squareStarts hx).mp hn).1
      calc
        _ ≤ (freq n * t) ^ 2 / 2 := by
          linarith only [Real.one_sub_sq_div_two_le_cos (x := freq n * t)]
        _ = (freq n) ^ 2 * t ^ 2 / 2 := by rw [mul_pow]
        _ ≤ (2 / (X : ℝ)) ^ 2 * t ^ 2 / 2 := by gcongr
        _ = _ := by rw [div_pow]; ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- A ceiling recovers the integer even if there are no spurious starts. -/
theorem square_ceil_of_loss {M : ℕ} {a : ℝ} (hl : 0 ≤ (M : ℝ) - a)
    (hu : (M : ℝ) - a < 1) : ⌈a⌉₊ = M := by
  refine le_antisymm (Nat.ceil_le.mpr (sub_nonneg.mp hl)) ?_
  by_contra! h
  have hc : (⌈a⌉₊ : ℝ) + 1 ≤ M := by
    exact_mod_cast (show ⌈a⌉₊ + 1 ≤ M from h)
  linarith only [hc, Nat.le_ceil a, hu]

theorem square_sample_ceil {X : ℕ} (hx : 6 ≤ X) {t : ℝ}
    (ht : 2 * t ^ 2 * (squareStarts X).card / (X : ℝ) ^ 2 < 1) :
    ⌈(packet (screened X 0) imbalance t).re⌉₊ = (squareStarts X).card :=
  square_ceil_of_loss (square_sample_bound hx t).1 ((square_sample_bound hx t).2.trans_lt ht)

/-- A sufficient height test independent of both unknown counts. -/
theorem square_sample_small {X : ℕ} (hx : 6 ≤ X) {t : ℝ} (ht : 2 * t ^ 2 < X) :
    2 * t ^ 2 * (squareStarts X).card / (X : ℝ) ^ 2 < 1 := by
  have hsub : squareStarts X ⊆ Ioc X (2 * X) := by
    intro n hn
    obtain ⟨hl, hu, _⟩ := (mem_squareStarts hx).mp hn
    exact mem_Ioc.mpr ⟨hl, hu⟩
  have hc : ((squareStarts X).card : ℝ) ≤ X := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc] at h
    exact_mod_cast (show (squareStarts X).card ≤ X by omega)
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [div_lt_one (by positivity), pow_two (X : ℝ)]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * t ^ 2)).trans_lt
    (mul_lt_mul_of_pos_right ht hx0)

theorem square_sample_readout {X : ℕ} (hx : 6 ≤ X) {t : ℝ} (ht : 2 * t ^ 2 < X) :
    (screened X 0).card - ⌈(packet (screened X 0) imbalance t).re⌉₊ = (twinSites X).card := by
  rw [square_sample_ceil hx (square_sample_small hx ht), screened_zero_union hx,
    card_union_of_disjoint (squareStarts_disjoint X), Nat.add_sub_cancel]

/-- All actual occurrences at any fixed cutoff work simultaneously for large X. -/
theorem square_sample_copy (T : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ i : Copies T,
      (screened X 0).card - ⌈(packet (screened X 0) imbalance (copyOrdinate T i)).re⌉₊ =
        (twinSites X).card := by
  filter_upwards [eventually_ge_atTop 6, eventually_gt_atTop ⌈2 * T ^ 2⌉₊] with X hx hT
  intro i
  have ht : 2 * T ^ 2 < X :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hT)
  have hi : 0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2
  have hb : 2 * (copyOrdinate T i) ^ 2 ≤ 2 * T ^ 2 := by
    obtain ⟨hl, hu⟩ := hi
    gcongr
  exact square_sample_readout hx (hb.trans_lt ht)

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.square_trace_le_count,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_sample_loss,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_sample_bound,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_sample_ceil,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_sample_copy] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
