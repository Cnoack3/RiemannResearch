import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinSquare
import RiemannResearch.Analysis.CompositeMellinZero
import RiemannResearch.Analysis.CompositeMellinSquareError
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity

/-!
# The prime-square packet and the trace in each residue class

Source: the user's width-zero argument. The power is quadratic, so additivity
across residue classes requires the vanishing of the mixed terms.
-/

noncomputable section
open Finset Zeta23 Filter

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace ActualZeroOrdinate ZeroOrdinate

private theorem twin_imbalance {X n : ℕ} (h : n ∈ twinSites X) : imbalance n = 0 := by
  obtain ⟨_, hp, hq⟩ := mem_filter.mp h
  simp [imbalance, CalibratedTwins.indicator, hp, hq]

/-- At n = p² − 2 the surviving phase has frequency log (p² / (p² − 2)). -/
theorem square_packet {X : ℕ} (hx : 6 ≤ X) (t : ℝ) :
    packet (screened X 0) imbalance t = ∑ n ∈ squareStarts X, ZeroOrdinate.phase (freq n) t := by
  rw [packet, screened_zero_union hx, sum_union (squareStarts_disjoint X)]
  have ht : ∑ n ∈ twinSites X, (imbalance n : ℂ) * ZeroOrdinate.phase (freq n) t = 0 :=
    sum_eq_zero fun n h => by simp [twin_imbalance h]
  rw [ht, zero_add]
  exact sum_congr rfl fun n h => by simp [squareStarts_imbalance hx h]

/-- A root index set defined without subtracting a twin set. -/
def packetRoots (X : ℕ) : Finset ℕ :=
  (Ioc 3 (Nat.sqrt (2 * X + 2))).filter fun p =>
    p.Prime ∧ (p ^ 2 - 2).Prime ∧ X < p ^ 2 - 2

theorem packet_by_roots {X : ℕ} (hx : 6 ≤ X) (t : ℝ) :
    packet (screened X 0) imbalance t =
      ∑ p ∈ packetRoots X, ZeroOrdinate.phase (freq (p ^ 2 - 2)) t := by
  rw [square_packet hx]
  symm
  have hb (p : ℕ) (hp : p ∈ packetRoots X) :
      p ^ 2 - 2 ∈ squareStarts X ∧ (p ^ 2 - 2) + 2 = p ^ 2 := by
    obtain ⟨hi, hpr, hq, hl⟩ := mem_filter.mp hp
    obtain ⟨hg, hu⟩ := mem_Ioc.mp hi
    have hpu := Nat.le_sqrt.mp hu
    rw [← pow_two] at hpu
    exact ⟨(mem_squareStarts hx).mpr ⟨hl, by omega, hq, p, hpr, hg, by omega⟩, by omega⟩
  refine sum_bij (fun p _ => p ^ 2 - 2) (fun p hp => (hb p hp).1) ?_ ?_ (fun _ _ => rfl)
  · intro p hp q hq he
    have e : p ^ 2 = q ^ 2 := by rw [← (hb p hp).2, ← (hb q hq).2, he]
    exact Nat.pow_left_injective (by decide) e
  · intro n hn
    obtain ⟨hl, hu, hpr, p, hp, hg, he⟩ := (mem_squareStarts hx).mp hn
    have heq : p ^ 2 - 2 = n := by omega
    have hpu : p ≤ Nat.sqrt (2 * X + 2) := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hg, hpu⟩, hp, heq.symm ▸ hpr, by omega⟩, heq⟩

theorem square_packet_zero {X : ℕ} (hx : 6 ≤ X) :
    packet (screened X 0) imbalance 0 = ((squareStarts X).card : ℂ) := by
  rw [square_packet hx]
  simp [ZeroOrdinate.phase]

/-- The full signed off-diagonal error. The diagonal entries of cross are zero. -/
theorem square_trace_exact {X : ℕ} (hx : 6 ≤ X) {T : ℝ} (hn : 0 < Ncount 0 T) :
    screenedTrace X 0 T = ((twinSites X).card : ℝ) -
      (∑ n ∈ squareStarts X, ∑ m ∈ squareStarts X, cross T n m) / (Ncount 0 T : ℝ) := by
  have he : powerSum (screened X 0) imbalance T =
      powerSum (squareStarts X) (fun _ => 1) T := by
    unfold powerSum
    refine sum_congr rfl fun i _ => ?_
    rw [square_packet hx]
    simp [packet]
  have hN : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  rw [screenedTrace, he, power_identity, add_div, mul_div_cancel_left₀ _ hN,
    screened_zero_union hx, card_union_of_disjoint (squareStarts_disjoint X), Nat.cast_add]
  simp only [SilentPrimeTrace.residual, one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul]
  ring

def classSites (s : Finset ℕ) (r : ℕ) : Finset ℕ := s.filter fun n => n % 24 = r

def classTrace (X r : ℕ) (T : ℝ) : ℝ :=
  ((classSites (screened X 0) r).card : ℝ) -
    powerSum (classSites (screened X 0) r) imbalance T / (Ncount 0 T : ℝ)

theorem class_packet {X : ℕ} (hx : 6 ≤ X) (r : ℕ) (t : ℝ) :
    packet (classSites (screened X 0) r) imbalance t =
      if r = 23 then packet (screened X 0) imbalance t else 0 := by
  unfold classSites packet
  rw [sum_filter]
  by_cases hr : r = 23
  · rw [if_pos hr]
    refine sum_congr rfl fun n hn => ?_
    rw [screened_zero_union hx] at hn
    rcases mem_union.mp hn with h | h
    · simp [twin_imbalance h]
    · rw [if_pos ((squareStarts_mod hx h).trans hr.symm)]
  · rw [if_neg hr]
    apply sum_eq_zero
    intro n hn
    rw [screened_zero_union hx] at hn
    rcases mem_union.mp hn with h | h
    · simp [twin_imbalance h]
    · rw [if_neg (show n % 24 ≠ r from fun e => hr (e.symm.trans (squareStarts_mod hx h)))]

theorem class_power {X : ℕ} (hx : 6 ≤ X) (r : ℕ) (T : ℝ) :
    powerSum (classSites (screened X 0) r) imbalance T =
      if r = 23 then powerSum (screened X 0) imbalance T else 0 := by
  by_cases hr : r = 23 <;> simp [powerSum, class_packet hx, hr]

/-- Exact at every height in the clean classes, including empty cutoffs. -/
theorem class_trace_clean {X r : ℕ} (hx : 6 ≤ X) (hr : r ≠ 23) (T : ℝ) :
    classTrace X r T = ((classSites (twinSites X) r).card : ℝ) := by
  have he : classSites (screened X 0) r = classSites (twinSites X) r := by
    ext n
    rw [classSites, classSites, mem_filter, mem_filter, screened_zero_union hx, mem_union]
    constructor
    · rintro ⟨ht | hs, h⟩
      · exact ⟨ht, h⟩
      · exact (hr (h.symm.trans (squareStarts_mod hx hs))).elim
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  rw [classTrace, class_power hx, if_neg hr, zero_div, sub_zero, he]

private theorem class_card_sum (s : Finset ℕ) :
    (∑ r ∈ range 24, ((classSites s r).card : ℝ)) = (s.card : ℝ) := by
  calc
    _ = ∑ r ∈ range 24, ∑ n ∈ s, if n % 24 = r then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, classSites]
    _ = _ := by
      rw [sum_comm]
      have h (n : ℕ) : n % 24 < 24 := Nat.mod_lt _ (by decide)
      simp [h]

theorem screened_trace_classes {X : ℕ} (hx : 6 ≤ X) (T : ℝ) :
    (∑ r ∈ range 24, classTrace X r T) = screenedTrace X 0 T := by
  simp only [classTrace, sum_sub_distrib, class_card_sum, ← sum_div, class_power hx]
  rw [sum_ite_eq', if_pos (by decide : 23 ∈ range 24), screenedTrace]

/-- The signed error in class 23 is exactly the full trace error. -/
theorem class_trace_23 {X : ℕ} (hx : 6 ≤ X) (T : ℝ) :
    classTrace X 23 T - ((classSites (twinSites X) 23).card : ℝ) =
      screenedTrace X 0 T - ((twinSites X).card : ℝ) := by
  rw [← screened_trace_classes hx, ← class_card_sum (twinSites X), ← sum_sub_distrib]
  symm
  exact sum_eq_single_of_mem 23 (by decide) fun r _ hr => by rw [class_trace_clean hx hr, sub_self]

/-- The same eventual bound holds simultaneously in every residue class. -/
theorem class_trace_error :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ,
      |classTrace X r (height X) - ((classSites (twinSites X) r).card : ℝ)| ≤
        36 * Real.log 4 ^ 2 / ((X : ℝ) * Real.log X ^ 2) := by
  filter_upwards [screened_zero_error, eventually_ge_atTop 6] with X he hx
  intro r
  by_cases hr : r = 23
  · rw [hr, class_trace_23 hx]
    exact he
  rw [class_trace_clean hx hr, sub_self, abs_zero]
  positivity

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.packet_by_roots,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_packet,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_trace_exact,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.screened_trace_classes,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.class_trace_clean,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.class_trace_23,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.class_trace_error] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
