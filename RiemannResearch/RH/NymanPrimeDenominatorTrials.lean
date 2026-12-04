import RiemannResearch.RH.LegalTailNymanProjection
import RiemannResearch.RH.NymanPrimeTrialApproximation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Nyman trials with distinct prime denominators

The numerators range over the nonzero proper residues. Successive prime
denominators increase strictly, even within a single trial. Any unbounded
supply of primes gives the same closure as the continuous Nyman space.
-/

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- A finite sum with one reduced fraction per prime, all primes greater than B. -/
inductive PrimeTrial (P : Set ℕ) : ℕ → Hilbert → Prop
  | zero (B : ℕ) : PrimeTrial P B 0
  | cons {B p b : ℕ} (hpB : B < p) (hp : p ∈ P) (hprime : p.Prime)
      (hb : 0 < b) (hbp : b < p) (c : ℂ) {x : Hilbert} (hx : PrimeTrial P p x) :
      PrimeTrial P B (c • generator ((b : ℝ) / p) + x)

private theorem PrimeTrial.in_space {P : Set ℕ} {B x} (hx : PrimeTrial P B x) :
    x ∈ closedSpace := by
  induction hx with
  | zero => exact closedSpace.zero_mem
  | cons hpB hp hprime hb hbp c hx ih =>
    apply closedSpace.add_mem _ ih
    apply closedSpace.smul_mem c
    apply generator_mem_closedSpace
    have hp0 : (0 : ℝ) < _ := Nat.cast_pos.mpr hprime.pos
    exact ⟨div_pos (Nat.cast_pos.mpr hb) hp0, (div_lt_one hp0).mpr (by exact_mod_cast hbp)⟩

private theorem PrimeTrial.scale {P : Set ℕ} {B x} (hx : PrimeTrial P B x) (z : ℂ) :
    PrimeTrial P B (z • x) := by
  induction hx with
  | zero B => simpa using PrimeTrial.zero (P := P) B
  | cons hpB hp hprime hb hbp c hx ih =>
    rw [smul_add, smul_smul]
    exact PrimeTrial.cons hpB hp hprime hb hbp _ ih

private theorem PrimeTrial.append_bound {P : Set ℕ} {B x} (hx : PrimeTrial P B x) :
    ∃ M : ℕ, ∀ y, PrimeTrial P M y → PrimeTrial P B (x+y) := by
  induction hx with
  | zero B => exact ⟨B, fun y hy => by simpa using hy⟩
  | cons hpB hp hprime hb hbp c hx ih =>
    obtain ⟨M,hM⟩ := ih
    exact ⟨M, fun y hy => by
      rw [add_assoc]
      exact PrimeTrial.cons hpB hp hprime hb hbp _ (hM y hy)⟩

/-- A prime numerator grid approximates each interior parameter from below,
with mesh error strictly less than the reciprocal denominator. -/
theorem exists_prime_grid_approx {P : Set ℕ}
    (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ P, p.Prime ∧ B < p ∧ ∃ b : ℕ, 0 < b ∧ b < p ∧
      0 ≤ a - (b : ℝ)/p ∧ a - (b : ℝ)/p < 1/(p : ℝ) ∧ 1/(p : ℝ) < δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/a) (1/δ))
  obtain ⟨p,hp,hprime,hpN⟩ := hP (max N B)
  have hNr : (N : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt (le_max_left N B) hpN)
  have hpa := (div_lt_iff₀ ha.1).mp ((le_max_left _ _).trans_lt (hN.trans hNr))
  have hpd := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt (hN.trans hNr))
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
  let b := ⌊a*(p : ℝ)⌋₊
  have h0 : 0 ≤ a*(p : ℝ) := mul_nonneg ha.1.le hp0.le
  have hlo : (b : ℝ) ≤ a*p := Nat.floor_le h0
  have hhi : a*(p : ℝ) < b+1 := Nat.lt_floor_add_one _
  have hb : 0 < b := by
    by_contra! hz
    have he : b = 0 := Nat.eq_zero_of_le_zero hz
    rw [he] at hhi
    push_cast at hhi
    nlinarith
  have hbp : (b : ℝ) < p := hlo.trans_lt (by nlinarith [mul_pos (sub_pos.mpr ha.2) hp0])
  refine ⟨p,hp,hprime,(le_max_right N B).trans_lt hpN,b,hb,by exact_mod_cast hbp,?_,?_,?_⟩
  · exact sub_nonneg.mpr ((div_le_iff₀ hp0).mpr hlo)
  · apply (lt_div_iff₀ hp0).mpr
    field_simp
    linarith
  · exact (div_lt_iff₀ hp0).mpr (by linarith)

private theorem generator_mem_primeTrial_closure {P : Set ℕ}
    (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (B : ℕ) :
    generator a ∈ closure {x | PrimeTrial P B x} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (continuousAt_generator ha.1.ne') ε hε
  obtain ⟨p,hp,hprime,hpB,b,hb,hbp,hlo,hhi,hδ'⟩ := exists_prime_grid_approx hP ha B hδ
  refine ⟨generator ((b : ℝ)/p), ?_, ?_⟩
  · simpa using PrimeTrial.cons hpB hp hprime hb hbp (1 : ℂ) (PrimeTrial.zero (P := P) p)
  · rw [dist_comm]
    apply h
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.trans hδ'

/-- Equality for the closure of the trial set itself. Taking its linear span
would allow denominators to be reused when adding two trials. -/
theorem primeTrial_closure_eq_closedSpace {P : Set ℕ}
    (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p) (B : ℕ) :
    closure {x | PrimeTrial P B x} = (closedSpace : Set Hilbert) := by
  apply le_antisymm
  · exact closure_minimal (fun _ hx => hx.in_space) closedSpace_isClosed
  · let good : Submodule ℂ Hilbert := {
      carrier := {x | ∀ D : ℕ, x ∈ closure {y | PrimeTrial P D y}}
      zero_mem' := fun D => subset_closure (PrimeTrial.zero (P := P) D)
      smul_mem' := by
        intro z x hx D
        have h : ContinuousAt (fun y : Hilbert => z • y) x := (continuous_const_smul z).continuousAt
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp h ε hε
        obtain ⟨v,hv,hxv⟩ := Metric.mem_closure_iff.mp (hx D) δ hδ
        exact ⟨z • v, PrimeTrial.scale hv z, (dist_comm _ _).trans_lt
          (h (by rwa [dist_comm]))⟩
      add_mem' := by
        intro x y hx hy D
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨v,hv,hxv⟩ := Metric.mem_closure_iff.mp (hx D) (ε/2) (half_pos hε)
        obtain ⟨M,hM⟩ := PrimeTrial.append_bound hv
        obtain ⟨w,hw,hyw⟩ := Metric.mem_closure_iff.mp (hy M) (ε/2) (half_pos hε)
        exact ⟨v+w,hM _ hw,(dist_add_add_le _ _ _ _).trans_lt (by linarith)⟩ }
    have hs : Submodule.span ℂ (range fun a : Ioo (0 : ℝ) 1 => generator a) ≤ good := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩ D
      exact generator_mem_primeTrial_closure hP a.property D
    apply closure_minimal _ isClosed_closure
    intro x hx
    exact hs hx B

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- The exact best squared error with a prescribed unbounded supply of distinct
prime denominators and any lower cutoff equals the legal capacity deficit. -/
theorem primeTrial_infDist_sq {P : Set ℕ} (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    (B : ℕ) :
    Metric.infDist unitVector {x | PrimeTrial P B x} ^ 2 =
      1 - ⨆ K, normalizedLegalTailMeanCapacity K := by
  rw [← Metric.infDist_closure, primeTrial_closure_eq_closedSpace hP B,
    Metric.infDist_eq_iInf, normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection]
  simp only [dist_eq_norm]
  change (⨅ y : closedSpace, ‖unitVector - (y : Hilbert)‖) ^ 2 = _
  rw [← Submodule.starProjection_minimal (U := closedSpace) unitVector]
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection unitVector closedSpace
  rw [Submodule.starProjection_orthogonal_val, unitVector_norm] at h
  linarith

/-- Existence of the prime supply is unconditional for the full set of primes. -/
theorem allPrimes_trial_closure (B : ℕ) :
    closure {x | PrimeTrial {p | p.Prime} B x} = (closedSpace : Set Hilbert) := by
  apply primeTrial_closure_eq_closedSpace
  intro N
  obtain ⟨p,hNp,hp⟩ := Nat.exists_infinite_primes (N+1)
  exact ⟨p,hp,hp,hNp⟩

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.exists_prime_grid_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_prime_grid_approx

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeTrial_closure_eq_closedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeTrial_closure_eq_closedSpace

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeTrial_infDist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeTrial_infDist_sq

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.allPrimes_trial_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms allPrimes_trial_closure


/-- Choose proper numerators and strictly increasing primes while meeting a
uniform coefficient-weighted norm budget. -/
theorem exists_primeTrial_norm_sub_le {P : Set ℕ}
    (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    {n : ℕ} (a : Fin n → ℝ) (c : Fin n → ℂ)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (B : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ x : Hilbert, PrimeTrial P B x ∧
      ‖x - ∑ i, c i • generator (a i)‖ ≤ (∑ i, ‖c i‖)/q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let D := effectiveDenominatorCutoff q / 2
  have hD : 0 < D := div_pos (zero_lt_one.trans_le (effectiveDenominatorCutoff_ge_one hq))
    (by norm_num)
  induction n generalizing B with
  | zero =>
      refine ⟨0, PrimeTrial.zero B, ?_⟩
      simp
  | succ n ih =>
      obtain ⟨p,hp,hprime,hpB,b,hb,hbp,hlo,hhi,hδ⟩ :=
        exists_prime_grid_approx hP (ha 0) B (div_pos zero_lt_one hD)
      have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      have hpD : D < p := by
        have h := (div_lt_div_iff₀ hp0 hD).mp hδ
        simpa using h
      have hgrid := generator_rounding_norm_le_sharper
        (div_nonneg (Nat.cast_nonneg b) hp0.le) (sub_nonneg.mp hlo) (ha 0).2.le
        (by exact_mod_cast hprime.pos) hhi.le
      obtain ⟨y,hy,herr⟩ := ih (fun i => a i.succ) (fun i => c i.succ)
        (fun i => ha i.succ) p
      refine ⟨c 0 • generator ((b:ℝ)/p) + y, PrimeTrial.cons hpB hp hprime hb hbp _ hy, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_div, add_sub_add_comm, ← smul_sub]
      calc
        _ ≤ ‖c 0 • (generator ((b:ℝ)/p) - generator (a 0))‖ +
            ‖y - ∑ i : Fin n, c i.succ • generator (a i.succ)‖ := norm_add_le _ _
        _ ≤ ‖c 0‖ / q + (∑ i : Fin n, ‖c i.succ‖) / q := by
          rw [norm_smul, show ‖c 0‖ / q = ‖c 0‖ * (1/q) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (hgrid.trans (denominator_error_le_effective_sharper hq hpD.le)) (norm_nonneg _))
            herr

/-- Any positive approximation budget is met by a legal prime trial, with
the cutoff supplied by the coefficient mass. -/
theorem exists_primeTrial_norm_sub_le_budget {P : Set ℕ}
    (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    {n : ℕ} (a : Fin n → ℝ) (c : Fin n → ℂ)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Hilbert, PrimeTrial P B x ∧ ‖x - ∑ i, c i • generator (a i)‖ ≤ ε := by
  let q := max 1 ((∑ i, ‖c i‖) / ε)
  have hq : 1 ≤ q := le_max_left _ _
  obtain ⟨x,hx,he⟩ := exists_primeTrial_norm_sub_le hP a c ha B hq
  exact ⟨x,hx,he.trans ((div_le_iff₀ (zero_lt_one.trans_le hq)).mpr
    (effectiveDenominator_coefficient_budget hε))⟩

#print axioms exists_primeTrial_norm_sub_le_budget

end RiemannResearch.RH.Burnol.ContinuousNyman
