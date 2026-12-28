import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Count
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Two copies of the same bit and the arithmetic of the deleted prime

Source: Mixed TP-06, papers 4735 and 4738. The two-point log-rank rule
and the model of copying a finite label come from sections 4 and 8 of
OpenAI, The extended Riemann hypothesis for Dedekind zeta functions,
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex

We work directly with finite output alphabets. The two outputs use the
same bit at a given prime. The joint image size therefore need not be the
product of the two marginal image sizes. No abstract pressure theorem
is assumed here. The CRT test uses integer first moments only.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TwinWireInteraction
open SquareCubeMass TwinPowerTransfer CalibratedTwins
open RiemannResearch.NumberTheory.GRHProgressions

def active (q p : ℕ) : Prop := (p^3 + 2*p^2).Coprime q ∧ p.Prime

instance (q p : ℕ) : Decidable (active q p) := by
  unfold active
  infer_instance

def wire (q p : ℕ) (x : Bool) : Bool := if active q p then x else false

def bits : Finset Bool := {false, true}

def singleSize (q p : ℕ) : ℕ := (bits.image (wire q p)).card

def jointSize (q r p : ℕ) : ℕ :=
  (bits.image (fun x => (wire q p x, wire r p x))).card

/-- The log of the output alphabet size, weighted by distance log p. -/
def J (X q : ℕ) : ℝ :=
  ∑ p ∈ block X, Real.log (singleSize q p) * Real.log p

def joint (X q r : ℕ) : ℝ :=
  ∑ p ∈ block X, Real.log (jointSize q r p) * Real.log p

theorem sizes (q r p : ℕ) :
    singleSize q p = (if active q p then 2 else 1) ∧
    jointSize q r p = (if active q p ∨ active r p then 2 else 1) := by
  by_cases hq : active q p <;> by_cases hr : active r p <;>
    simp [singleSize, jointSize, bits, wire, hq, hr]

theorem active_mul (q r p : ℕ) : active (q*r) p ↔ active q p ∧ active r p := by
  simp only [active, Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨⟨hq,hr⟩,hp⟩ => ⟨⟨hq,hp⟩,hr,hp⟩, fun ⟨⟨hq,hp⟩,hr,_⟩ => ⟨⟨hq,hr⟩,hp⟩⟩

/-- Exact common mass for arbitrary moduli, even if they share factors. -/
theorem interaction (X q r : ℕ) :
    J X q + J X r - joint X q r = Real.log 2 * primeMass X (q*r) := by
  unfold J joint primeMass
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change _ = Real.log 2 * (if active (q*r) p then Λ p else 0)
  rw [(sizes q r p).1, (sizes r q p).1, (sizes q r p).2]
  by_cases hq : active q p
  · have hp := vonMangoldt_apply_prime hq.2
    by_cases hr : active r p <;> simp [active_mul, hq, hr, hp]
  · by_cases hr : active r p <;> simp [active_mul, hq, hr]

private theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem strict_iff (X q r : ℕ) :
    joint X q r < J X q + J X r ↔ 0 < primeMass X (q*r) := by
  rw [← sub_pos, interaction, mul_pos_iff_of_pos_left log_two]

/-- A genuine strict inequality for small products of test moduli. -/
theorem small_strict (grh : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q r : ℕ) [NeZero q] [NeZero r], (q*r)^4 ≤ X →
      joint X q r < J X q + J X r := by
  filter_upwards [quarter_positive grh] with X hX
  intro q r _ _ hqr
  exact (strict_iff X q r).mpr (hX (q*r) hqr).1

/-- Exact excess over the union bound for two additional tests.
Each prime failing both is counted once too often by separate deletion. -/
def doubleLoss (X q r s : ℕ) : ℝ :=
  ∑ p ∈ block X, if active q p ∧ ¬active r p ∧ ¬active s p then Λ p else 0

theorem two_losses (X q r s : ℕ) :
    primeMass X q + primeMass X (q*(r*s)) =
    primeMass X (q*r) + primeMass X (q*s) + doubleLoss X q r s := by
  unfold doubleLoss primeMass
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  change (if active q p then Λ p else 0) + (if active (q*(r*s)) p then Λ p else 0) =
    (if active (q*r) p then Λ p else 0) + (if active (q*s) p then Λ p else 0) + _
  by_cases hq : active q p <;> by_cases hr : active r p <;>
    by_cases hs : active s p <;> simp [active_mul,hq,hr,hs]

theorem many_losses (X q : ℕ) (D : Finset ℕ) :
    primeMass X q - primeMass X (q * ∏ l ∈ D, l) ≤
      ∑ l ∈ D, (primeMass X q - primeMass X (q * l)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert r D hr ih =>
    rw [prod_insert hr, sum_insert hr]
    have hn : 0 ≤ doubleLoss X q r (∏ l ∈ D, l) := by
      unfold doubleLoss
      refine sum_nonneg fun p _ => ?_
      split
      · exact vonMangoldt_nonneg
      · exact le_rfl
    linarith [two_losses X q r (∏ l ∈ D, l)]

/-- A sufficient condition with no size restriction on the additional product.
The bounds on individual losses must be supplied separately. -/
theorem budget_strict {X q : ℕ} (D : Finset ℕ) (cost : ℕ → ℝ)
    (hcost : ∀ l ∈ D, primeMass X q - primeMass X (q * l) ≤ cost l)
    (hsmall : (∑ l ∈ D, cost l) < primeMass X q) :
    joint X q (∏ l ∈ D, l) < J X q + J X (∏ l ∈ D, l) := by
  rw [strict_iff]
  have h := ((many_losses X q D).trans (sum_le_sum hcost)).trans_lt hsmall
  linarith

/-- Two distinct single omissions from the same finite list of tests. -/
def dropModulus (D : Finset ℕ) (a : ℕ) := ∏ l ∈ D.erase a, l

theorem partial_interaction (X : ℕ) (D : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
    J X (dropModulus D a) + J X (dropModulus D b) - joint X (dropModulus D a) (dropModulus D b) =
      Real.log 2 * primeMass X (∏ l ∈ D, l) := by
  rw [interaction]
  congr 1
  unfold primeMass
  refine sum_congr rfl fun p _ => ?_
  have h (n : ℕ) : n.Coprime (dropModulus D a * dropModulus D b) ↔ n.Coprime (∏ l ∈ D, l) := by
    simp only [dropModulus, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
    constructor
    · rintro ⟨ha,hb⟩ l hl
      by_cases he : l = a
      · exact hb l (mem_erase.mpr ⟨fun hlb => hab (he.symm.trans hlb), hl⟩)
      · exact ha l (mem_erase.mpr ⟨he, hl⟩)
    · intro hg
      exact ⟨fun l hl => hg l (mem_erase.mp hl).2, fun l hl => hg l (mem_erase.mp hl).2⟩
  simp only [h]

/-- A finite quantitative transfer for the two bands of sieve primes.
Here M is a positive unit of mass. The asymptotic sieve estimates that
would supply these three numerical hypotheses are separate inputs. -/
theorem band_bound {X q a b : ℕ} (hab : a ≠ b) (D T : Finset ℕ)
    (hD : (∏ l ∈ D, l) = q * ∏ l ∈ T, l) {M : ℝ} (hM : 0 < M)
    (hbase : 5 * M ≤ primeMass X q)
    (hcost : ∀ l ∈ T, primeMass X q - primeMass X (q * l) ≤ 145 * M * (1 / (l : ℝ)))
    (htail : (∑ l ∈ T, 1 / (l : ℝ)) ≤ 41 / 2000) :
    2 * Real.log 2 * M <
      J X (dropModulus D a) + J X (dropModulus D b) -
        joint X (dropModulus D a) (dropModulus D b) := by
  have hu := (many_losses X q T).trans (sum_le_sum hcost)
  rw [← mul_sum] at hu
  have hm : 2 * M < primeMass X (q * ∏ l ∈ T, l) := by
    have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ 145 * M by linarith)
    linarith only [hu, ht, hbase, hM]
  rw [partial_interaction X D hab, hD, mul_right_comm (2 : ℝ) (Real.log 2) M,
    mul_comm (2 * M) (Real.log 2)]
  exact mul_lt_mul_of_pos_left hm log_two

/-- Two different omitted tests restore the complete set of local constraints. -/
theorem full_interaction {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    J X (withoutTest X a) + J X (withoutTest X b) - joint X (withoutTest X a) (withoutTest X b) =
      Real.log 2 * mass X (full X) := by
  rw [interaction]
  congr 1
  unfold primeMass mass
  refine sum_congr rfl fun n hn => ?_
  have h : (n^3+2*n^2).Coprime (withoutTest X a * withoutTest X b) ↔ n.Prime ∧ (n+2).Prime := by
    rw [Nat.coprime_mul_iff_right]
    exact overlap hx hn hab
  by_cases hp : n.Prime <;> simp [h, full_gate hx hn, hp]

def strict (X a b : ℕ) : Prop :=
  joint X (withoutTest X a) (withoutTest X b) < J X (withoutTest X a) + J X (withoutTest X b)

theorem strict_full {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    strict X a b ↔ 0 < mass X (full X) := by
  unfold strict
  rw [← sub_pos, full_interaction hx hab, mul_pos_iff_of_pos_left log_two]

theorem cofinal {a b : ℕ} (hab : a ≠ b) :
    (∃ᶠ X : ℕ in atTop, strict X a b) ↔ Twins := by
  rw [← full_iff]
  constructor
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 3)).mono fun _ he =>
      (strict_full he.2 hab).mp he.1
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 3)).mono fun _ he =>
      (strict_full he.2 hab).mpr he.1

/-- A scalar linear moment of one row, with no twin predicate in its definition. -/
def B (X a : ℕ) : ℕ :=
  ∑ p ∈ block X, if active (withoutTest X a) p then p + 2 else 0

def A (X : ℕ) : ℕ := ∑ p ∈ twinsIn X, (p + 2)

/-- The characteristic-a linear tap kills precisely the private coefficients. -/
theorem live_iff {X a p : ℕ} (hx : 3 ≤ X) (hp : p ∈ block X)
    (ha : a.Prime) (hy : a ≤ Nat.sqrt (2 * X + 2)) :
    active (withoutTest X a) p ∧ ¬a ∣ p + 2 ↔ p.Prime ∧ (p + 2).Prime := by
  constructor
  · rintro ⟨⟨hg, hprime⟩, hna⟩
    apply (full_gate hx hp).mp
    rw [full, coprime_iff]
    intro l hl hle
    by_cases e : l = a
    · subst l
      have hlt : a < p := by
        have hh := Nat.le_sqrt.mp hy
        have ho := (mem_Ioc.mp hp).1
        by_contra! h
        nlinarith
      have hc : p.Coprime a := (Nat.coprime_primes hprime ha).mpr hlt.ne'
      have hc' := (gate_iff p a).mpr ⟨hc, (ha.coprime_iff_not_dvd.mpr hna).symm⟩
      exact ha.coprime_iff_not_dvd.mp hc'.symm
    · exact (omit_iff _ _ _).mp hg l hl hle e
  · intro h
    have hf := (full_gate hx hp).mpr h
    have hg := (coprime_iff _ _).mp hf
    refine ⟨⟨(omit_iff _ _ _).mpr (fun l hl hle _ => hg l hl hle), h.1⟩, ?_⟩
    have hc := (gate_iff p (full X)).mp hf
    exact (coprime_iff _ _).mp hc.2 a ha hy

/-- A nonnegative integral remainder makes cancellation at a single place explicit. -/
theorem moment_split {X a : ℕ} (hx : 3 ≤ X) (ha : a.Prime)
    (hy : a ≤ Nat.sqrt (2 * X + 2)) :
    ∃ k : ℕ, B X a = A X + a*k := by
  let f (p : ℕ) := if active (withoutTest X a) p ∧ a ∣ p + 2 then (p + 2)/a else 0
  refine ⟨∑ p ∈ block X, f p, ?_⟩
  unfold A B twinsIn
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [← live_iff hx hp ha hy]
  by_cases h : active (withoutTest X a) p
  · by_cases hd : a ∣ p + 2
    · simp [h, hd, f, Nat.mul_div_cancel' hd]
    · simp [h, hd, f]
  · simp [h, f]

theorem moment_mod {X a : ℕ} (hx : 3 ≤ X) (ha : a.Prime)
    (hy : a ≤ Nat.sqrt (2 * X + 2)) :
    B X a % a = A X % a := by
  obtain ⟨k,hk⟩ := moment_split hx ha hy
  rw [hk, Nat.add_mul_mod_self_left]

theorem moment_bound (X : ℕ) : A X ≤ X * (2 * X + 2) := by
  have hc : (twinsIn X).card ≤ X := by
    have h : (twinsIn X).card ≤ (block X).card := card_le_card (filter_subset _ _)
    have hb : (block X).card = X := by
      rw [block, Nat.card_Ioc]
      omega
    exact h.trans hb.le
  calc
    A X ≤ ∑ _p ∈ twinsIn X, (2 * X + 2) := by
      refine sum_le_sum fun p hp => ?_
      exact Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hp).1).2 _
    _ = (twinsIn X).card * (2 * X + 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem primes_dvd (D : Finset ℕ) (n : ℕ)
    (hp : ∀ a ∈ D, Nat.Prime a) (hd : ∀ a ∈ D, a ∣ n) :
    (∏ a ∈ D, a) ∣ n := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have hp' : ∀ b ∈ D, Nat.Prime b := fun b hb => hp b (mem_insert_of_mem hb)
    have hc : Nat.Coprime a (∏ b ∈ D, b) := by
      rw [Nat.coprime_prod_right_iff]
      intro b hb
      exact (Nat.coprime_primes (hp a (mem_insert_self _ _)) (hp' b hb)).mpr
        (fun h => ha (h.symm ▸ hb))
    rw [prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self _ _))
      (ih hp' (fun b hb => hd b (mem_insert_of_mem hb)))

theorem strict_moment {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    strict X a b ↔ 0 < A X := by
  rw [strict_full hx hab, full_pos hx]
  change 0 < (twinsIn X).card ↔ _
  rw [card_pos]
  constructor
  · intro h
    unfold A
    exact sum_pos (fun p _ => by omega) h
  · intro h
    by_contra he
    simp [A, not_nonempty_iff_eq_empty.mp he] at h

/-- A collection of integer first moments suffices, even when an individual
moment vanishes modulo its own deleted prime. -/
theorem crt_strict {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) (D : Finset ℕ)
    (ht : ∀ l ∈ D, Nat.Prime l ∧ l ≤ Nat.sqrt (2 * X + 2))
    (hD : X * (2 * X + 2) < ∏ l ∈ D, l) :
    strict X a b ↔ ∃ l ∈ D, ¬l ∣ B X l := by
  rw [strict_moment hx hab]
  have hiff (l : ℕ) (hl : l ∈ D) : l ∣ B X l ↔ l ∣ A X := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      moment_mod hx (ht l hl).1 (ht l hl).2]
  constructor
  · intro h
    by_contra! he
    have hd := primes_dvd D (A X) (fun l hl => (ht l hl).1)
      (fun l hl => (hiff l hl).mp (he l hl))
    exact (not_lt_of_ge (Nat.le_of_dvd h hd)) ((moment_bound X).trans_lt hD)
  · rintro ⟨l,hl,hn⟩
    exact Nat.pos_of_ne_zero (fun h => hn ((hiff l hl).mpr (by rw [h]; exact dvd_zero l)))

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.sizes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sizes

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.active_mul' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms active_mul

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.interaction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interaction

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.strict_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.small_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_strict

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.two_losses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_losses

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.many_losses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms many_losses

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.budget_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_strict

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.partial_interaction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_interaction

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.band_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_bound

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.full_interaction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_interaction

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.strict_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_full

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.live_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms live_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.moment_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_split

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.moment_mod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_mod

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.moment_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_bound

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.strict_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_moment

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.crt_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crt_strict

/-! ### Redundancy of the five first moments (Mixed TP-06, paper 4767) -/

private theorem twin_class {p : ℕ} (hp : 5 ≤ p) (h : p.Prime ∧ (p + 2).Prime) :
    p % 6 = 5 := by
  have hn (l n : ℕ) (hl : l.Prime) (hn : n.Prime) (hlt : l < n) : ¬ l ∣ n :=
    hl.coprime_iff_not_dvd.mp ((Nat.coprime_primes hl hn).mpr hlt.ne)
  have h2 := hn 2 p (by decide) h.1 (by omega)
  have h3 := hn 3 p (by decide) h.1 (by omega)
  have h4 := hn 3 (p + 2) (by decide) h.2 (by omega)
  rcases (show p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨
      p % 6 = 4 ∨ p % 6 = 5 by omega) with r|r|r|r|r|r
  · exact (h2 ⟨3 * (p / 6), by omega⟩).elim
  · exact (h4 ⟨2 * (p / 6) + 1, by omega⟩).elim
  · exact (h2 ⟨3 * (p / 6) + 1, by omega⟩).elim
  · exact (h3 ⟨2 * (p / 6) + 1, by omega⟩).elim
  · exact (h2 ⟨3 * (p / 6) + 2, by omega⟩).elim
  · exact r

theorem moment_lt_sq {X : ℕ} (hx : 5 ≤ X) : A X < X^2 := by
  have hm (p : ℕ) (hp : p ∈ twinsIn X) : X < p ∧ p ≤ 2 * X ∧ p % 6 = 5 := by
    obtain ⟨ht,hu⟩ := mem_filter.mp hp
    obtain ⟨hv,hw⟩ := mem_Ioc.mp ht
    exact ⟨hv,hw,twin_class (by omega) hu⟩
  have hc : (twinsIn X).card ≤ (X + 5) / 6 := by
    rw [← card_range ((X + 5) / 6)]
    refine card_le_card_of_injOn (fun p => (p - X - 1) / 6) ?_ ?_
    · intro p hp
      have := hm p hp
      apply mem_range.mpr
      change (p - X - 1) / 6 < (X + 5) / 6
      omega
    · intro p hp q hq he
      have hp' := hm p hp
      have hq' := hm q hq
      change (p - X - 1) / 6 = (q - X - 1) / 6 at he
      omega
  calc
    A X ≤ ∑ _p ∈ twinsIn X, (2 * X + 2) := by
      refine sum_le_sum fun p hp => ?_
      exact Nat.add_le_add_right (hm p hp).2.1 _
    _ = (twinsIn X).card * (2 * X + 2) := by rw [sum_const, smul_eq_mul]
    _ < X^2 := by
      have he : 6 * (twinsIn X).card ≤ X + 5 := by omega
      nlinarith [Nat.mul_le_mul_right (2 * X + 2) he]

/-- Each test prime lies strictly above the square root of X. -/
def upperTests (X : ℕ) (D : Finset ℕ) : Prop :=
  ∀ l ∈ D, Nat.Prime l ∧ X < l * l ∧ l ≤ Nat.sqrt (2 * X + 2)

private theorem transfers_dvd {X l : ℕ} (hx : 3 ≤ X)
    (hl : l.Prime) (hy : l ≤ Nat.sqrt (2 * X + 2)) : l ∣ B X l ↔ l ∣ A X := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, moment_mod hx hl hy]

/-- Four distinct upper test primes suffice without any extra product hypothesis. -/
theorem four_iff {X a b : ℕ} (hx : 5 ≤ X) (hab : a ≠ b) {D : Finset ℕ}
    (ht : upperTests X D) (hc : 4 ≤ D.card) :
    strict X a b ↔ ∃ l ∈ D, ¬l ∣ B X l := by
  have h3 : 3 ≤ X := by omega
  rw [strict_moment h3 hab]
  constructor
  · intro h
    by_contra! he
    have hd := primes_dvd D (A X) (fun l hl => (ht l hl).1)
      (fun l hl => (transfers_dvd h3 (ht l hl).1 (ht l hl).2.2).mp (he l hl))
    have hb : (∏ l ∈ D, l) < X^2 :=
      (Nat.le_of_dvd h hd).trans_lt (moment_lt_sq hx)
    have hl : (X^2)^2 ≤ (∏ l ∈ D, l)^2 := by
      calc
        (X^2)^2 = X^4 := by ring
        _ ≤ X^D.card := pow_le_pow_right₀ (by omega) hc
        _ = ∏ _l ∈ D, X := by rw [prod_const]
        _ ≤ ∏ l ∈ D, l * l :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun l he' => (ht l he').2.1.le)
        _ = (∏ l ∈ D, l)^2 := by rw [prod_mul_distrib, sq]
    exact (not_lt_of_ge hl) (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0))
  · rintro ⟨l, hl, hn⟩
    exact Nat.pos_of_ne_zero (fun h => hn
      ((transfers_dvd h3 (ht l hl).1 (ht l hl).2.2).mpr (by rw [h]; exact dvd_zero l)))

/-- On an occupied block at most three upper test primes give zero residues. -/
theorem at_most_three {X a b : ℕ} (hx : 5 ≤ X) (hab : a ≠ b) {D : Finset ℕ}
    (ht : upperTests X D) (hs : strict X a b) :
    (D.filter fun l => l ∣ B X l).card ≤ 3 := by
  by_contra! he
  have ht' : upperTests X (D.filter fun l => l ∣ B X l) :=
    fun l hl => ht l (mem_filter.mp hl).1
  obtain ⟨l,hl,hn⟩ := (four_iff hx hab ht' he).mp hs
  exact hn (mem_filter.mp hl).2

/-- A single exceptional residue among five upper tests is impossible. -/
theorem five_iff {X a b : ℕ} (hx : 5 ≤ X) (hab : a ≠ b) {D : Finset ℕ}
    (ht : upperTests X D) (hc : D.card = 5) :
    strict X a b ↔ 2 ≤ (D.filter fun l => ¬l ∣ B X l).card := by
  constructor
  · intro hs
    have hz := at_most_three hx hab ht hs
    have he := card_filter_add_card_filter_not (s := D) (fun l => l ∣ B X l)
    omega
  · intro h
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (D.filter fun l => ¬l ∣ B X l).card by omega)
    exact (four_iff hx hab ht (by omega)).mpr ⟨l,mem_filter.mp hl⟩

/-! ### Motion of the first moments -/

private theorem sweep {X : ℕ} (hx : 5 ≤ X) (f : ℕ → ℕ) :
    (∑ p ∈ block X, f p) + f X =
      (∑ p ∈ block (X - 1), f p) + f (2 * X - 1) + f (2 * X) := by
  have he : insert X (block X) = insert (2 * X) (insert (2 * X - 1) (block (X - 1))) := by
    ext n
    simp only [mem_insert, block, mem_Ioc]
    omega
  have h1 : X ∉ block X := by simp [block]
  have h2 : 2 * X - 1 ∉ block (X - 1) := by simp only [block,mem_Ioc]; omega
  have h3 : 2 * X ∉ insert (2 * X - 1) (block (X - 1)) := by
    simp only [mem_insert, block, mem_Ioc]
    omega
  have e := congrArg (fun s : Finset ℕ => ∑ n ∈ s, f n) he
  simp only [sum_insert h1, sum_insert h3, sum_insert h2] at e
  omega

def payoff (p : ℕ) : ℕ := if p.Prime ∧ (p + 2).Prime then p + 2 else 0

private theorem even_off {X : ℕ} (hx : 5 ≤ X) : ¬ (2 * X).Prime := by
  intro hp
  have h : ¬2 ∣ 2 * X := Nat.prime_two.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  exact h (dvd_mul_right _ _)

/-- The entering odd endpoint and the departing endpoint have opposite signs. -/
theorem sweep_moment {X : ℕ} (hx : 5 ≤ X) :
    A X + payoff X = A (X - 1) + payoff (2 * X - 1) := by
  have e (n : ℕ) : A n = ∑ p ∈ block n, payoff p := by
    unfold A twinsIn payoff
    rw [sum_filter]
  rw [e, e, sweep hx, show payoff (2 * X) = 0 by simp [payoff, even_off hx], add_zero]

/-- Difference of consecutive raw moments reduced modulo three. -/
def step3 (X : ℕ) : ℕ := (B X 3 + 2 * B (X - 1) 3) % 3

theorem step3_eq {X : ℕ} (hx : 5 ≤ X) :
    step3 X = if X.Prime ∧ (X + 2).Prime then 2 else
      if (2 * X - 1).Prime ∧ (2 * X - 1 + 2).Prime then 1 else 0 := by
  have h0 := moment_mod (show 3 ≤ X by omega) (by decide : Nat.Prime 3)
    (Nat.le_sqrt.mpr (by omega))
  have h1 := moment_mod (show 3 ≤ X - 1 by omega) (by decide : Nat.Prime 3)
    (Nat.le_sqrt.mpr (by omega))
  have he := sweep_moment hx
  unfold step3
  by_cases hd : X.Prime ∧ (X + 2).Prime
  · have hm := twin_class hx hd
    have hn : ¬ ((2 * X - 1).Prime ∧ (2 * X - 1 + 2).Prime) := by
      intro ha
      have := twin_class (p := 2 * X - 1) (by omega) ha
      omega
    simp only [payoff, if_pos hd, if_neg hn] at he ⊢
    omega
  · by_cases ha : (2 * X - 1).Prime ∧ (2 * X - 1 + 2).Prime
    · have hm := twin_class (p := 2 * X - 1) (by omega) ha
      simp only [payoff, if_neg hd, if_pos ha] at he ⊢
      omega
    · simp only [payoff, if_neg hd, if_neg ha] at he ⊢
      omega

theorem departure_iff {X : ℕ} (hx : 5 ≤ X) :
    step3 X = 2 ↔ X.Prime ∧ (X + 2).Prime := by
  rw [step3_eq hx]
  split_ifs <;> simp_all

theorem departure_cofinal : (∀ N : ℕ, ∃ X > N, step3 X = 2) ↔ Twins := by
  constructor
  · intro h N
    obtain ⟨X,hX,he⟩ := h (N + 5)
    exact ⟨X,by omega,(departure_iff (by omega)).mp he⟩
  · intro h N
    obtain ⟨X,hX,he⟩ := h (N + 5)
    exact ⟨X,by omega,(departure_iff (by omega)).mpr he⟩

/-- A departure cannot be hidden in both adjacent moments at any shared place. -/
theorem adjacent_escape {X l : ℕ} (hx : 5 ≤ X) (hl : l.Prime)
    (hy : l ≤ Nat.sqrt (2 * (X - 1) + 2)) (ht : X.Prime ∧ (X + 2).Prime) :
    ¬l ∣ B (X - 1) l ∨ ¬l ∣ B X l := by
  have hl2 := Nat.le_sqrt.mp hy
  have hy' : l ≤ Nat.sqrt (2 * X + 2) := Nat.le_sqrt.mpr (by omega)
  have hm := twin_class hx ht
  have hn : ¬ ((2 * X - 1).Prime ∧ (2 * X - 1 + 2).Prime) := by
    intro ha
    have := twin_class (p := 2 * X - 1) (by omega) ha
    omega
  have he := sweep_moment hx
  simp only [payoff, if_pos ht, if_neg hn, add_zero] at he
  by_contra! h
  have h1 := (transfers_dvd (by omega) hl hy).mp h.1
  have h2 := (transfers_dvd (by omega) hl hy').mp h.2
  rw [← he] at h1
  have hlt : l < X + 2 := by
    by_contra! hle
    have hh : l * l ≤ 2 * X := by omega
    nlinarith only [Nat.mul_le_mul hle hle, hh]
  have hn' := hl.coprime_iff_not_dvd.mp ((Nat.coprime_primes hl ht.2).mpr hlt.ne)
  exact hn' ((Nat.dvd_add_right h2).mp h1)

/-- Every fixed prime separately gives the same cofinal test. -/
theorem one_place {l : ℕ} (hl : l.Prime) :
    (∀ N : ℕ, ∃ X > N, ¬l ∣ B X l) ↔ Twins := by
  constructor
  · intro h N
    obtain ⟨X,hX,he⟩ := h (N + l * l + 5)
    have hy : l ≤ Nat.sqrt (2 * X + 2) := Nat.le_sqrt.mpr (by omega)
    have ha : 0 < A X := Nat.pos_of_ne_zero (fun hz =>
      he ((transfers_dvd (by omega) hl hy).mpr (by rw [hz]; exact dvd_zero l)))
    have ht : (twinsIn X).Nonempty := by
      by_contra hn
      simp [A, not_nonempty_iff_eq_empty.mp hn] at ha
    obtain ⟨p,hp⟩ := ht
    obtain ⟨hb,hp'⟩ := mem_filter.mp hp
    exact ⟨p,lt_trans (by omega) (mem_Ioc.mp hb).1,hp'⟩
  · intro h N
    obtain ⟨X,hX,he⟩ := h (N + l * l + 5)
    rcases adjacent_escape (by omega) hl (Nat.le_sqrt.mpr (by omega)) he with hd|hd
    · exact ⟨X - 1,by omega,hd⟩
    · exact ⟨X,by omega,hd⟩

/-- At a possible departure no new tested prime can enter the primorial. -/
theorem stable_tests {X : ℕ} (hx : 5 ≤ X) (hr : X % 3 = 2) (a : ℕ) :
    withoutTest X a = withoutTest (X - 1) a := by
  unfold withoutTest
  refine prod_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
  constructor
  · rintro ⟨h, hq, hne⟩
    refine ⟨?_, hq, hne⟩
    by_contra! hd
    have hn : q ≠ 3 := by
      intro he
      subst q
      omega
    have h3 : Nat.Prime 3 := by decide
    have hs : ¬3 ∣ q := h3.coprime_iff_not_dvd.mp ((Nat.coprime_primes h3 hq).mpr hn.symm)
    have hs' : q*q % 3 = 1 := by
      rw [Nat.mul_mod]
      rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq'|hq' <;> rw [hq']
    omega
  · rintro ⟨h,hq⟩
    exact ⟨by omega,hq⟩

/-- The unreduced moment omitting 3 can only drop on this phase. Its exact
loss identifies the departure, even if the row contains composite companions. -/
theorem raw_drop {X : ℕ} (hx : 5 ≤ X) (hr : X % 3 = 2) :
    B (X - 1) 3 = B X 3 + payoff X := by
  let f (p : ℕ) := if active (withoutTest (X - 1) 3) p then p + 2 else 0
  have he := sweep hx f
  have h3 : Nat.Prime 3 := by decide
  have hn : ¬ (2 * X - 1).Prime := by
    intro hp
    have h := h3.coprime_iff_not_dvd.mp ((Nat.coprime_primes h3 hp).mpr (by omega))
    omega
  have h1 : f (2 * X - 1) = 0 := by simp [f, active, hn]
  have h2 : f (2 * X) = 0 := by simp [f, active, even_off hx]
  have hh := live_iff (show 3 ≤ X - 1 by omega)
    (show X ∈ block (X - 1) from mem_Ioc.mpr (by omega)) h3 (Nat.le_sqrt.mpr (by omega))
  have h0 : f X = payoff X := by
    have hnd : ¬3 ∣ X + 2 := by omega
    simp only [f, payoff, ← hh, hnd, not_false_eq_true, and_true]
  rw [h0,h1,h2,add_zero,add_zero] at he
  unfold B
  rw [stable_tests hx hr]
  exact he.symm

theorem raw_drop_iff {X : ℕ} (hx : 5 ≤ X) :
    X % 3 = 2 ∧ B X 3 < B (X - 1) 3 ↔ X.Prime ∧ (X + 2).Prime := by
  constructor
  · rintro ⟨hr,hd⟩
    by_contra hn
    rw [raw_drop hx hr, show payoff X = 0 by simp [payoff,hn], add_zero] at hd
    exact (lt_irrefl _) hd
  · intro ht
    have hm := twin_class hx ht
    have hr : X % 3 = 2 := by omega
    refine ⟨hr, ?_⟩
    rw [raw_drop hx hr, show payoff X = X + 2 by simp [payoff,ht]]
    omega

/-! ### Availability of test sets and the cofinal obstruction -/

/-- There are arbitrarily many available tests on every sufficiently large
block, by the prime-counting increment in PNT+ Consequences. -/
theorem many_tests (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ D : Finset ℕ, upperTests X D ∧ D.card = k := by
  have ht : Tendsto (fun X : ℕ => Real.sqrt X) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi := RiemannResearch.NumberTheory.PrimeNumberTheorem.tendsto_by_squeeze
    (1 / 4 : ℝ) (by norm_num)
  filter_upwards [ht.eventually (hi.eventually (eventually_ge_atTop (k : ℝ)))] with X hX
  let x := Real.sqrt X
  let a := ⌊x⌋₊
  let b := ⌊(1 + (1 / 4 : ℝ)) * x⌋₊
  let P (n : ℕ) := (range (n+1)).filter Nat.Prime
  have hP (n : ℕ) : n.primeCounting = (P n).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  change (k : ℝ) ≤ (b.primeCounting : ℝ) - (a.primeCounting : ℝ) at hX
  rw [le_sub_iff_add_le, hP, hP] at hX
  have hc : k + (P a).card ≤ (P b).card := by exact_mod_cast hX
  have hd : k ≤ (P b \ P a).card := by
    have := le_card_sdiff (P a) (P b)
    omega
  have extract (s : Finset ℕ) (m : ℕ) (hle : m ≤ s.card) :
      ∃ D : Finset ℕ, D ⊆ s ∧ D.card = m := by
    induction m with
    | zero => exact ⟨∅, empty_subset _, card_empty⟩
    | succ m ih =>
      obtain ⟨U,hU,hu⟩ := ih (by omega)
      have hex : ∃ p ∈ s, p ∉ U := by
        by_contra! he
        have : s.card ≤ U.card := card_le_card (fun p hp => he p hp)
        omega
      obtain ⟨p,hp,hn⟩ := hex
      refine ⟨insert p U, ?_, by simp [hn, hu]⟩
      intro v hv
      rcases mem_insert.mp hv with rfl|hv'
      · exact hp
      · exact hU hv'
  obtain ⟨D,hD,hk⟩ := extract _ _ hd
  refine ⟨D, ?_, hk⟩
  intro l hl
  obtain ⟨hb,ha⟩ := mem_sdiff.mp (hD hl)
  obtain ⟨hlb,hp⟩ := mem_filter.mp hb
  have hla : a < l := by
    by_contra! hn
    exact ha (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  have hll : x < l := Nat.lt_of_floor_lt hla
  have hlu : (l : ℝ) ≤ (1 + (1 / 4 : ℝ)) * x := by
    have hh : l ≤ b := Nat.le_of_lt_succ (mem_range.mp hlb)
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by unfold x; positivity))
  have hsq : x^2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
  have h0 : 0 ≤ x := Real.sqrt_nonneg _
  refine ⟨hp, ?_, Nat.le_sqrt.mpr ?_⟩
  · have hh : (X : ℝ) < l * (l : ℝ) := by nlinarith
    exact_mod_cast hh
  · have hh : (l : ℝ) * l ≤ 2 * (X : ℝ) + 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) X]
    exact_mod_cast hh

/-- The cofinal five-place test includes all choices of the five primes.
The set of choices is eventually nonempty, independently of the sign. -/
theorem five_cofinal :
    (∃ᶠ X : ℕ in atTop, ∀ D : Finset ℕ, upperTests X D → D.card = 5 →
      2 ≤ (D.filter fun l => ¬l ∣ B X l).card) ↔ Twins := by
  have hab : (2 : ℕ) ≠ 3 := by decide
  rw [← cofinal hab]
  constructor
  · intro h
    refine (h.and_eventually ((eventually_ge_atTop 5).and (many_tests 5))).mono ?_
    rintro X ⟨he,hx,D,ht,hc⟩
    exact (five_iff hx hab ht hc).mpr (he D ht hc)
  · intro h
    refine (h.and_eventually (eventually_ge_atTop 5)).mono ?_
    rintro X ⟨hs,hx⟩ D ht hc
    exact (five_iff hx hab ht hc).mp hs

/-- In a pair of adjacent blocks sharing five labels, a departure forces
a strict majority of nonzero residues in at least one block. -/
theorem adjacent_majority {X : ℕ} (hx : 5 ≤ X)
    (ht : X.Prime ∧ (X + 2).Prime) {D : Finset ℕ} (hc : D.card = 5)
    (hd : ∀ l ∈ D, Nat.Prime l ∧ l ≤ Nat.sqrt (2 * (X - 1) + 2)) :
    3 ≤ (D.filter fun l => ¬l ∣ B (X - 1) l).card ∨
    3 ≤ (D.filter fun l => ¬l ∣ B X l).card := by
  let P := D.filter fun l => ¬l ∣ B (X - 1) l
  let Q := D.filter fun l => ¬l ∣ B X l
  have hs : D ⊆ P ∪ Q := by
    intro l hl
    rcases adjacent_escape hx (hd l hl).1 (hd l hl).2 ht with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hl,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hl,h⟩))
  have he := (card_le_card hs).trans (card_union_le P Q)
  change 3 ≤ P.card ∨ 3 ≤ Q.card
  omega

/-- The selector may depend on the full primorial. The upper square-root
strip is unnecessary here, so this includes any fixed five primes. -/
theorem majority_cofinal (D : ℕ → Finset ℕ)
    (hd : ∀ᶠ X : ℕ in atTop, (D (full X)).card = 5 ∧
      ∀ l ∈ D (full X), Nat.Prime l ∧ l ≤ Nat.sqrt (2 * X + 2)) :
    (∃ᶠ X : ℕ in atTop, 3 ≤ ((D (full X)).filter fun l => ¬l ∣ B X l).card) ↔ Twins := by
  constructor
  · intro h
    apply (cofinal (a := 2) (b := 3) (by decide)).mp
    refine (h.and_eventually ((eventually_ge_atTop 3).and hd)).mono ?_
    rintro X ⟨he,hx,_,ht⟩
    obtain ⟨l,hl⟩ := card_pos.mp
      (show 0 < ((D (full X)).filter fun l => ¬l ∣ B X l).card by omega)
    obtain ⟨hl',hn⟩ := mem_filter.mp hl
    rw [strict_moment hx (by decide)]
    exact Nat.pos_of_ne_zero (fun hz =>
      hn ((transfers_dvd hx (ht l hl').1 (ht l hl').2).mpr (by rw [hz]; exact dvd_zero l)))
  · intro h
    obtain ⟨M,hM⟩ := eventually_atTop.mp hd
    rw [frequently_atTop]
    intro N
    obtain ⟨X,hx,ht⟩ := h (M + N + 5)
    have hx' : 5 ≤ X := by omega
    have hm := twin_class hx' ht
    have hs : full X = full (X - 1) := by
      have e (n : ℕ) : withoutTest n 1 = full n := by
        unfold withoutTest full modulus
        refine prod_congr ?_ (fun _ _ => rfl)
        ext l
        simp only [mem_filter]
        exact ⟨fun z => ⟨z.1,z.2.1⟩, fun z => ⟨z.1,z.2,z.2.ne_one⟩⟩
      rw [← e, ← e, stable_tests hx' (by omega)]
    obtain ⟨hc,hl⟩ := hM (X - 1) (by omega)
    rcases adjacent_majority hx' ht hc hl with he|he
    · exact ⟨X - 1,by omega,he⟩
    · exact ⟨X,by omega,by rw [hs]; exact he⟩

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.moment_lt_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_lt_sq

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.four_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.at_most_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_most_three

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.five_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.sweep_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sweep_moment

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.step3_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step3_eq

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.departure_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms departure_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.departure_cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms departure_cofinal

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.adjacent_escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_escape

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.one_place' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_place

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.stable_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable_tests

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.raw_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_drop

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.raw_drop_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_drop_iff

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.many_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms many_tests

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.five_cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_cofinal

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.adjacent_majority' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_majority

/-- info: 'RiemannResearch.Analysis.TwinWireInteraction.majority_cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_cofinal

end RiemannResearch.Analysis.TwinWireInteraction
