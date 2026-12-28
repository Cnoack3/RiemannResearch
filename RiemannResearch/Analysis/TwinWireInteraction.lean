import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

end RiemannResearch.Analysis.TwinWireInteraction
