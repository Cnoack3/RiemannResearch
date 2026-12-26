import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.GallagherSeriesFloor
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic growth of the prime wheel
Specialize the repository PNT consequence on real intervals to the actual
finite sets of prime subtypes. No assumption on prime gaps or prime pairs.
-/

namespace RiemannResearch.Analysis.Gallagher
open Filter Finset

theorem primesThrough_card (y : ℕ) : (primesThrough y).card = y.primeCounting := by
  unfold primesThrough
  have he : (y.primesLE.filter Nat.Prime) = y.primesLE := by
    ext p
    simp [Nat.mem_primesLE]
  exact (Finset.card_subtype Nat.Prime y.primesLE).trans
    ((congrArg Finset.card he).trans (Nat.primesLE_card_eq_primeCounting y))

theorem many_dyadic_primes (k : ℕ) :
    ∀ᶠ y : ℕ in atTop, k ≤ (primesThrough (2 * y) \ primesThrough y).card := by
  have h := (RiemannResearch.NumberTheory.PrimeNumberTheorem.tendsto_by_squeeze
    1 zero_lt_one).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (k : ℝ))] with y hy
  have he : (1 + (1 : ℝ)) * y = ((2 * y : ℕ) : ℝ) := by norm_num
  simp only [Function.comp_apply, he, Nat.floor_natCast, le_sub_iff_add_le] at hy
  have hc : k + y.primeCounting ≤ (2 * y).primeCounting := by exact_mod_cast hy
  refine le_trans ?_ (Finset.le_card_sdiff (primesThrough y) (primesThrough (2 * y)))
  rw [primesThrough_card, primesThrough_card]
  omega

end RiemannResearch.Analysis.Gallagher


/-!
# A strict surplus from the omitted Euler factors at gap two

The full constant is strictly smaller than the truncated wheel product.
The difference multiplied by log X tends to positive infinity at the
cutoff floor(sqrt(log X)). No assumption on twin primes is made here.
-/

noncomputable section
namespace RiemannResearch.Analysis.Gallagher
open Filter Finset

theorem twin_factor {p : Nat.Primes} (hp : 2 < p.val) :
    leastFactor 2 p = 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
  have hq : (2 : ℝ) < p.val := by exact_mod_cast hp
  have hp' : (0 : ℝ) < p.val := by linarith
  have hd : (0 : ℝ) < p.val - 1 := by linarith
  have he : capacity 2 p = 2 := min_eq_left (by omega)
  simp only [leastFactor, he, Nat.cast_ofNat]
  rw [show 1 - 1/(p.val : ℝ) = (p.val-1)/(p.val : ℝ) by field_simp]
  field_simp
  ring

theorem floor_le_head {y : ℕ} (hy : 2 ≤ y) :
    seriesFloor 2 ≤ floorHead 2 y := by
  apply le_of_tendsto (hasProd_floor 2)
  filter_upwards [eventually_ge_atTop (primesThrough y)] with s hs
  change (∏ p ∈ s, leastFactor 2 p) ≤ ∏ p ∈ primesThrough y, leastFactor 2 p
  rw [← prod_sdiff hs]
  apply mul_le_of_le_one_left (prod_nonneg fun p _ => (leastFactor_pos _ p).le)
  apply prod_le_one (fun p _ => (leastFactor_pos _ p).le)
  intro p hp
  have h : y < p.val := lt_of_not_ge (fun hh =>
    (mem_sdiff.mp hp).2 ((mem_primesThrough p y).mpr hh))
  rw [twin_factor (hy.trans_lt h)]
  exact sub_le_self _ (by positivity)

private theorem factors_loss (s : Finset Nat.Primes) (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : ∀ p ∈ s, leastFactor 2 p ≤ 1 - δ) :
    (1 + s.card * δ) * (∏ p ∈ s, leastFactor 2 p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ha := hs p (mem_insert_self p s)
    have hb := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have he : (1 + ((s.card : ℝ) + 1) * δ) * leastFactor 2 p ≤
        (1 + s.card * δ) := by
      have hc := mul_le_mul_of_nonneg_left ha
        (by positivity : 0 ≤ 1 + ((s.card : ℝ) + 1) * δ)
      linarith only [hc, show 0 ≤ ((s.card : ℝ) + 1)*δ^2 by positivity]
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (prod_nonneg fun q _ =>
      (leastFactor_pos 2 q).le)).trans hb

theorem dyadic_surplus {y : ℕ} (hy : 2 ≤ y) {L : ℝ} (hL : (y : ℝ) ^ 2 ≤ L) :
    ((primesThrough (2 * y) \ primesThrough y).card : ℝ) * seriesFloor 2 ≤
      4 * L * (floorHead 2 y - seriesFloor 2) := by
  let s := primesThrough (2 * y) \ primesThrough y
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hl : 0 < L := by nlinarith
  have hf (p : Nat.Primes) (hp : p ∈ s) : leastFactor 2 p ≤ 1 - 1 / (4 * L) := by
    have h := mem_sdiff.mp hp
    have hu := (mem_primesThrough p (2 * y)).mp h.1
    have hd : y < p.val := lt_of_not_ge (fun h' => h.2 ((mem_primesThrough p y).mpr h'))
    have h₁ : (p.val : ℝ) ≤ 2 * y := by exact_mod_cast hu
    have h₂ : (y : ℝ) < p.val := by exact_mod_cast hd
    rw [twin_factor (hy.trans_lt hd)]
    apply sub_le_sub_left
    have hpos : (0 : ℝ) < p.val - 1 := by linarith
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_le_sq₀ (by linarith : (0 : ℝ) ≤ p.val - 1)
      (by positivity : (0 : ℝ) ≤ 2 * y) |>.mpr (by linarith)]
  have hprod : (∏ p ∈ s, leastFactor 2 p) * floorHead 2 y = floorHead 2 (2 * y) := by
    apply prod_sdiff
    intro p hp
    exact (mem_primesThrough p _).mpr ((mem_primesThrough p _).mp hp |>.trans (by omega))
  have he : (1 + (s.card : ℝ) * (1 / (4*L))) * seriesFloor 2 ≤ floorHead 2 y := by
    calc
      _ ≤ (1 + (s.card : ℝ) * (1 / (4*L))) * floorHead 2 (2 * y) :=
        mul_le_mul_of_nonneg_left (floor_le_head (by omega)) (by positivity)
      _ ≤ _ := by
        rw [← hprod, ← mul_assoc]
        exact mul_le_of_le_one_left (prod_nonneg fun p _ => (leastFactor_pos 2 p).le)
          (factors_loss s _ (by positivity) hf)
  change (s.card : ℝ) * seriesFloor 2 ≤ _
  field_simp at he
  linarith only [he]

end RiemannResearch.Analysis.Gallagher

namespace RiemannResearch.Analysis.Gallagher
open Filter Finset

noncomputable def logCut (X : ℕ) := ⌊Real.sqrt (Real.log X)⌋₊

theorem logCut_top : Tendsto logCut atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem logCut_sq (X : ℕ) : (logCut X : ℝ) ^ 2 ≤ Real.log X := by
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hb : (logCut X : ℝ) ≤ Real.sqrt (Real.log X) := Nat.floor_le (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (Real.sq_sqrt hl)

theorem logCut_le (X : ℕ) : logCut X ≤ X := by
  by_cases h : X = 0
  · simp [h, logCut]
  have hp : 0 < (X : ℝ) := by positivity
  have hc : (logCut X : ℝ) ≤ X := by
    have ht : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    nlinarith [logCut_sq X, Real.log_le_sub_one_of_pos hp]
  exact_mod_cast hc

theorem head_bound {y : ℕ} (hy : 2 ≤ y) : floorHead 2 y ≤ 2 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h : p ∈ primesThrough y := (mem_primesThrough p y).mpr hy
  have he : leastFactor 2 p = 2 := by norm_num [leastFactor, capacity, p]
  unfold floorHead
  rw [← mul_prod_erase _ _ h, he]
  refine mul_le_of_le_one_right (by norm_num) (prod_le_one
    (fun q _ => (leastFactor_pos _ _).le) ?_)
  intro q hq
  have hn : q.val ≠ 2 := fun eq => (mem_erase.mp hq).1 (Subtype.ext eq)
  rw [twin_factor (show 2 < q.val by have := q.property.two_le; omega)]
  exact sub_le_self _ (by positivity)

theorem log_surplus_top :
    Tendsto (fun X : ℕ => Real.log X * (floorHead 2 (logCut X) - seriesFloor 2))
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hs := seriesFloor_pos 2
  obtain ⟨k,hk⟩ := exists_nat_gt (4*b / seriesFloor 2)
  filter_upwards [logCut_top.eventually (eventually_ge_atTop 2),
    logCut_top.eventually (many_dyadic_primes k)] with X hy hc
  have hh := dyadic_surplus hy (logCut_sq X)
  have ha := (div_lt_iff₀ hs).mp hk
  have hcard : (k : ℝ) ≤ ((primesThrough (2 * logCut X) \ primesThrough (logCut X)).card : ℝ) :=
    by exact_mod_cast hc
  linarith only [ha, hh, mul_le_mul_of_nonneg_right hcard hs.le]

end RiemannResearch.Analysis.Gallagher

end

run_cmd do
  for decl in [``RiemannResearch.Analysis.Gallagher.primesThrough_card,
      ``RiemannResearch.Analysis.Gallagher.many_dyadic_primes,
      ``RiemannResearch.Analysis.Gallagher.twin_factor,
      ``RiemannResearch.Analysis.Gallagher.floor_le_head,
      ``RiemannResearch.Analysis.Gallagher.dyadic_surplus,
      ``RiemannResearch.Analysis.Gallagher.logCut_top,
      ``RiemannResearch.Analysis.Gallagher.logCut_sq,
      ``RiemannResearch.Analysis.Gallagher.logCut_le,
      ``RiemannResearch.Analysis.Gallagher.head_bound,
      ``RiemannResearch.Analysis.Gallagher.log_surplus_top] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
