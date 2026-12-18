import RiemannResearch.Analysis.HardyZContourSign
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reading interval parity from a single modulo atom

Source: the Hardy endpoint identity in CRITICAL_SIGN_PARITY.md.
The phase-corrected rank-one Gram evaluates an actual zero-count
character. No random matrix law for the zeros is assumed.
-/

noncomputable section
open Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline hardyZ hardyZ_eq ZC ephase)
open RiemannResearch.Analysis.FixedRankContour
namespace RiemannResearch.RH.Pareto
open MellinFrequency (criticalPoint criticalPoint_re criticalPoint_ne_one)

def twoSymbol (t : ℝ) : ℂ := 1 / 2 - (2 : ℂ) ^ (-criticalPoint t)

theorem twoSymbol_ne (t : ℝ) : twoSymbol t ≠ 0 := by
  have hw : ‖(2 : ℂ) ^ (-criticalPoint t)‖ ^ 2 = 1 / 2 := by
    rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ (by norm_num)]
    have h : ‖((↑(2 : ℕ) : ℂ) ^ (-criticalPoint t + -criticalPoint t))‖ =
        (↑(2 : ℕ) : ℝ) ^ (-criticalPoint t + -criticalPoint t).re :=
      Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2) _
    norm_num [criticalPoint_re, Real.rpow_neg_one, one_div] at h
    exact h
  intro he
  rw [← sub_eq_zero.mp he] at hw
  norm_num at hw

def twoReading (t : ℝ) : ℂ :=
  ephase t * (criticalPoint t * paretoMellin (actualPrimeGenerator 2) (criticalPoint t) /
    twoSymbol t)

theorem twoReading_eq (t : ℝ) : twoReading t = (hardyZ t : ℂ) := by
  unfold twoReading
  rw [actualPrimeGenerator_mellin_zeta 2 (by decide) _ (by simp) (criticalPoint_ne_one t)]
  push_cast
  change ephase t * (twoSymbol t * riemannZeta (criticalPoint t) / twoSymbol t) = _
  rw [mul_div_cancel_left₀ _ (twoSymbol_ne t), hardyZ_eq, ZC]
  rfl

def twoGram (a b : ℝ) : ℂ := twoReading a * starRingEnd ℂ (twoReading b)

def twoSign (a b : ℝ) : ℝ := (twoGram a b).re / |(twoGram a b).re|

theorem twoSign_hardy (a b : ℝ) :
    twoSign a b = hardyZ a / |hardyZ a| * (hardyZ b / |hardyZ b|) := by
  simp only [twoSign, twoGram, twoReading_eq, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, div_mul_div_comm]

theorem twoSign_count {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) :
    twoSign a b = (-1 : ℝ)^Ncount a b := by
  rw [twoSign_hardy, hardyZ_joint ha hab hga hgb]
  have hsign (u : ℝ) : (-1:ℝ) ^ Ncount 0 u = criticalSign u := by
    rw [prefix_split, pow_add, pow_mul]
    norm_num [criticalSign]
  rw [← hsign, ← hsign, Ncount_add (by linarith : 0 ≤ a) hab.le, pow_add,
    ← mul_assoc, ← sq, ← pow_mul, mul_comm (Ncount 0 a), pow_mul]
  norm_num

/-- All joint characters of any finite family of actual intervals. -/
theorem twoSign_joint {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hg : ∀ i ∈ s, 1 ≤ a i ∧ a i < b i ∧ GoodHeight (a i) ∧ GoodHeight (b i)) :
    ∏ i ∈ s, twoSign (a i) (b i) = (-1 : ℝ) ^ (∑ i ∈ s, Ncount (a i) (b i)) := by
  rw [Finset.prod_congr rfl (g := fun i => (-1 : ℝ) ^ Ncount (a i) (b i)) (by
    intro i hi
    obtain ⟨ha, hab, hga, hgb⟩ := hg i hi
    exact twoSign_count ha hab hga hgb), Finset.prod_pow_eq_pow_sum]

/-- Joint counting polynomial and its parity-based approximation. -/
def parityFactor (s z : ℝ) := (1 + z) / 2 + (1 - z) / 2 * s

theorem parityFactor_exact (n : ℕ) (z : ℝ) :
    parityFactor ((-1:ℝ)^n) z = z^(n%2) := by
  have h : (-1:ℝ)^n = (-1:ℝ)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> rw [hn] <;> simp [parityFactor] <;> ring

theorem parity_product_bounds {ι : Type*} (s : Finset ι) (n : ι → ℕ) (z : ι → ℝ)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∏ i ∈ s, z i ^ (n i % 2)) - ∏ i ∈ s, z i ^ n i ∧
    (∏ i ∈ s, z i ^ (n i % 2)) - ∏ i ∈ s, z i ^ n i ≤
      ∑ i ∈ s, ((n i / 2 : ℕ) : ℝ) := by
  have hle := Finset.prod_le_prod (s := s) (f := fun i => z i ^ n i)
    (g := fun i => z i ^ (n i % 2)) (fun i hi => pow_nonneg (hz i hi).1 _)
    (fun i hi => pow_le_pow_of_le_one (hz i hi).1 (hz i hi).2 (Nat.mod_le _ _))
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  by_cases hf : ∀ i ∈ s, n i < 2
  · have h : (∏ i ∈ s, z i ^ (n i % 2)) = ∏ i ∈ s, z i ^ n i :=
      Finset.prod_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (hf i hi)])
    rw [h, sub_self]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  push Not at hf
  obtain ⟨j,hj,hj2⟩ := hf
  have hp : 0 ≤ ∏ i ∈ s, z i ^ n i :=
    Finset.prod_nonneg fun i hi => pow_nonneg (hz i hi).1 _
  have hq : (∏ i ∈ s, z i ^ (n i % 2)) ≤ 1 :=
    Finset.prod_le_one (fun i hi => pow_nonneg (hz i hi).1 _)
      (fun i hi => pow_le_one₀ (hz i hi).1 (hz i hi).2)
  refine (sub_le_self _ hp).trans (hq.trans ?_)
  have h1 : 1 ≤ n j / 2 := by omega
  exact (show (1:ℝ) ≤ (↑(n j / 2) : ℝ) by exact_mod_cast h1).trans
    (Finset.single_le_sum (f := fun i => ((n i / 2 : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) hj)

theorem twoSign_pgf {ι : Type*} (s : Finset ι) (a b z : ι → ℝ)
    (hg : ∀ i ∈ s, 1 ≤ a i ∧ a i < b i ∧ GoodHeight (a i) ∧ GoodHeight (b i))
    (hz : ∀ i ∈ s, z i ∈ Set.Icc (0 : ℝ) 1) :
    let gap := (∏ i ∈ s, parityFactor (twoSign (a i) (b i)) (z i)) -
      ∏ i ∈ s, z i ^ Ncount (a i) (b i)
    0 ≤ gap ∧ gap ≤ ∑ i ∈ s, ((Ncount (a i) (b i) / 2 : ℕ) : ℝ) := by
  have he : (∏ i ∈ s, parityFactor (twoSign (a i) (b i)) (z i)) =
      ∏ i ∈ s, z i ^ (Ncount (a i) (b i) % 2) := by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨ha, hab, hga, hgb⟩ := hg i hi
    rw [twoSign_count ha hab hga hgb, parityFactor_exact]
  dsimp only
  rw [he]
  exact parity_product_bounds s (fun i => Ncount (a i) (b i)) z hz

/-- Nonnegative Walsh weights for joint probability generating functions. -/
def walshWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ) (t : Finset ι) :=
  (∏ i ∈ t, (1 - z i) / 2) * ∏ i ∈ s \ t, (1 + z i) / 2

theorem walsh_expand {ι : Type*} [DecidableEq ι] (s : Finset ι) (z f : ι → ℝ) :
    (∏ i ∈ s, parityFactor (f i) (z i)) =
      ∑ t ∈ s.powerset, walshWeight s z t * ∏ i ∈ t, f i := by
  have he (i : ι) : parityFactor (f i) (z i) =
      (1 - z i) / 2 * f i + (1 + z i) / 2 := add_comm _ _
  simp_rw [he]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, walshWeight]
  ring

theorem walsh_mass {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ) :
    ∑ t ∈ s.powerset, walshWeight s z t = 1 := by
  have h := walsh_expand s z (fun _ => 1)
  have he (i : ι) : parityFactor 1 (z i) = 1 := by unfold parityFactor; ring
  simpa only [he, Finset.prod_const_one, mul_one] using h.symm

/-- Errors in joint sign averages do not pick up a powerset factor. -/
theorem walsh_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc (0 : ℝ) 1) (A B : Finset ι → ℝ)
    {δ : ℝ} (hd : ∀ t ∈ s.powerset, |A t - B t| ≤ δ) :
    |(∑ t ∈ s.powerset, walshWeight s z t * A t) -
      ∑ t ∈ s.powerset, walshWeight s z t * B t| ≤ δ := by
  have hw (t : Finset ι) (ht : t ∈ s.powerset) : 0 ≤ walshWeight s z t := by
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i hi => div_nonneg
        (sub_nonneg.mpr (hz i (Finset.mem_powerset.mp ht hi)).2) (by norm_num)
    · exact Finset.prod_nonneg fun i hi => div_nonneg
        (add_nonneg zero_le_one (hz i (Finset.mem_sdiff.mp hi).1).1) (by norm_num)
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t ∈ s.powerset, walshWeight s z t * δ := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw t ht)]
      exact mul_le_mul_of_nonneg_left (hd t ht) (hw t ht)
    _ = δ := by rw [← Finset.sum_mul, walsh_mass, one_mul]

/-- The lost pairs are determined exactly by first moments and singleton signs. -/
theorem twoSign_debt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) :
    ((Ncount a b / 2 : ℕ) : ℝ) =
      (Ncount a b : ℝ) / 2 - (1 - twoSign a b) / 4 := by
  rw [twoSign_count ha hab hga hgb]
  generalize Ncount a b = n
  have h : (-1:ℝ)^n = (-1:ℝ)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  have hn : ((n%2 : ℕ) : ℝ) + 2 * ((n/2 : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n 2
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one n with he | he <;> rw [he] at hn ⊢ <;>
    norm_num at hn ⊢ <;> linarith

end RiemannResearch.RH.Pareto
