import RiemannResearch.Analysis.GallagherCRTMean
import RiemannResearch.Analysis.GallagherSeriesFloor
import RiemannResearch.Analysis.GallagherEulerTail
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Sharpness of the admissible singular-series bound

Source: user-provided CRT strategy, 23 December 2026. The cyclic vector
at label i has coordinate 1 + (i mod (p-1)). We put distinct labels in
different periods, including the anchor 1. Only strict local gains are
charged, via the large-divisor argument of GallagherEulerTail.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.Gallagher
open PrimeTupleCountLaws

private def digits (S : Finset Nat.Primes) (i : ℕ) : Cells S := fun p =>
  ⟨i % (p.val.val-1) + 1, by
    have := Nat.mod_lt i (Nat.sub_pos_of_lt p.val.property.one_lt)
    omega⟩

private def ticket (S : Finset Nat.Primes) (i : ℕ) : Fin (period S) :=
  (periodEquiv S).symm (digits S i)

private def offset (S : Finset Nat.Primes) (i : ℕ) : ℕ :=
  i * period S + ((ticket S i).val + 1)

private theorem offset_zero (S : Finset Nat.Primes) : offset S 0 = 1 := by
  have he : ticket S 0 = ⟨0, period_pos S⟩ := by
    apply (periodEquiv S).injective
    rw [ticket, Equiv.apply_symm_apply]
    funext p
    apply Fin.ext
    change 0 % (p.val.val-1) + 1 = (0+1) % p.val.val
    simp only [Nat.zero_mod, zero_add, Nat.mod_eq_of_lt p.val.property.one_lt]
  simp [offset, he]

private theorem offset_le (S : Finset Nat.Primes) {i j : ℕ} (h : i < j) :
    offset S i ≤ j * period S := by
  have hl := Nat.mul_le_mul_right (period S) (show i+1 ≤ j from h)
  rw [Nat.succ_mul] at hl
  exact (Nat.add_le_add_left (ticket S i).isLt _).trans hl

private theorem offset_mono (S : Finset Nat.Primes) : StrictMono (offset S) := by
  intro i j h
  exact (offset_le S h).trans_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _))

private theorem offset_mod {S : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∈ S)
    (i : ℕ) : offset S i % p.val = i % (p.val-1) + 1 := by
  have hd : p.val ∣ period S := dvd_prod_of_mem _ hp
  have he : periodEquiv S (ticket S i) = digits S i := Equiv.apply_symm_apply _ _
  have hc : ((ticket S i).val + 1) % p.val = i % (p.val-1) + 1 :=
    congrArg Fin.val (congrFun he ⟨p,hp⟩)
  rw [offset, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd i),
    zero_add, Nat.mod_mod, hc]

/-- Symbolic labels, one in each of r consecutive primorial periods. -/
def crtPattern (r y : ℕ) : Finset ℕ := (range r).image (offset (primesThrough y))

theorem crt_card (r y : ℕ) : (crtPattern r y).card = r := by
  rw [crtPattern, card_image_of_injective _ (offset_mono _).injective, card_range]

theorem crt_anchor {r : ℕ} (hr : 0 < r) (y : ℕ) : 1 ∈ crtPattern r y :=
  mem_image.mpr ⟨0,mem_range.mpr hr,offset_zero _⟩

theorem crt_box (r y : ℕ) : crtPattern r y ⊆ Ioc 0 (r * primorial y) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  rw [← period_eq_primorial]
  exact mem_Ioc.mpr ⟨by unfold offset; omega, offset_le _ (mem_range.mp hi)⟩

theorem crt_residues (r : ℕ) {y : ℕ} {p : Nat.Primes} (hp : p.val ≤ y) :
    residues (crtPattern r y) p = Ioc 0 (capacity r p) := by
  have hm := (mem_primesThrough p y).mpr hp
  have hn : 0 < p.val - 1 := Nat.sub_pos_of_lt p.property.one_lt
  ext a
  constructor
  · intro ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    rw [offset_mod hm, mem_Ioc, capacity]
    have := mem_range.mp hi
    have := Nat.mod_lt i hn
    have := Nat.mod_le i (p.val-1)
    omega
  · intro ha
    rw [mem_Ioc, capacity] at ha
    refine mem_image.mpr ⟨offset (primesThrough y) (a-1),
      mem_image.mpr ⟨a-1,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [offset_mod hm, Nat.mod_eq_of_lt (by omega : a-1 < p.val-1)]
    omega

theorem crt_full (r : ℕ) {y : ℕ} {p : Nat.Primes} (hp : p.val ≤ y) :
    (residues (crtPattern r y) p).card = capacity r p := by
  rw [crt_residues r hp, Nat.card_Ioc, Nat.sub_zero]

theorem crt_admissible {r y : ℕ} (h : r ≤ y) : Admissible (crtPattern r y) := by
  apply admissible_iff_small.mpr
  intro p hp
  rw [crt_card] at hp
  rw [crt_full r (hp.trans h)]
  exact capacity_lt r p

/-- Only primes with a gain are needed. The complete discriminant remains
in the logarithm, even though not every collision forces a gain. -/
theorem surplus_bound {D : Finset ℕ} {y : ℕ} (hy : 1 < y) (hr : 2 * D.card ≤ y)
    (h : ∀ p : Nat.Primes, p.val ≤ y → (residues D p).card = capacity D.card p) :
    logSurplus D ≤ 2 * (D.card:ℝ) * (Real.log (discriminant D) / ((y:ℝ)*Real.log y)) := by
  have hlarge (p : Nat.Primes) (hp : p ∈ gainPrimes D) :
      y < p.val ∧ p.val ∣ discriminant D := by
    have hl := mem_gainPrimes.mp hp
    exact ⟨lt_of_not_ge fun he => hl.ne (h p he),
      collision_dvd (hl.trans_le (min_le_left _ _)).ne⟩
  have hs := large_divisor_sum hy (discriminant_pos D) (gainPrimes D) hlarge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(D.card:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hq : 2*(D.card:ℝ) < p.val := by exact_mod_cast hr.trans_lt (hlarge p hp).1
  have hcap : (capacity D.card p : ℝ) ≤ D.card := by
    exact_mod_cast (min_le_left D.card (p.val-1))
  have hr0 : (0:ℝ) ≤ D.card := Nat.cast_nonneg _
  have hd : 0 < (p.val:ℝ) - capacity D.card p := by linarith
  have hp' : (0:ℝ) < p.val := by linarith
  have hg := gain_pos hp
  have hu := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + gain D p)
  refine le_trans (show Real.log (1 + gain D p) ≤ gain D p by linarith) ?_
  rw [gain, mul_one_div, div_le_div_iff₀ hd hp']
  have hn : (capacity D.card p : ℝ) - (residues D p).card ≤ D.card :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans hcap
  nlinarith only [mul_le_mul_of_nonneg_right hn hp'.le,
    mul_le_mul_of_nonneg_left (show (p.val:ℝ) ≤ 2 * (p.val - (capacity D.card p:ℝ))
      by linarith) (Nat.cast_nonneg D.card : (0:ℝ) ≤ D.card)]

def crtCost (r : ℕ) : ℝ := 2 * (r:ℝ)^3 * (Real.log r + Real.log 4)

private theorem crt_disc {r y : ℕ} (hr : 0 < r) (hy : 1 < y) :
    Real.log (discriminant (crtPattern r y)) ≤
      (r:ℝ)^2 * ((y:ℝ) * (Real.log r + Real.log 4)) := by
  have hP : 0 < primorial y := by rw [← period_eq_primorial]; exact period_pos _
  have hH := Nat.mul_pos hr hP
  have hd := discriminant_le hH (crt_box r y)
  rw [crt_card] at hd
  have hlog := Real.log_le_log
    (show (0:ℝ) < discriminant (crtPattern r y) by exact_mod_cast discriminant_pos _)
    (show (discriminant (crtPattern r y):ℝ) ≤ (((r * primorial y : ℕ):ℝ)^r)^r by
      exact_mod_cast hd)
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    at hlog
  have hp := Real.log_le_log (by exact_mod_cast hP : (0:ℝ) < primorial y)
    (by exact_mod_cast primorial_le_four_pow y : (primorial y:ℝ) ≤ (4:ℝ)^y)
  rw [Real.log_pow] at hp
  have hl := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
  have hm : Real.log r + Real.log (primorial y) ≤ (y:ℝ)*(Real.log r + Real.log 4) := by
    have hy' : (1:ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
    linarith [le_mul_of_one_le_left hl hy']
  exact hlog.trans (by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg r))
      (Nat.cast_nonneg r))

theorem crt_surplus {r y : ℕ} (hr : 0 < r) (hy : 2 * r ≤ y) :
    0 ≤ logSurplus (crtPattern r y) ∧
      logSurplus (crtPattern r y) ≤ crtCost r / Real.log y := by
  have hy' : 1 < y := by omega
  have hu := surplus_bound (D := crtPattern r y) hy' (by rw [crt_card]; exact hy)
    (fun p hp => by rw [crt_card]; exact crt_full r hp)
  rw [crt_card] at hu
  have hp : (1:ℝ) < y := by exact_mod_cast hy'
  have hl := Real.log_pos hp
  have hq : (0:ℝ) < y := by linarith
  refine ⟨logSurplus_nonneg _, hu.trans ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (crt_disc hr hy') (by positivity : 0 ≤ (y:ℝ) * Real.log y))
    (by positivity : 0 ≤ 2 * (r:ℝ))) ?_
  unfold crtCost
  exact le_of_eq (by field_simp)

/-- Quantitative, anchored approximation of the sharp floor. -/
theorem crt_sandwich {r y : ℕ} (hr : 0 < r) (hy : 2 * r ≤ y) :
    seriesFloor r ≤ tupleSingularSeries (crtPattern r y) ∧
    tupleSingularSeries (crtPattern r y) ≤ seriesFloor r * Real.exp (crtCost r / Real.log y) := by
  have ha := crt_admissible (r := r) (y := y) (by omega)
  refine ⟨by simpa only [crt_card] using series_lower ha, ?_⟩
  rw [series_exact ha, crt_card]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (crt_surplus hr hy).2)
    (seriesFloor_pos _).le

theorem crt_limit {r : ℕ} (hr : 0 < r) :
    Tendsto (fun y => tupleSingularSeries (crtPattern r y)) atTop (𝓝 (seriesFloor r)) := by
  have ht : Tendsto (fun y : ℕ => crtCost r / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := (Real.continuous_exp.continuousAt.tendsto.comp ht).const_mul (seriesFloor r)
  simp only [Function.comp_def, Real.exp_zero, mul_one] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_ge_atTop (2 * r)).mono fun _ h => (crt_sandwich hr h).1)
    ((eventually_ge_atTop (2 * r)).mono fun _ h => (crt_sandwich hr h).2)

/-- The same infimum works in any family containing the anchored positive patterns. -/
theorem floor_isGLB {r : ℕ} (hr : 0 < r) (P : Finset ℕ → Prop)
    (hP : ∀ D, 1 ∈ D → 0 ∉ D → P D) :
    IsGLB {s : ℝ | ∃ D : Finset ℕ, D.card = r ∧ Admissible D ∧ P D ∧ tupleSingularSeries D = s}
      (seriesFloor r) := by
  constructor
  · rintro s ⟨D,hc,ha,_,rfl⟩
    simpa only [hc] using series_lower ha
  · intro b hb
    apply ge_of_tendsto (crt_limit hr)
    filter_upwards [eventually_ge_atTop r] with y hy
    have hz : 0 ∉ crtPattern r y := fun h =>
      (lt_irrefl 0) (mem_Ioc.mp (crt_box r y h)).1
    exact hb ⟨crtPattern r y, crt_card r y, crt_admissible hy,
      hP _ (crt_anchor hr y) hz, rfl⟩

/-- Both the unrestricted and the positive anchored infima. -/
theorem sharp_infima {r : ℕ} (hr : 0 < r) :
    sInf {s : ℝ | ∃ D : Finset ℕ, D.card = r ∧ Admissible D ∧
      tupleSingularSeries D = s} = seriesFloor r ∧
    sInf {s : ℝ | ∃ D : Finset ℕ, D.card = r ∧ Admissible D ∧
      (1 ∈ D ∧ 0 ∉ D) ∧ tupleSingularSeries D = s} = seriesFloor r := by
  have all := floor_isGLB hr (fun _ => True) (fun _ _ _ => trivial)
  have anchored := floor_isGLB hr (fun D => 1 ∈ D ∧ 0 ∉ D) (fun _ h h' => ⟨h,h'⟩)
  have ne : 0 ∉ crtPattern r r := fun h => (lt_irrefl 0) (mem_Ioc.mp (crt_box r r h)).1
  have eq {s : Set ℝ} {x : ℝ} (hg : IsGLB s x) (hn : s.Nonempty) : sInf s = x :=
    (isGLB_csInf hn ⟨x,hg.1⟩).unique hg
  constructor
  · simpa only [true_and] using eq all ⟨_,crtPattern r r,crt_card r r,
      crt_admissible le_rfl,trivial,rfl⟩
  · exact eq anchored ⟨_,crtPattern r r,crt_card r r,
      crt_admissible le_rfl,⟨crt_anchor hr r,ne⟩,rfl⟩

/--
info: 'RiemannResearch.Analysis.Gallagher.crt_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms crt_residues
/--
info: 'RiemannResearch.Analysis.Gallagher.crt_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms crt_sandwich
/--
info: 'RiemannResearch.Analysis.Gallagher.sharp_infima' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sharp_infima

end RiemannResearch.Analysis.Gallagher
