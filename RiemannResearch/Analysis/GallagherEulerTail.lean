import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Probability.DeterminantalPoissonLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Primorial

/-! # Truncating the singular series of a finite prime pattern

Kevin Ford, *Simple proof of Gallagher's singular series sum estimate*,
https://arxiv.org/abs/1108.3861. Collisions modulo large primes divide a
nonzero product of shift differences. The remaining logarithms have a
summable quadratic bound. The factorization also holds for inadmissible sets.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace RiemannResearch.Analysis.Gallagher
open PrimeTupleCountLaws

def residues (D : Finset ℕ) (p : Nat.Primes) := D.image fun d => d % p.val

def Admissible (D : Finset ℕ) : Prop := ∀ p : Nat.Primes, (residues D p).card < p.val

/-- Testing the primes through the cardinality suffices in all pattern conventions. -/
theorem admissible_iff_small {D : Finset ℕ} : Admissible D ↔
    ∀ p : Nat.Primes, p.val ≤ D.card → (residues D p).card < p.val := by
  refine ⟨fun h p _ => h p, ?_⟩
  intro h p
  by_cases hp : p.val ≤ D.card
  · exact h p hp
  · exact card_image_le.trans_lt (lt_of_not_ge hp)

def localFactor (D : Finset ℕ) (p : Nat.Primes) : ℝ :=
  (1 - ((residues D p).card : ℝ) / p.val) / (1 - 1 / (p.val : ℝ)) ^ D.card

theorem card_residues_le (D : Finset ℕ) (p : Nat.Primes) : (residues D p).card ≤ p.val := by
  rw [← card_range p.val]
  exact card_le_card fun a ha => by
    obtain ⟨d, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ p.property.pos)

theorem localFactor_nonneg (D : Finset ℕ) (p : Nat.Primes) : 0 ≤ localFactor D p := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hv : ((residues D p).card : ℝ) ≤ p.val := by exact_mod_cast card_residues_le D p
  have hden : 0 < 1 - 1 / (p.val : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  exact div_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hv)) (pow_pos hden _).le

def primesThrough (y : ℕ) : Finset Nat.Primes := (Nat.primesLE y).subtype Nat.Prime

@[simp] theorem mem_primesThrough (p : Nat.Primes) (y : ℕ) : p ∈ primesThrough y ↔ p.val ≤ y := by
  change p ∈ (Nat.primesLE y).subtype Nat.Prime ↔ p.val ≤ y
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Nat.primesLE y) (a := p)).trans
    (Nat.mem_primesLE.trans ⟨And.left,fun hp => ⟨hp,p.property⟩⟩)

def headProduct (D : Finset ℕ) (y : ℕ) := ∏ p ∈ primesThrough y, localFactor D p

def discriminant (D : Finset ℕ) : ℕ :=
  ∏ a ∈ D, ∏ b ∈ D, if a < b then b - a else 1

theorem discriminant_pos (D : Finset ℕ) : 0 < discriminant D := by
  apply prod_pos
  intro a _
  apply prod_pos
  intro b _
  split_ifs <;> omega

theorem discriminant_le {D : Finset ℕ} {H : ℕ} (hH : 0 < H) (hD : D ⊆ Ioc 0 H) :
    discriminant D ≤ (H ^ D.card) ^ D.card := by
  apply (prod_le_prod' (g := fun _ => H ^ D.card) (fun a _ => ?_)).trans_eq (by simp)
  apply (prod_le_prod' (g := fun _ => H) (fun b hb => ?_)).trans_eq (by simp)
  have := (mem_Ioc.mp (hD hb)).2
  split_ifs <;> omega

theorem collision_dvd {D : Finset ℕ} {p : Nat.Primes}
    (h : (residues D p).card ≠ D.card) : p.val ∣ discriminant D := by
  have hbad : ¬ Set.InjOn (fun d : ℕ => d % p.val) (↑D : Set ℕ) :=
    fun hi => h (card_image_iff.mpr hi)
  simp only [Set.InjOn] at hbad
  push Not at hbad
  obtain ⟨a,ha,b,hb,he,hn⟩ := hbad
  have pair {u v : ℕ} (hu : u ∈ D) (hv : v ∈ D) (huv : u < v)
      (hm : u % p.val = v % p.val) : p.val ∣ discriminant D := by
    have hd := (Nat.modEq_iff_dvd' huv.le).mp (show u ≡ v [MOD p.val] from hm)
    have hd' : p.val ∣ (if u < v then v-u else 1) := by simpa [huv] using hd
    exact hd'.trans ((dvd_prod_of_mem (fun v => if u < v then v-u else 1) hv).trans
      (dvd_prod_of_mem (fun u => ∏ v ∈ D, if u < v then v-u else 1) hu))
  rcases lt_or_gt_of_ne hn with hab | hba
  · exact pair ha hb hab he
  · exact pair hb ha hba he.symm

theorem log_localFactor_bound (D : Finset ℕ) (p : Nat.Primes) (hp : 2 * D.card < p.val) :
    |Real.log (localFactor D p)| ≤
      (if p.val ∣ discriminant D then (D.card : ℝ) / p.val else 0) +
        (2 * (D.card : ℝ)^2 + 2 * D.card) * (1 / (p.val : ℝ)^2) := by
  let r : ℝ := D.card
  let v : ℝ := (residues D p).card
  let q : ℝ := p.val
  have hq : 1 < q := by dsimp [q]; exact_mod_cast p.property.one_lt
  have h2 : 2 ≤ q := by dsimp [q]; exact_mod_cast p.property.two_le
  have hvr : v ≤ r := by dsimp [v,r]; exact_mod_cast (card_image_le : (residues D p).card ≤ D.card)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hq' : 0 < q := by linarith
  have hhalf : v/q ≤ 1/2 := (div_le_iff₀ hq').mpr (by
    have : 2*r < q := by dsimp [r,q]; exact_mod_cast hp
    linarith)
  have hone : 1/q ≤ 1/2 := (div_le_iff₀ hq').mpr (by linarith)
  have hnum : 0 < 1-v/q := by linarith
  have hden : 0 < 1-1/q := by linarith
  have hvlog := Probability.DPP.log_one_sub_add_bounds (div_nonneg hv hq'.le) hhalf
  have hqlog := Probability.DPP.log_one_sub_add_bounds (show 0 ≤ 1/q by positivity) hone
  change |Real.log ((1-v/q)/(1-1/q)^D.card)| ≤ _
  rw [Real.log_div hnum.ne' (pow_pos hden _).ne', Real.log_pow]
  change |Real.log (1-v/q) - r*Real.log (1-1/q)| ≤
    (if p.val ∣ discriminant D then r/q else 0) + (2*r^2+2*r)*(1/q^2)
  have hres : (r-v)/q ≤ if p.val ∣ discriminant D then r/q else 0 := by
    split_ifs with hd
    · exact div_le_div_of_nonneg_right (by linarith) hq'.le
    · have he : (residues D p).card = D.card := by_contra fun h => hd (collision_dvd h)
      simp [v,r,he]
  have hc : 0 ≤ (r-v)/q := div_nonneg (sub_nonneg.mpr hvr) hq'.le
  have hsq : (v/q)^2 ≤ (r/q)^2 :=
    pow_le_pow_left₀ (div_nonneg hv hq'.le) (div_le_div_of_nonneg_right hvr hq'.le) _
  have hrem := mul_le_mul_of_nonneg_left hqlog.1 hr
  have hrem' := mul_nonpos_of_nonneg_of_nonpos hr hqlog.2
  rw [abs_le]
  simp only [div_eq_mul_inv, inv_pow, mul_pow, one_mul, sub_mul] at *
  constructor <;> nlinarith [mul_nonneg hr (sq_nonneg q⁻¹), sq_nonneg (r*q⁻¹)]

/-- Reciprocal mass of distinct large prime divisors of one positive integer. -/
theorem large_divisor_sum {y m : ℕ} (hy : 1 < y) (hm : 0 < m)
    (S : Finset Nat.Primes) (hS : ∀ p ∈ S, y < p.val ∧ p.val ∣ m) :
    (∑ p ∈ S, 1 / (p.val : ℝ)) ≤ Real.log m / ((y : ℝ) * Real.log y) := by
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have hlog := Real.log_pos hy'
  have hprod : (∏ p ∈ S, p.val) ∣ m := by
    let A := S.image Subtype.val
    have hsub : A ⊆ m.primeFactors := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨p.property,(hS p hp).2⟩
    have he : (∏ p ∈ S, p.val) = ∏ a ∈ A, a := by
      symm
      exact prod_image (fun _ _ _ _ h => Subtype.ext h)
    rw [he]
    exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
  have hpos : 0 < ∏ p ∈ S, p.val := prod_pos fun p _ => p.property.pos
  have hbound := Real.log_le_log (by exact_mod_cast hpos : 0 < ((∏ p ∈ S, p.val : ℕ) : ℝ))
    (by exact_mod_cast Nat.le_of_dvd hm hprod : ((∏ p ∈ S, p.val : ℕ) : ℝ) ≤ m)
  push_cast at hbound
  rw [Real.log_prod (fun p _ => by exact_mod_cast p.property.ne_zero)] at hbound
  apply (le_div_iff₀ (mul_pos (by linarith) hlog)).mpr
  rw [sum_mul]
  apply (sum_le_sum fun p hp => ?_).trans hbound
  have hpy : (y:ℝ) ≤ p.val := by exact_mod_cast (hS p hp).1.le
  have hp' : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  calc 1 / (p.val:ℝ) * (y * Real.log y) = ((y:ℝ)/p.val) * Real.log y := by ring
       _ ≤ 1 * Real.log y := mul_le_mul_of_nonneg_right ((div_le_one hp').mpr hpy) hlog.le
       _ ≤ _ := by simpa using Real.log_le_log (by linarith : 0 < (y:ℝ)) hpy

def squareTail (y : ℕ) := ∑' n : ℕ, 1 / ((n+y : ℕ) : ℝ)^2

theorem squareTail_tendsto : Tendsto squareTail atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n : ℕ => 1/(n:ℝ)^2)

private theorem square_sum_le (S : Finset Nat.Primes) {y : ℕ} (hS : ∀ p ∈ S, y < p.val) :
    ∑ p ∈ S, 1/(p.val:ℝ)^2 ≤ squareTail y := by
  let A := S.image fun p => p.val-y
  have hinj : Set.InjOn (fun p : Nat.Primes => p.val-y) S := by
    intro a ha b hb h
    have := hS a ha
    have := hS b hb
    exact Subtype.ext (by dsimp at h; omega)
  calc _ = ∑ n ∈ A, 1/((n+y : ℕ):ℝ)^2 := by
              rw [show A = S.image (fun p => p.val-y) from rfl, sum_image hinj]
              exact sum_congr rfl fun p hp => by rw [Nat.sub_add_cancel (hS p hp).le]
       _ ≤ _ := ((summable_nat_add_iff y).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))).sum_le_tsum A
                  (fun _ _ => by positivity)

def logTail (D : Finset ℕ) (y : ℕ) (p : Nat.Primes) :=
  if y < p.val then Real.log (localFactor D p) else 0

def logBudget (r H y : ℕ) :=
  (r:ℝ)^3 * Real.log H / ((y:ℝ)*Real.log y) + (2*(r:ℝ)^2+2*r)*squareTail y

theorem logTail_sum_bound {D : Finset ℕ} {H y : ℕ} (hH : 0 < H) (hD : D ⊆ Ioc 0 H)
    (hy : 1 < y) (hr : 2 * D.card ≤ y) (S : Finset Nat.Primes) :
    (∑ p ∈ S, |logTail D y p|) ≤ logBudget D.card H y := by
  let B := S.filter fun p => y < p.val
  let A := B.filter fun p => p.val ∣ discriminant D
  have hb (p : Nat.Primes) (hp : p ∈ B) := (mem_filter.mp hp).2
  have hdiv := large_divisor_sum hy (discriminant_pos D) A fun p hp =>
    ⟨hb p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hdisc := Real.log_le_log (by exact_mod_cast discriminant_pos D : (0:ℝ) < discriminant D)
    (by exact_mod_cast discriminant_le hH hD : (discriminant D : ℝ) ≤ ((H:ℝ)^D.card)^D.card)
  rw [Real.log_pow, Real.log_pow] at hdisc
  have hpos : 0 < (y:ℝ) * Real.log y := mul_pos (by exact_mod_cast (by omega : 0 < y))
    (Real.log_pos (by exact_mod_cast hy))
  have h₁ := mul_le_mul_of_nonneg_left
    (hdiv.trans (div_le_div_of_nonneg_right hdisc hpos.le)) (Nat.cast_nonneg D.card : (0:ℝ) ≤ D.card)
  have h₂ := mul_le_mul_of_nonneg_left (square_sum_le B hb)
    (show (0:ℝ) ≤ 2*(D.card:ℝ)^2+2*D.card by positivity)
  calc _ = ∑ p ∈ B, |Real.log (localFactor D p)| := by simp [B, sum_filter, logTail, apply_ite]
       _ ≤ _ := sum_le_sum fun p hp => log_localFactor_bound D p (hr.trans_lt (hb p hp))
       _ = (D.card:ℝ)*(∑ p ∈ A, 1/(p.val:ℝ)) +
            (2*(D.card:ℝ)^2+2*D.card)*(∑ p ∈ B, 1/(p.val:ℝ)^2) := by
              rw [sum_add_distrib, mul_sum, mul_sum]
              congr 1
              rw [show A = B.filter _ from rfl, Finset.sum_filter (s := B)]
              exact sum_congr rfl fun p _ => by split_ifs <;> ring
       _ ≤ _ := by unfold logBudget; linarith [show (D.card:ℝ)*(D.card*(D.card*Real.log H)/((y:ℝ)*Real.log y)) =
                  (D.card:ℝ)^3*Real.log H/((y:ℝ)*Real.log y) by ring]

theorem euler_product_split {D : Finset ℕ} {H y : ℕ} (hH : 0 < H) (hD : D ⊆ Ioc 0 H)
    (hy : 1 < y) (hr : 2 * D.card ≤ y) :
    tupleSingularSeries D = headProduct D y * Real.exp (∑' p, logTail D y p) ∧
      |∑' p, logTail D y p| ≤ logBudget D.card H y := by
  have hs := summable_of_sum_le (fun p => abs_nonneg (logTail D y p))
    (logTail_sum_bound hH hD hy hr)
  have hsum : Summable (logTail D y) := summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hs)
  let f (p : Nat.Primes) := if p ∈ primesThrough y then localFactor D p else 1
  have hh : HasProd f (headProduct D y) := by
    have h : HasProd f (∏ p ∈ primesThrough y, f p) :=
      hasProd_prod_of_ne_finset_one (s := primesThrough y) (f := f)
      (fun p hp => if_neg hp)
    have he : (∏ p ∈ primesThrough y, f p) = headProduct D y :=
      prod_congr rfl fun p hp => if_pos hp
    rwa [he] at h
  have ht := hh.mul hsum.hasSum.rexp
  constructor
  · apply (ht.congr_fun (g := localFactor D) fun p => ?_).tprod_eq
    by_cases hp : y < p.val
    · have hq : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
      have hv : (residues D p).card < p.val :=
        card_image_le.trans_lt (by omega : D.card < p.val)
      have hpos : 0 < localFactor D p := div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr
        (by exact_mod_cast hv))) (pow_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hq)) _)
      simp [f, logTail, hp, Nat.not_le.mpr hp, Real.exp_log hpos]
    · simp [f, logTail, hp, Nat.le_of_not_gt hp]
  · have hn : |∑' p, logTail D y p| ≤ ∑' p, |logTail D y p| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    exact hn.trans (hs.tsum_le_of_sum_le (logTail_sum_bound hH hD hy hr))

/-- For a fixed pattern, only primes at most its cardinality can obstruct
positivity of the singular series. The tail in `euler_product_split` is
strictly positive even when the finite head vanishes. -/
theorem fixed_series_pos_iff {D : Finset ℕ} {H y : ℕ}
    (hH : 0 < H) (hD : D ⊆ Ioc 0 H) (hy : 1 < y) (hr : 2 * D.card ≤ y) :
    0 < tupleSingularSeries D ↔
      ∀ p : Nat.Primes, p.val ≤ D.card → (residues D p).card < p.val := by
  classical
  rw [(euler_product_split hH hD hy hr).1]
  constructor
  · intro hs p hp
    by_contra! hv
    have he : (residues D p).card = p.val := le_antisymm (card_residues_le D p) hv
    have hz : localFactor D p = 0 := by
      have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
      simp [localFactor, he, hp0]
    have hmem : p ∈ primesThrough y := (mem_primesThrough p y).mpr (by omega)
    have hh : headProduct D y = 0 := by
      unfold headProduct
      exact Finset.prod_eq_zero hmem hz
    rw [hh, zero_mul] at hs
    exact (lt_irrefl 0 hs)
  · intro hs
    apply mul_pos _ (Real.exp_pos _)
    unfold headProduct
    apply Finset.prod_pos
    intro p _
    have hv : (residues D p).card < p.val := by
      by_cases hp : p.val ≤ D.card
      · exact hs p hp
      · exact card_image_le.trans_lt (lt_of_not_ge hp)
    have hq : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hp : (0 : ℝ) < p.val := by linarith
    have hv' : ((residues D p).card : ℝ) < p.val := by exact_mod_cast hv
    unfold localFactor
    exact div_pos (sub_pos.mpr ((div_lt_one hp).mpr hv'))
      (pow_pos (sub_pos.mpr ((div_lt_one hp).mpr hq)) _)

/--
info: 'RiemannResearch.Analysis.Gallagher.fixed_series_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_series_pos_iff

end RiemannResearch.Analysis.Gallagher
