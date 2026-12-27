import RiemannResearch.Analysis.ShortDivisorCalibration
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Short divisors at shift two

Source: user-provided argument for Mixed paper 441, following
ShortDivisorCalibration and the uniform GRH progression theorem.
We use the discrete Abel main term. See ShortDivisorGRH.md for the
Euler product, the passage to an integral, and the Mellin window.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.ShortDivisorGRH
open RiemannResearch.NumberTheory.GRHProgressions

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def mass (d n : ℕ) : ℝ := if d ∣ n + 2 then primeLog n else 0

def err (d N : ℕ) : ℝ :=
  (∑ n ∈ range (N+1), mass d n) - (N : ℝ) / d.totient

def weight (d n : ℕ) := Real.log (n+2 : ℕ) - Real.log d

def moduli (D : ℕ) := (Icc 1 D).filter (fun d => Odd d)

def primes (X Y : ℕ) := (Ioc X Y).filter Nat.Prime

def small (X Y D : ℕ) : ℝ :=
  ∑ p ∈ primes X Y, Real.log p * ∑ d ∈ (p+2).divisors,
    if d ≤ D then (μ d : ℝ) * weight d p else 0

def large (X Y D : ℕ) : ℝ :=
  ∑ p ∈ primes X Y, Real.log p * ∑ d ∈ (p+2).divisors,
    if D < d then (μ d : ℝ) * weight d p else 0

def powers (X Y : ℕ) : ℝ :=
  ∑ p ∈ primes X Y, if (p+2).Prime then 0 else Real.log p * Λ (p+2)

def pairs (X Y : ℕ) : ℝ :=
  ∑ p ∈ primes X Y, if (p+2).Prime then Real.log p * Real.log (p+2 : ℕ) else 0

def model (X Y D : ℕ) : ℝ :=
  ∑ d ∈ moduli D, (μ d : ℝ) * ∑ n ∈ Ioc X Y, weight d n * (1 / (d.totient : ℝ))

def psiRow (d N : ℕ) : ℝ := ∑ n ∈ range (N+1), if d ∣ n+2 then Λ n else 0

theorem remove_powers (d N : ℕ) :
    |psiRow d N - ∑ n ∈ range (N+1), mass d n| ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have hr : range (N+1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_insert,mem_range,mem_Ioc]
    omega
  rw [psiRow, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter, hr,
    sum_insert (by simp),sum_insert (by simp)]
  simp only [mass, primeLog, show Λ 0 = 0 by simp, ite_self, Nat.not_prime_zero,
    if_false, zero_add, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases hp : n.Prime
  · simp [hp,vonMangoldt_apply_prime hp]
  · by_cases h : d ∣ n+2 <;> simp [hp,h,abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

theorem theta_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ d N : ℕ, 0 < d → Odd d → 2 ≤ N →
      |err d N| ≤ C * Real.sqrt N * (1 + Real.log (2 * (d : ℝ) * N) ^ 2) := by
  obtain ⟨c,hc,ap⟩ := progression_error grh
  obtain ⟨b,hb⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨c + |b|, by positivity, ?_⟩
  intro d N hd ho hn
  let _ : NeZero d := ⟨hd.ne'⟩
  let a : ZMod d := -2
  have hu : IsUnit a := by
    have h := (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr ho)
    simpa [a] using h.neg
  have hu' : a.val.Coprime d := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using hu)
  have he := ap d a.val N hd hu' hn
  have hp : (∑ n ∈ (range (N+1)).filter (fun n => n % d = a.val % d), Λ n) =
      psiRow d N := by
    rw [sum_filter,psiRow]
    refine sum_congr rfl fun n _ => ?_
    have heq : n % d = a.val % d ↔ d ∣ n+2 := by
      rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
      change (n : ZMod d) = -2 ↔ d ∣ n+2
      rw [eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat]
    simp only [heq]
  rw [hp] at he
  have hrem := (remove_powers d N).trans ((hb N).trans
    (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.sqrt_nonneg _)))
  unfold err
  refine (abs_sub_le _ (psiRow d N) _).trans ?_
  rw [abs_sub_comm _ (psiRow d N)]
  refine (add_le_add hrem he).trans ?_
  nlinarith only [show 0 ≤ c * Real.sqrt N by positivity,
    show 0 ≤ |b| * Real.sqrt N * Real.log (2 * (d : ℝ) * N) ^ 2 by positivity]

theorem err_step (d n : ℕ) :
    err d (n+1) - err d n = mass d (n+1) - 1 / (d.totient : ℝ) := by
  unfold err
  rw [sum_range_succ]
  push_cast
  ring

theorem abel (d X Y : ℕ) (hxy : X ≤ Y) :
    (∑ n ∈ Ioc X Y, weight d n * (mass d n - 1 / (d.totient : ℝ))) =
      weight d Y * err d Y - weight d X * err d X -
        ∑ n ∈ Ioc X Y, (weight d n - weight d (n-1)) * err d (n-1) := by
  induction Y, hxy using Nat.le_induction with
  | base => simp
  | succ Y h ih =>
    rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, ih, ← err_step, Nat.add_sub_cancel]
    ring

theorem weight_mono (d : ℕ) : Monotone (weight d) := by
  intro a b hab
  unfold weight
  exact sub_le_sub (Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hab 2)) le_rfl

theorem abel_bound {d X Y : ℕ} (hd : 0 < d) (hdx : d ≤ X) (hxy : X ≤ Y)
    {B : ℝ} (hb : ∀ n : ℕ, X ≤ n → n ≤ Y → |err d n| ≤ B) :
    |∑ n ∈ Ioc X Y, weight d n * (mass d n - 1 / (d.totient : ℝ))| ≤
      2 * Real.log (Y+2 : ℕ) * B := by
  have hB := (abs_nonneg _).trans (hb X le_rfl hxy)
  have hx : 0 ≤ weight d X := sub_nonneg.mpr
    (Real.log_le_log (by positivity) (by exact_mod_cast (show d ≤ X+2 by omega)))
  have hy := hx.trans (weight_mono d hxy)
  have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have htel : (∑ n ∈ Ioc X Y, (weight d n - weight d (n-1))) =
      weight d Y - weight d X := by
    clear hb hy
    induction Y, hxy using Nat.le_induction with
    | base => simp
    | succ Y h ih =>
      rw [sum_Ioc_succ_top h, ih, Nat.add_sub_cancel]
      ring
  have hrem : |∑ n ∈ Ioc X Y, (weight d n - weight d (n-1)) * err d (n-1)| ≤
      (weight d Y - weight d X) * B := by
    rw [← htel, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (weight_mono d (Nat.sub_le n 1)))]
    exact mul_le_mul_of_nonneg_left (hb _ (by omega) (by omega))
      (sub_nonneg.mpr (weight_mono d (Nat.sub_le n 1)))
  rw [abel d X Y hxy]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hrem).trans ?_)
  rw [abs_mul,abs_of_nonneg hy,abs_mul,abs_of_nonneg hx]
  have e₁ := mul_le_mul_of_nonneg_left (hb Y hxy le_rfl) hy
  have e₂ := mul_le_mul_of_nonneg_left (hb X le_rfl hxy) hx
  unfold weight at *
  linarith only [e₁,e₂,mul_nonneg hd0 hB]

theorem small_exchange {X : ℕ} (hx : 2 ≤ X) (Y D : ℕ) :
    small X Y D = ∑ d ∈ moduli D, (μ d : ℝ) * ∑ n ∈ Ioc X Y, weight d n * mass d n := by
  have eq (p : ℕ) (hp : p ∈ primes X Y) :
      ((p+2).divisors.filter (fun d => d ≤ D)) =
      ((moduli D).filter (fun d => d ∣ p+2)) := by
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    have hxp := (mem_Ioc.mp h).1
    have ho := hp'.odd_of_ne_two (by omega)
    have ho' : Odd (p+2) := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨k+1, by omega⟩
    ext d
    simp only [mem_filter, Nat.mem_divisors, moduli, mem_Icc]
    refine ⟨fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega),h.2⟩,
      ?_⟩,h.1.1⟩, fun h => ⟨⟨h.2,by omega⟩,h.1.1.2⟩⟩
    exact Odd.of_dvd_nat ho' h.1.1
  calc
    small X Y D = ∑ p ∈ primes X Y, Real.log p *
        ∑ d ∈ moduli D, if d ∣ p+2 then (μ d : ℝ) * weight d p else 0 := by
          unfold small
          refine sum_congr rfl fun p hp => ?_
          rw [← sum_filter, eq p hp, sum_filter]
    _ = _ := by
      rw [primes,sum_filter]
      simp only [mul_sum]
      rw [sum_comm (s := moduli D)]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n.Prime
      · rw [if_pos hn]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : d ∣ n+2 <;> simp [mass,primeLog,hd,hn]
        ring
      · simp [mass,primeLog,hn]

def budget (C : ℝ) (Y D : ℕ) :=
  C * Real.sqrt Y * (1 + Real.log (2 * (D : ℝ) * Y) ^ 2)

theorem calibration_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y D : ℕ, 2 ≤ X → X ≤ Y → D ≤ X →
    |small X Y D - model X Y D| ≤
      D * (2 * Real.log (Y+2 : ℕ) * budget C Y D) := by
  obtain ⟨C,hC,he⟩ := theta_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X Y D hx hxy hd
  have hc : (moduli D).card ≤ D := by
    refine (card_filter_le _ _).trans ?_
    simp [Nat.card_Icc]
  have hb : 0 ≤ 2 * Real.log (Y+2 : ℕ) * budget C Y D := by
    have hl := Real.log_natCast_nonneg (Y+2)
    unfold budget
    positivity
  rw [small_exchange hx,model,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ moduli D, 2 * Real.log (Y+2 : ℕ) * budget C Y D := by
      refine sum_le_sum fun d h => ?_
      obtain ⟨hdo,ho⟩ := mem_filter.mp h
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hdo
      rw [← mul_sub, ← sum_sub_distrib, abs_mul]
      simp only [← mul_sub]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
      refine abel_bound hd₁ (hd₂.trans hd) hxy ?_
      intro n hxn hny
      have hn := hx.trans hxn
      have hn0 : 0 < n := by omega
      have hd0 : 0 < d := hd₁
      have hlog : 0 ≤ Real.log (2 * (d : ℝ) * n) :=
        Real.log_nonneg (by exact_mod_cast
          (show 1 ≤ 2*d*n from Nat.one_le_iff_ne_zero.mpr (by positivity)))
      have hlog' : Real.log (2 * (d : ℝ) * n) ≤ Real.log (2 * (D : ℝ) * Y) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd₂) hny
      exact (he d n hd₁ ho hn).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hny)) hC.le)
        (add_le_add le_rfl (pow_le_pow_left₀ hlog hlog' 2)) (by positivity) (by positivity))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb

theorem balance (X Y D : ℕ) :
    small X Y D + large X Y D = powers X Y + pairs X Y := by
  unfold small large powers pairs
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add]
  have h := ShortDivisorCalibration.sharp_split (p+2) (D : ℝ)
  simp only [Nat.cast_le, Nat.cast_lt] at h
  unfold weight
  rw [h]
  by_cases hp : (p+2).Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · simp [hp]

theorem hit_iff (X Y D : ℕ) :
    powers X Y - small X Y D < large X Y D ↔
      ∃ p ∈ primes X Y, (p+2).Prime := by
  have h := balance X Y D
  have he : powers X Y - small X Y D < large X Y D ↔ 0 < pairs X Y := by
    constructor <;> intro ht <;> linarith
  rw [he, pairs]
  constructor
  · intro ht
    by_contra! hn
    have hz : (∑ p ∈ primes X Y, if (p+2).Prime then
        Real.log p * Real.log (p+2 : ℕ) else 0) = 0 :=
      sum_eq_zero fun p hp => if_neg (hn p hp)
    exact ht.ne' hz
  · rintro ⟨p,hp,hq⟩
    have pos (m : ℕ) (hm : m.Prime) : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast hm.one_lt)
    refine sum_pos' (fun n hn => ?_) ⟨p,hp,?_⟩
    · split
      · exact (mul_pos (pos n (mem_filter.mp hn).2) (pos (n+2) (by assumption))).le
      · exact le_rfl
    · rw [if_pos hq]
      exact mul_pos (pos p (mem_filter.mp hp).2) (pos (p+2) hq)

/-- Arbitrary varying cutoff, and no positive-density hypothesis. -/
theorem cofinal (D : ℕ → ℕ) :
    (∀ N : ℕ, ∃ X ≥ N, powers X (9*X/8) - small X (9*X/8) (D X) <
      large X (9*X/8) (D X)) ↔
      ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  simp only [hit_iff, primes, mem_filter, mem_Ioc]
  constructor
  · intro h N
    obtain ⟨X,hX,p,⟨⟨hp,_⟩,hpr⟩,hq⟩ := h N
    exact ⟨p,by omega,hpr,hq⟩
  · intro h N
    obtain ⟨p,hp,hpr,hq⟩ := h (N+8)
    exact ⟨p-1,by omega,p,⟨⟨by omega, by omega⟩,hpr⟩,hq⟩

def zeroth (D : ℕ) : ℝ := ∑ d ∈ moduli D, (μ d : ℝ) / d.totient

def first (D : ℕ) : ℝ := ∑ d ∈ moduli D, (μ d : ℝ) / d.totient * Real.log d

theorem model_exact (X Y D : ℕ) :
    model X Y D = ∑ n ∈ Ioc X Y, (zeroth D * Real.log (n+2 : ℕ) - first D) := by
  unfold model zeroth first weight
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => ?_
  ring

theorem model_bound (X Y D : ℕ) (c : ℝ) :
    |model X Y D - ((Y-X : ℕ) : ℝ) * c| ≤
      ((Y-X : ℕ) : ℝ) * (|zeroth D| * Real.log (Y+2 : ℕ) + |first D + c|) := by
  have he (z : ℝ) : ((Y-X : ℕ) : ℝ) * z = ∑ _n ∈ Ioc X Y, z := by
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [model_exact, he c, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  rw [sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) le_rfl
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right (mem_Ioc.mp hn).2 2

def cost (C c : ℝ) (X Y D : ℕ) :=
  D * (2 * Real.log (Y+2 : ℕ) * budget C Y D) +
    ((Y-X : ℕ) : ℝ) * (|zeroth D| * Real.log (Y+2 : ℕ) + |first D + c|)

theorem finite_error (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y D : ℕ, 2 ≤ X → X ≤ Y → D ≤ X →
      ∀ c : ℝ, |small X Y D - ((Y-X : ℕ) : ℝ) * c| ≤ cost C c X Y D := by
  obtain ⟨C,hC,h⟩ := calibration_of_GRH grh
  exact ⟨C,hC,fun X Y D hx hxy hd c =>
    (abs_sub_le _ (model X Y D) _).trans
      (add_le_add (h X Y D hx hxy hd) (model_bound X Y D c))⟩

theorem sufficient (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y D : ℕ, 2 ≤ X → X ≤ Y → D ≤ X →
      ∀ c : ℝ, powers X Y - ((Y-X : ℕ) : ℝ) * c + cost C c X Y D < large X Y D →
        ∃ p ∈ primes X Y, (p+2).Prime := by
  obtain ⟨C,hC,h⟩ := finite_error grh
  refine ⟨C,hC,?_⟩
  intro X Y D hx hxy hd c hL
  rw [← hit_iff X Y D]
  linarith only [hL,(abs_le.mp (h X Y D hx hxy hd c)).1]

theorem powers_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y : ℕ,
      powers X Y ≤ Real.log Y * (c * Real.sqrt (Y+2 : ℕ)) := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨1 + |c|, by positivity, ?_⟩
  intro X Y
  let e (n : ℕ) := Λ n - primeLog n
  have he (n : ℕ) : 0 ≤ e n := by
    by_cases h : n.Prime
    · simp [e,primeLog,h,vonMangoldt_apply_prime h]
    · simpa [e,primeLog,h] using (vonMangoldt_nonneg (n := n))
  have hsub : (primes X Y).image (fun p => p+2) ⊆ Ioc 0 (Y+2) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hy := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hs : (∑ p ∈ primes X Y, e (p+2)) ≤ c * Real.sqrt (Y+2 : ℕ) := by
    refine le_trans ?_ (hc (Y+2 : ℕ))
    rw [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter, ← sum_sub_distrib]
    have hi := sum_le_sum_of_subset_of_nonneg (f := e) hsub (fun i _ _ => he i)
    rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)] at hi
    exact hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_right (show c ≤ 1 + |c| by linarith [le_abs_self c])
      (Real.sqrt_nonneg _))) (Real.log_natCast_nonneg Y))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2
  have hpy := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hl : Real.log p ≤ Real.log Y :=
    Real.log_le_log (Nat.cast_pos.mpr hp'.pos) (Nat.cast_le.mpr hpy)
  by_cases h : (p+2).Prime
  · simp [e, primeLog, h, vonMangoldt_apply_prime h]
  · simpa [e, primeLog, h] using mul_le_mul_of_nonneg_right hl (he (p+2))

#print axioms remove_powers
#print axioms theta_of_GRH
#print axioms err_step
#print axioms abel
#print axioms weight_mono
#print axioms abel_bound
#print axioms small_exchange
#print axioms calibration_of_GRH
#print axioms balance
#print axioms hit_iff
#print axioms cofinal
#print axioms model_exact
#print axioms model_bound
#print axioms finite_error
#print axioms sufficient
#print axioms powers_bound

run_cmd do
  for decl in [``remove_powers,
      ``theta_of_GRH,
      ``err_step,
      ``abel,
      ``weight_mono,
      ``abel_bound,
      ``small_exchange,
      ``calibration_of_GRH,
      ``balance,
      ``hit_iff,
      ``cofinal,
      ``model_exact,
      ``model_bound,
      ``finite_error,
      ``sufficient,
      ``powers_bound] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.ShortDivisorGRH
