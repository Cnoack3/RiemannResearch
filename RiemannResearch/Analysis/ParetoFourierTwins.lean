/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.FMZBandReconstruction
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Group.Integral

/-!
# Pareto input and additive Fourier inversion for twins

Source: the user's Twin_Prime_Mask.pdf, p. 2. The free translation in
the first row preserves the starting index through the cross integral.
The second inverse transform gives the whole weighted indicator.
No primality assumption, distribution conjecture or limit theorem
is used to compute the Fourier coefficients.
-/

noncomputable section
open Finset MeasureTheory AddCircle
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.ParetoFourierTwins
open PrimeWordSampling FMZBands
local notation "ν" => (@AddCircle.haarAddCircle 1 inferInstance)
abbrev CircleOne := AddCircle (1 : ℝ)

def jump (n : ℕ) (f : ℕ → ℝ) : ℝ := f 1 - (f n - f (n-1))

theorem jump_row {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) :
    jump n (ParetoTwin.row d) = if d ∣ n then 1 else 0 := by
  have hu : ParetoTwin.row d 1 = 1 / (d : ℝ) := by
    simp [ParetoTwin.row, Nat.mod_eq_of_lt (show 1 < d by omega)]
  rw [jump, ParetoTwin.row_jump hn hd, hu, sub_sub_cancel]

def atoms (D : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ D, a d * ParetoTwin.row d k

theorem jump_atoms (n : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) :
    jump n (atoms D a) = ∑ d ∈ D, a d * jump n (ParetoTwin.row d) := by
  simp only [jump, atoms, mul_sub, sum_sub_distrib]

/-- The d=1 summand vanishes because log 1 = 0. -/
def mangoldt (N n : ℕ) : ℝ :=
  -jump n (atoms (Icc 1 N)
    (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log d))

theorem mangoldt_exact {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    mangoldt N n = ArithmeticFunction.vonMangoldt n := by
  have he : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans hN⟩,hd⟩
    · exact fun h => ⟨h.2,hn.ne'⟩
  have hm := ArithmeticFunction.sum_moebius_mul_log_eq (n:=n)
  simp only [ArithmeticFunction.log_apply,he,sum_filter] at hm
  rw [mangoldt,jump_atoms,neg_eq_iff_eq_neg,← hm]
  apply sum_congr rfl
  intro d hd
  by_cases h : d = 1
  · simp [h]
  · have hl := (mem_Icc.mp hd).1
    rw [jump_row hn (by omega : 2 ≤ d)]
    by_cases hv : d ∣ n <;> simp [hv]

/-- The separate power mask excludes proper powers. -/
def bit (N n : ℕ) := FMZBands.mask n * (mangoldt N n / Real.log n)

theorem bit_exact {N n : ℕ} (hn : 1 < n) (hN : n ≤ N) :
    bit N n = primeBit n := by
  rw [bit,mangoldt_exact (by omega) hN]
  exact mask_bit hn

def screen (R : ℕ) (a : ℕ → ℝ) (n : ℕ) := 1 + jump n (atoms (Icc 2 R) a)

theorem screen_prime {R n : ℕ} (a : ℕ → ℝ) (hp : n.Prime) (hr : R < n) :
    screen R a n = 1 := by
  rw [screen,jump_atoms]
  have hh (d : ℕ) (hd : d ∈ Icc 2 R) : a d * jump n (ParetoTwin.row d) = 0 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    have hnd : ¬ d ∣ n := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with e|e <;> omega
    rw [jump_row hp.pos hl,if_neg hnd,mul_zero]
  rw [sum_eq_zero hh,add_zero]

/-- Each coefficient is indexed by the lower endpoint, even in the upper row. -/
def lower (N R : ℕ) (a c : ℕ → ℝ) (n : ℕ) :=
  Real.sqrt (c n) * bit N n * screen R a (n+2)

def upper (N R : ℕ) (a c : ℕ → ℝ) (n : ℕ) :=
  Real.sqrt (c n) * bit N (n+2) * screen R a n

def Valid (I : Finset ℕ) (N R : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n ∈ I, 1 < n ∧ R < n ∧ n + 2 ≤ N ∧ 0 ≤ c n

theorem product {N R n : ℕ} {c : ℕ → ℝ} (a : ℕ → ℝ)
    (h : 1 < n ∧ R < n ∧ n + 2 ≤ N ∧ 0 ≤ c n) :
    lower N R a c n * upper N R a c n = c n * (primeBit n * primeBit (n+2)) := by
  obtain ⟨hn,hr,hN,hc⟩ := h
  rw [lower,upper,bit_exact hn (by omega),bit_exact (by omega) hN]
  by_cases hp : n.Prime
  · by_cases hq : (n+2).Prime
    · rw [screen_prime a hp hr,screen_prime a hq (by omega : R < n+2)]
      simpa [primeBit,hp,hq,pow_two] using Real.sq_sqrt hc
    · simp [primeBit,hq]
  · simp [primeBit,hp]

/-- The second row is synthesized at its physical sites n+2. -/
def shiftedWave (I : Finset ℕ) (v : ℕ → ℝ) (x : CircleOne) : ℂ :=
  ∑ n ∈ I, (v n : ℂ) * fourier ((n:ℤ) + 2) x

theorem realign (I : Finset ℕ) (v : ℕ → ℝ) (x : CircleOne) :
    fourier (-2) x * shiftedWave I v x = wave I v x := by
  rw [shiftedWave, wave, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, ← fourier_add, show (-2:ℤ)+((n:ℤ)+2) = n by omega]

/-- The Fourier cross integral with an extra translation t. -/
def cross (I : Finset ℕ) (u v : ℕ → ℝ) (t : CircleOne) : ℂ :=
  ∫ x, conj (fourier (-2) x * shiftedWave I v x) * wave I u (x+t) ∂ν

private theorem character_add (k : ℤ) (x t : CircleOne) :
    fourier k (x+t) = fourier k x * fourier k t := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

theorem cross_eq_wave (I : Finset ℕ) (u v : ℕ → ℝ) :
    cross I u v = wave I (fun n => u n * v n) := by
  funext t
  have hexp (x : CircleOne) : conj (wave I v x) * wave I u (x+t) =
      ∑ n ∈ I, (u n : ℂ) * fourier (n:ℤ) t *
        conj (fourier (-(n:ℤ)) x * wave I v x) := by
    change conj (wave I v x) * (∑ n ∈ I, (u n : ℂ) * fourier (n:ℤ) (x+t)) = _
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [character_add, map_mul, fourier_neg, starRingEnd_self_apply]
    ring
  unfold cross
  simp_rw [realign,hexp]
  rw [integral_finsetSum]
  · unfold wave
    refine sum_congr rfl fun n hn => ?_
    rw [integral_const_mul,integral_conj]
    have he := wave_coeff I v hn
    simp only [fourierCoeff,smul_eq_mul,wave] at he
    rw [he,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  · intro n _
    exact (show Continuous (fun x => (u n : ℂ) * fourier (n:ℤ) t *
      conj (fourier (-(n:ℤ)) x * wave I v x)) by
      unfold wave; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The entire transform is independent of the divisor mask. -/
def signal (I : Finset ℕ) (N R : ℕ) (a c : ℕ → ℝ) :=
  cross I (lower N R a c) (upper N R a c)

theorem signal_eq {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    signal I N R a c = wave I (fun n => c n * (primeBit n * primeBit (n+2))) := by
  rw [signal,cross_eq_wave]
  funext t
  unfold wave
  exact sum_congr rfl fun n hn => by dsimp only; rw [product a (h n hn)]

/-- Inverting in t recovers the weight at each twin start and zero elsewhere in I. -/
theorem inverse {I : Finset ℕ} {N R n : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) (hn : n ∈ I) :
    fourierCoeff (signal I N R a c) (n:ℤ) =
      if n.Prime ∧ (n+2).Prime then (c n : ℂ) else 0 := by
  rw [signal_eq h, wave_coeff _ _ hn]
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;> simp [primeBit,hp,hq]

def mass (I : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, c n * (primeBit n * primeBit (n+2))

theorem at_zero {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    signal I N R a c 0 = (mass I c : ℂ) := by
  rw [signal_eq h]
  simp only [wave,fourier_eval_zero,mul_one,mass,Complex.ofReal_sum]

theorem signal_parseval {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    (∫ t, ‖signal I N R a c t‖ ^ 2 ∂ν) = mass I (fun n => c n ^ 2) := by
  rw [signal_eq h,FMZBands.parseval,mass]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;> simp [primeBit,hp,hq]

def diagonal (I : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  ((∫ x, ‖wave I u x‖ ^ 2 ∂ν) + ∫ x, ‖shiftedWave I v x‖ ^ 2 ∂ν) / 2

def loss (I : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∫ x, ‖wave I u x - fourier (-2) x * shiftedWave I v x‖ ^ 2 ∂ν) / 2

theorem balance {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    diagonal I (lower N R a c) (upper N R a c) -
      loss I (lower N R a c) (upper N R a c) = mass I c := by
  have hv (v : ℕ → ℝ) (x : CircleOne) : ‖shiftedWave I v x‖ = ‖wave I v x‖ := by
    rw [← realign, norm_mul]
    simp [fourier_apply, Circle.norm_coe]
  unfold diagonal loss
  simp_rw [realign,wave_sub,hv]
  rw [FMZBands.parseval,FMZBands.parseval,FMZBands.parseval,← sum_add_distrib,
    sum_div,sum_div,← sum_sub_distrib,mass]
  refine sum_congr rfl fun n hn => ?_
  rw [← product a (h n hn)]
  ring

theorem lower_iff_upper {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) (B : ℝ) :
    B ≤ mass I c ↔ loss I (lower N R a c) (upper N R a c) ≤
      diagonal I (lower N R a c) (upper N R a c) - B := by
  rw [← balance h a]
  constructor <;> intro hb <;> linarith

/-- Full dyadic window including both possible overhanging partners. -/
theorem dyadic_inverse_energy {X R : ℕ} (hx : 1 ≤ X) (hr : R ≤ X) (a : ℕ → ℝ) :
    (∫ t, ‖signal (Ioc X (2*X)) (2*X+2) R a (fun _ => 1) t‖ ^ 2 ∂ν) =
      (twinCount (Ioc X (2*X)) : ℝ) := by
  have h : Valid (Ioc X (2*X)) (2*X+2) R (fun _ => 1) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨hx.trans_lt hl, hr.trans_lt hl, by omega, zero_le_one⟩
  rw [signal_parseval h, count_bits, mass]
  simp

/-- Twice the loss after translating just the lower Fourier row. -/
def power (I : Finset ℕ) (u v : ℕ → ℝ) (t : CircleOne) : ℝ :=
  ∫ x, ‖wave I u (x+t) - fourier (-2) x * shiftedWave I v x‖ ^ 2 ∂ν

private theorem int_of_cont {E : Type*} [NormedAddCommGroup E] {f : CircleOne → E}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem power_eq (I : Finset ℕ) (u v : ℕ → ℝ) (t : CircleOne) :
    power I u v t = (∫ x, ‖wave I u x‖ ^ 2 ∂ν) +
      (∫ x, ‖wave I v x‖ ^ 2 ∂ν) - 2 * (cross I u v t).re := by
  have ha : Integrable (fun x => ‖wave I u (x+t)‖ ^ 2) ν :=
    int_of_cont (((continuous_wave I u).comp (continuous_id.add continuous_const)).norm.pow 2)
  have hb : Integrable (fun x => ‖wave I v x‖ ^ 2) ν :=
    int_of_cont ((continuous_wave I v).norm.pow 2)
  have hc : Integrable (fun x => conj (wave I v x) * wave I u (x+t)) ν := by
    apply int_of_cont
    unfold wave
    fun_prop
  have hd (z w : ℂ) : ‖z-w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (conj w * z).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold power cross
  simp_rw [realign,hd]
  have hab : Integrable (fun x => ‖wave I u (x+t)‖ ^ 2 + ‖wave I v x‖ ^ 2) ν :=
    ha.add hb
  have hr : Integrable (fun x => 2 * (conj (wave I v x) * wave I u (x+t)).re) ν :=
    hc.re.const_mul 2
  have he : (∫ x, (conj (wave I v x) * wave I u (x+t)).re ∂ν) =
      (∫ x, conj (wave I v x) * wave I u (x+t) ∂ν).re := integral_re hc
  rw [integral_sub hab hr,integral_add ha hb, integral_const_mul, he]
  rw [integral_add_right_eq_self (μ := ν) (fun x => ‖wave I u x‖ ^ 2) t]

private theorem conjugate_coeff_zero (I : Finset ℕ) (b : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    fourierCoeff (fun t => conj (wave I b t)) (n : ℤ) = 0 := by
  let f (m : ℕ) (t : CircleOne) := (b m : ℂ) * fourier (-(m:ℤ)) t
  have hf (m : ℕ) (_ : m ∈ I) : Integrable (f m) ν :=
    int_of_cont (by unfold f; fun_prop)
  have he : (fun t => conj (wave I b t)) = ∑ m ∈ I, f m := by
    funext t
    simp only [wave, f, Finset.sum_apply, map_sum, map_mul, Complex.conj_ofReal, fourier_neg]
  rw [he,fourierCoeff.sum I f hf,Finset.sum_apply]
  refine sum_eq_zero fun m _ => ?_
  unfold f
  rw [fourierCoeff.const_mul,fourierCoeff_fourier,
    Pi.single_eq_of_ne (by omega : (n : ℤ) ≠ -(m:ℤ)),mul_zero]

/-- The positive modes of this real nonnegative curve are the negatives of
the matched coefficients. No complex phase of the integrated curve is needed. -/
theorem power_inverse {I : Finset ℕ} {N R n : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) (hn : n ∈ I) :
    fourierCoeff (fun t => (power I (lower N R a c) (upper N R a c) t : ℂ)) (n : ℤ) =
      if n.Prime ∧ (n+2).Prime then -(c n : ℂ) else 0 := by
  let u := lower N R a c
  let v := upper N R a c
  let P := fun t => (power I u v t : ℂ)
  let F := signal I N R a c
  let G := fun t => conj (F t)
  let D := (∫ x, ‖wave I u x‖ ^ 2 ∂ν) + (∫ x, ‖wave I v x‖ ^ 2 ∂ν)
  have hs : Continuous F := by
    unfold F
    rw [signal_eq h]
    exact continuous_wave _ _
  have hg : Continuous G := by unfold G; fun_prop
  have he : P + (F + G) = fun _ => (D : ℂ) := by
    funext t
    change (power I u v t : ℂ) + (F t + conj (F t)) = (D : ℂ)
    rw [power_eq]
    change ((D - 2 * (F t).re : ℝ) : ℂ) + _ = _
    rw [Complex.add_conj]
    push_cast
    ring
  have hp : Continuous P := by
    rw [show P = (fun _ => (D : ℂ)) - (F + G) from eq_sub_of_add_eq he]
    exact continuous_const.sub (hs.add hg)
  have hz := congrArg (fun f : CircleOne → ℂ => fourierCoeff f (n:ℤ)) he
  have hn' := (h n hn).1
  have hd : fourierCoeff (fun _ : CircleOne => (D : ℂ)) (n:ℤ) = 0 := by
    have hc : (fun _ : CircleOne => (D : ℂ)) = fun t => (D : ℂ) * fourier 0 t := by
      funext t
      rw [fourier_zero, mul_one]
    rw [hc,fourierCoeff.const_mul,fourierCoeff_fourier,
      Pi.single_eq_of_ne (by omega : (n:ℤ) ≠ 0),mul_zero]
  rw [fourierCoeff.add (int_of_cont hp) (int_of_cont (hs.add hg)),
    fourierCoeff.add (int_of_cont hs) (int_of_cont hg),Pi.add_apply,Pi.add_apply,
    hd] at hz
  have hg0 : fourierCoeff G (n:ℤ) = 0 := by
    unfold G F
    rw [signal_eq h]
    exact conjugate_coeff_zero _ _ (by omega)
  rw [hg0,add_zero,show fourierCoeff F (n:ℤ) = _ from inverse h a hn] at hz
  change fourierCoeff P (n:ℤ) = _
  rw [eq_neg_of_add_eq_zero_left hz]
  split <;> simp

/-- Lower bound from one translated power measurement. -/
theorem power_gain {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) (t : CircleOne) :
    (power I (lower N R a c) (upper N R a c) t -
      power I (lower N R a c) (upper N R a c) 0) / 4 ≤ mass I c := by
  have hb : ‖signal I N R a c t‖ ≤ mass I c := by
    rw [signal_eq h, wave, mass]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    have hc := (h n hn).2.2.2
    have hv : 0 ≤ c n * (primeBit n * primeBit (n+2)) := by
      unfold primeBit
      split_ifs <;> positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    simp [fourier_apply, Circle.norm_coe]
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [power_eq,power_eq]
  have hz : cross I (lower N R a c) (upper N R a c) 0 = (mass I c : ℂ) := at_zero h a
  rw [hz, Complex.ofReal_re]
  unfold signal at hr
  linarith

/-- A half turn multiplies every odd Fourier mode by -1. -/
def halfTurn : CircleOne := ((1 / 2 : ℝ) : CircleOne)

private theorem half_character (n : ℕ) :
    fourier (n : ℤ) halfTurn = (-1 : ℂ) ^ n := by
  have h : fourier 1 halfTurn = -1 := by
    simpa only [halfTurn, Int.cast_one, div_one, zero_add, fourier_eval_zero] using
      fourier_add_half_inv_index (n:=1) (by decide) (show (0:ℝ) < 1 by norm_num) 0
  induction n with
  | zero => rw [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,h,ih,pow_succ]

theorem at_half {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    signal I N R a c halfTurn = -(mass I c : ℂ) := by
  rw [signal_eq h,wave,mass,Complex.ofReal_sum,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · rcases hp.eq_two_or_odd' with he|ho
    · subst n
      norm_num [primeBit, show ¬Nat.Prime 4 by decide]
    · rw [half_character,ho.neg_one_pow,mul_neg_one]
  · simp [primeBit,hp]

/-- The upper estimate from a translated power is attained at one fixed phase. -/
theorem half_turn_exact {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a : ℕ → ℝ) :
    power I (lower N R a c) (upper N R a c) halfTurn -
      power I (lower N R a c) (upper N R a c) 0 = 4 * mass I c := by
  rw [power_eq,power_eq]
  have hb : cross I (lower N R a c) (upper N R a c) halfTurn = -(mass I c : ℂ) :=
    at_half h a
  have hz : cross I (lower N R a c) (upper N R a c) 0 = (mass I c : ℂ) := at_zero h a
  rw [hb,hz,Complex.neg_re,Complex.ofReal_re]
  ring

def dyadicPower (X R : ℕ) (a : ℕ → ℝ) :=
  power (Ioc X (2*X)) (lower (2*X+2) R a (fun _ => 1))
    (upper (2*X+2) R a (fun _ => 1))

theorem dyadic_power_count {X R : ℕ} (hx : 1 ≤ X) (hr : R ≤ X) (a : ℕ → ℝ) :
    dyadicPower X R a halfTurn - dyadicPower X R a 0 =
      4 * (twinCount (Ioc X (2*X)) : ℝ) := by
  have h : Valid (Ioc X (2*X)) (2*X+2) R (fun _ => 1) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨hx.trans_lt hl,hr.trans_lt hl,by omega,zero_le_one⟩
  unfold dyadicPower
  rw [half_turn_exact h a, count_bits, mass]
  simp

/-- A trial row can be tested against each prime row separately. -/
def rowEnergy (I : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∫ x, ‖wave I f x‖ ^ 2 ∂ν

def trial (I : Finset ℕ) (u v f : ℕ → ℝ) : ℝ :=
  (rowEnergy I f - rowEnergy I (u - f) - rowEnergy I (v - f)) / 2

/-- Exact remainder for any proposed Fourier row, including a fixed row
chosen independently of the prime bits. -/
theorem trial_exact {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a f : ℕ → ℝ) :
    mass I c = trial I (lower N R a c) (upper N R a c) f +
      rowEnergy I (lower N R a c + upper N R a c - f) / 2 := by
  unfold trial rowEnergy mass
  simp only [FMZBands.parseval, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← product a (h n hn)]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- A sufficient lower bound using two separate squared-error estimates. -/
theorem lower_of_trial {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a f : ℕ → ℝ) {B : ℝ}
    (hf : rowEnergy I (lower N R a c - f) + rowEnergy I (upper N R a c - f)
      ≤ rowEnergy I f - 2 * B) : B ≤ mass I c := by
  have hpos : 0 ≤ rowEnergy I (lower N R a c + upper N R a c - f) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [trial_exact h a f]
  unfold trial
  linarith

/-- Excess of the two single-prime samples over the full energy.
The test f can be specified before either prime row is sampled. -/
def surplus (I : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ I, primeBit n * (f n) ^ 2) + (∑ n ∈ I, primeBit (n+2) * (f n) ^ 2) -
    rowEnergy I f

theorem surplus_sum (I : Finset ℕ) (f : ℕ → ℝ) :
    surplus I f = ∑ n ∈ I, (primeBit n + primeBit (n+2) - 1) * (f n) ^ 2 := by
  rw [surplus,rowEnergy,FMZBands.parseval,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- Exact loss in the single-prime test. Only sites missing both primes cost energy. -/
theorem surplus_exact (I : Finset ℕ) (f : ℕ → ℝ) :
    mass I (fun n => (f n) ^ 2) = surplus I f +
      ∑ n ∈ I, (1 - primeBit n) * (1 - primeBit (n+2)) * (f n) ^ 2 := by
  rw [surplus_sum,mass,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- A single-prime bound on the count for any trial row bounded by one. -/
theorem surplus_le_count {I : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ I, (f n) ^ 2 ≤ 1) : surplus I f ≤ (twinCount I : ℝ) := by
  rw [surplus_sum,count_bits]
  refine sum_le_sum fun n hn => ?_
  have := hf n hn
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
    simp only [primeBit,hp,hq,if_true,if_false] <;> nlinarith [sq_nonneg (f n)]

/-- The single-prime test dominates twice the separate-error trial for every mask.
The subtracted squares are restricted to the active sites of each row. -/
theorem surplus_trial_exact {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a f : ℕ → ℝ) :
    surplus I f = 2 * trial I (lower N R a c) (upper N R a c) f +
      ∑ n ∈ I, (primeBit n * (lower N R a c n - f n) ^ 2 +
        primeBit (n+2) * (upper N R a c n - f n) ^ 2) := by
  rw [surplus_sum]
  unfold trial rowEnergy
  simp only [FMZBands.parseval, ← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib,
    Pi.sub_apply]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,_,hu,_⟩ := h n hn
  rw [lower,upper,bit_exact hl (by omega),bit_exact (by omega) hu]
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
    simp only [primeBit,hp,hq,if_true,if_false] <;> ring

theorem twice_trial_le_surplus {I : Finset ℕ} {N R : ℕ} {c : ℕ → ℝ}
    (h : Valid I N R c) (a f : ℕ → ℝ) :
    2 * trial I (lower N R a c) (upper N R a c) f ≤ surplus I f := by
  rw [surplus_trial_exact h a]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun n _ => ?_
  unfold primeBit
  split_ifs <;> positivity

/-- The half-turn autocorrelation in frequency space is the parity imbalance. -/
theorem half_autocorrelation (I : Finset ℕ) (f : ℕ → ℝ) :
    (cross I f f halfTurn).re = ∑ n ∈ I, (-1 : ℝ) ^ n * (f n) ^ 2 := by
  rw [cross_eq_wave,wave,Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [half_character]
  have he : (-1 : ℂ) ^ n = (((-1:ℝ) ^ n : ℝ) : ℂ) := by simp
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- Positive surplus forces a strictly negative half-turn autocorrelation. -/
theorem surplus_le_half {I : Finset ℕ} (hi : ∀ n ∈ I, 2 < n) (f : ℕ → ℝ) :
    surplus I f ≤ -(cross I f f halfTurn).re := by
  rw [surplus_sum,half_autocorrelation,← sum_neg_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn2 := hi n hn
  rcases Nat.even_or_odd n with he|ho
  · have he' := Nat.even_iff.mp he
    have hp : ¬n.Prime := by
      intro hp
      rcases hp.eq_two_or_odd' with h|h
      · omega
      · have := Nat.odd_iff.mp h
        omega
    have hq : ¬(n+2).Prime := by
      intro hq
      rcases hq.eq_two_or_odd' with h|h
      · omega
      · have := Nat.odd_iff.mp h
        omega
    simp [he.neg_one_pow,primeBit,hp,hq]
  · rw [ho.neg_one_pow]
    unfold primeBit
    split_ifs <;> nlinarith [sq_nonneg (f n)]

private theorem prime_class {n : ℕ} (hn : 3 < n) (hp : n.Prime) :
    n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : ¬2 ∣ n := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have h3 : ¬3 ∣ n := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  omega

/-- Above 3, the test must put more squared mass on 5 mod 6 than on all
even sites combined. In particular, uniform energy in the six classes loses
at least a third of the total energy, independently of the mask. -/
theorem surplus_le_six {I : Finset ℕ} (hi : ∀ n ∈ I, 3 < n) (f : ℕ → ℝ) :
    surplus I f ≤ (∑ n ∈ I, if n % 6 = 5 then (f n) ^ 2 else 0) -
      ∑ n ∈ I, if n % 2 = 0 then (f n) ^ 2 else 0 := by
  rw [surplus_sum,← sum_sub_distrib]
  refine sum_le_sum fun n hn => ?_
  have h := hi n hn
  by_cases hp : n.Prime
  · have hx := prime_class h hp
    by_cases hq : (n+2).Prime
    · have hy := prime_class (by omega) hq
      simp only [primeBit,hp,hq,if_true,if_false,show n % 6 = 5 by omega,
        show n % 2 ≠ 0 by omega]
      apply le_of_eq
      ring
    · simp only [primeBit,hp,hq,if_true,if_false,show n % 2 ≠ 0 by omega]
      split_ifs <;> nlinarith [sq_nonneg (f n)]
  · by_cases hq : (n+2).Prime
    · have hy := prime_class (by omega) hq
      simp only [primeBit,hp,hq,if_true,if_false,show n % 2 ≠ 0 by omega]
      split_ifs <;> nlinarith [sq_nonneg (f n)]
    · simp only [primeBit,hp,hq,if_false]
      split_ifs <;> nlinarith [sq_nonneg (f n)]

theorem infinite_of_surplus
    (h : ∀ B : ℕ, ∃ X ≥ B, ∃ f : ℕ → ℝ, 0 < surplus (Ioc X (2*X)) f) :
    Set.Infinite {n : ℕ | n.Prime ∧ (n+2).Prime} := by
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  obtain ⟨X,hX,f,hf⟩ := h B
  apply hf.not_ge
  rw [surplus_sum]
  refine sum_nonpos fun n hn => ?_
  have ht : ¬(n.Prime ∧ (n+2).Prime) :=
    fun hpair => (hX.trans_lt (mem_Ioc.mp hn).1).not_ge (hB (show n ∈
      {k : ℕ | k.Prime ∧ (k+2).Prime} from hpair))
  by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime
  · exact (ht ⟨hp,hq⟩).elim
  all_goals
    simp only [primeBit,hp,hq,if_true,if_false]
    nlinarith [sq_nonneg (f n)]

end RiemannResearch.Analysis.ParetoFourierTwins
