import RiemannResearch.Analysis.JumpHarmonics
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Arithmetic leakage in the mixed cosine comparison

A positive part of the mixed statistic is present on every sufficiently large
block under Dirichlet GRH, even on sites where 15 divides the right argument.
The phase count below uses the spacing of integers within each resonance.
It does not give the cofinal threshold inequality of JumpHarmonics.twins_iff.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.JumpNonTwin
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open JumpHarmonics SignedJumpRigidity DirichletContourReadout
open TwinPowerTransfer TwinDivisorProgressions PrimorialProjection

/-- Sites whose right argument has two distinct prime divisors. -/
def sites (X : ℕ) := (block X).filter (fun n => 15 ∣ n + 2)

def cutoffSin (K : ℕ) : ℝ := 1 / (4096 * (K : ℝ) ^ 3)

def survives (K n : ℕ) : Prop := cutoffSin K ≤ |Real.sin (64 * K * Λ n)|

open scoped Classical in
def kept (X K : ℕ) := (sites X).filter (survives K)

private theorem room : ∀ᶠ X : ℕ in atTop, 8192 * (order X : ℝ)^3 ≤ X := by
  have hd : Tendsto (fun X : ℕ => (Real.log X)^3 / (X : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => (Real.log x)^3 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_pow_atTop (1 : ℝ) 3 (by norm_num)
    exact ht.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (32:ℕ),log_top.eventually (eventually_ge_atTop 1),
    hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 1024000))] with X hx hl hd'
  change (Real.log X)^3 / (X : ℝ) < 1 / 1024000 at hd'
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < X)] at hd'
  have hu : (order X : ℝ) < 4 * Real.log X + 1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * Real.log X)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (order X) : (0:ℝ) ≤ order X)
    (by linarith : (order X : ℝ) ≤ 5 * Real.log X) 3
  linarith

private theorem mass15 (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) / 16 < ∑ n ∈ sites X, Λ n := by
  obtain ⟨C,hC,h⟩ := row_of_GRH grh
  have ht := (envelope_zero 2).const_mul (36*C+2)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (15:ℕ),log_top.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with X hx hl he
  have hx' : (0:ℝ) < X := by positivity
  have hb := (h X 15 (by omega) (by decide)).trans
    (progress_cap hC.le (by omega) hl (by decide) hx)
  have hu : IsUnit (-2 : ZMod 15) := by
    rw [show (-2 : ZMod 15) = ((13:ℕ) : ZMod 15) by decide]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  have hm : model X 15 = (X:ℝ) / 8 := by
    simp only [model, dif_neg (by decide : (15:ℕ) ≠ 0), profile, if_pos hu,
      show Nat.totient 15 = 8 by decide]
    push_cast
    ring
  rw [hm] at hb
  change (36*C+2) * envelope 2 X < 1/16 at he
  rw [envelope,← mul_div_assoc,div_lt_iff₀ hx'] at he
  rw [sites,sum_filter]
  change (X:ℝ) / 16 < row X 15
  linarith [(abs_le.mp hb).1]

private theorem log_cap {X K n : ℕ} (h : Scale X K) (hn : n ∈ block X) :
    Real.log n ≤ K := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  exact (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast (show n ≤ 2 * X + 2 by omega) :
      (n:ℝ) ≤ ↑(2*X+2:ℕ))).trans h.logs

private theorem sin_mul (r : ℕ) (x : ℝ) :
    |Real.sin (r * x)| ≤ r * |Real.sin x| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

private def idx (x : ℝ) := ⌊x / Real.pi + 1/2⌋₊

private theorem nearest {x : ℝ} (hx : 0 ≤ x) :
    (idx x : ℝ) ≤ x + 1/2 ∧ |x - idx x * Real.pi| ≤ 2 * |Real.sin x| := by
  have hp := Real.pi_pos
  have hl : (idx x : ℝ) ≤ x / Real.pi + 1/2 := Nat.floor_le (by positivity)
  have hu : x / Real.pi + 1/2 < (idx x : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · linarith [div_le_self hx (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)]
  have hb : |x - idx x * Real.pi| ≤ Real.pi/2 := by
    have h1 := (le_div_iff₀ hp).mp (show (idx x : ℝ) - 1/2 ≤ x / Real.pi by linarith)
    have h2 := (div_lt_iff₀ hp).mp (show x / Real.pi < (idx x : ℝ) + 1/2 by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := Real.mul_abs_le_abs_sin hb
  rw [Real.sin_sub_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hs
  have hc : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ hp).mpr (by linarith [Real.pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (x - idx x * Real.pi))]

private def tag (K n : ℕ) := idx (64 * K * Real.log n)

private theorem near_zero {X K n : ℕ} (h : Scale X K) (hn : n ∈ block X)
    (hz : Λ n ≠ 0) (hs : ¬ survives K n) :
    tag K n ≤ 64 * K^2 ∧
    |64 * K * Real.log n - tag K n * Real.pi| ≤ 1 / (1024 * (K:ℝ)^2) := by
  have hk := h.hk
  have hk' : (0:ℝ) < K := by linarith
  have hl := log_cap h hn
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by have := (mem_Ioc.mp hn).1; omega))
  obtain ⟨ha,hb⟩ := nearest (show 0 ≤ 64 * K * Real.log n by positivity)
  constructor
  · have ht : (idx (64 * K * Real.log n) : ℝ) < 64 * (K:ℝ)^2 + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hl hk'.le]
    have ht' : tag K n < 64 * K^2 + 1 := by unfold tag; exact_mod_cast ht
    omega
  refine hb.trans ?_
  obtain ⟨p,r,hp,hr,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hz)
  rw [Nat.cast_pow,Real.log_pow] at hl ⊢
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hlp : (1:ℝ)/2 ≤ Real.log p := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le))
    norm_num at h2
    linarith
  have hru : (r:ℝ) ≤ 2*K := by nlinarith [mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg r)]
  unfold survives at hs
  rw [vonMangoldt_apply_pow hr.ne',vonMangoldt_apply_prime hp] at hs
  rw [show 64 * (K:ℝ) * (r * Real.log p) = (r:ℝ) * (64 * K * Real.log p) by ring]
  refine (mul_le_mul_of_nonneg_left (sin_mul r _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hru (lt_of_not_ge hs).le
    (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold cutoffSin
  field_simp
  norm_num

private def stepSize (X K : ℕ) := X / (8192 * K^3) + 1

private theorem no_collision {X K n m : ℕ} (h : Scale X K)
    (hn : n ∈ block X) (hm : m ∈ block X)
    (hn' : Λ n ≠ 0) (hm' : Λ m ≠ 0) (hs : ¬ survives K n) (ht : ¬ survives K m)
    (htg : tag K n = tag K m) (hmod : n ≡ m [MOD stepSize X K]) (hlt : n < m) :
    False := by
  have hk := h.hk
  have hk' : (0:ℝ) < K := by linarith
  have hk0 : 0 < K := by exact_mod_cast hk'
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := (mem_Ioc.mp hn).1; omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn1 := (abs_le.mp (near_zero h hn hn' hs).2).1
  have hm1 := (abs_le.mp (near_zero h hm hm' ht).2).2
  rw [htg] at hn1
  have hlog : Real.log m - Real.log n ≤ 1 / (32768 * (K:ℝ)^3) := by
    have hl : 64 * K * (Real.log m - Real.log n) ≤ 2 / (1024 * (K:ℝ)^2) := by
      rw [show (2:ℝ) / (1024 * (K:ℝ)^2) = 1 / (1024 * (K:ℝ)^2) +
        1 / (1024 * (K:ℝ)^2) by ring]
      linarith only [hn1,hm1]
    field_simp at hl ⊢
    linarith
  have hl : 1 - (n:ℝ) / m ≤ Real.log m - Real.log n := by
    rw [← Real.log_div hm0.ne' hn0.ne']
    simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
  have hu := hl.trans hlog
  field_simp at hu
  have hsep := hmod.add_le_of_lt hlt
  have hd : X < (X / (8192 * K^3) + 1) * (8192 * K^3) :=
    Nat.lt_mul_div_succ X (by positivity : 0 < 8192 * K^3) |>.trans_le (le_of_eq (mul_comm _ _))
  have he : (X:ℝ) < ((m:ℝ) - n) * (8192 * (K:ℝ)^3) := by
    have he' : X < (m-n) * (8192 * K^3) :=
      hd.trans_le (Nat.mul_le_mul_right _ (show stepSize X K ≤ m-n by omega))
    rw [← Nat.cast_sub hlt.le]
    exact_mod_cast he'
  have hm2 : (m:ℝ) ≤ 2 * X := by exact_mod_cast (mem_Ioc.mp hm).2
  linarith only [hu,he,hm2,hx]

private theorem few_bad {X K : ℕ} (h : Scale X K) (hr : 8192 * (K:ℝ)^3 ≤ X)
    (S : Finset ℕ) (hs : ∀ n ∈ S, n ∈ block X ∧ Λ n ≠ 0 ∧ ¬ survives K n) :
    (S.card:ℝ) * K ≤ (X:ℝ) / 32 := by
  let M := stepSize X K
  let f (n : ℕ) := (tag K n, n % M)
  have hcard : S.card ≤ (64 * K^2 + 1) * M := by
    rw [← card_range (64 * K^2 + 1), ← card_range M, ← card_product]
    apply card_le_card_of_injOn f
    · intro n hn
      obtain ⟨hb,hz,ht⟩ := hs n hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (near_zero h hb hz ht).1),
        mem_range.mpr (Nat.mod_lt n (show 0 < M from Nat.succ_pos _))⟩
    intro n hn m hm he
    have ht : tag K n = tag K m := congrArg Prod.fst he
    have hr' : n ≡ m [MOD stepSize X K] := congrArg Prod.snd he
    obtain ⟨hn1,hn2,hn3⟩ := hs n hn
    obtain ⟨hm1,hm2,hm3⟩ := hs m hm
    exact le_antisymm (le_of_not_gt (no_collision h hm1 hn1 hm2 hn2 hm3 hn3 ht.symm hr'.symm))
      (le_of_not_gt (no_collision h hn1 hm1 hn2 hm2 hn3 hm3 ht hr'))
  have hk := h.hk
  have hd : M * (8192 * K^3) ≤ X + 8192 * K^3 := by
    unfold M stepSize
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hd' : (M:ℝ) * (8192 * (K:ℝ)^3) ≤ X + 8192 * (K:ℝ)^3 := by exact_mod_cast hd
  have he : (S.card:ℝ) ≤ (64 * (K:ℝ)^2 + 1) * M := by exact_mod_cast hcard
  have hk2 : 1 ≤ (K:ℝ)^2 := one_le_pow₀ hk
  have hi := mul_le_mul_of_nonneg_right
    (show 64 * (K:ℝ)^2 + 1 ≤ 65 * (K:ℝ)^2 by linarith) (Nat.cast_nonneg M)
  linarith only [mul_le_mul_of_nonneg_right (he.trans hi) (Nat.cast_nonneg K),hd',hr,
    (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

/-- Many non-twin sites avoid the zeros of the packet numerator. -/
theorem many_survive (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) / 32 < ((kept X (order X)).card:ℝ) * order X := by
  classical
  filter_upwards [enough_room, room, mass15 grh] with X h hr hm
  let K := order X
  let S := (sites X).filter fun n => Λ n ≠ 0 ∧ ¬ survives K n
  have hs := few_bad h hr S fun n hn => by
    obtain ⟨hn,hz,ht⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hn).1,hz,ht⟩
  have hub : ∑ n ∈ sites X, Λ n ≤ (∑ _n ∈ S, (K:ℝ)) + ∑ _n ∈ kept X K, (K:ℝ) := by
    unfold S kept
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hle : Λ n ≤ K := vonMangoldt_le_log.trans (log_cap h (mem_filter.mp hn).1)
    by_cases ht : survives K n
    · simpa [ht] using hle
    by_cases hz : Λ n = 0
    · simp [ht,hz]
    simpa [ht,hz] using hle
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hub
  change (X:ℝ) / 32 < ((kept X K).card:ℝ) * K
  change (S.card:ℝ) * K ≤ (X:ℝ) / 32 at hs
  linarith only [hm,hs,hub]

/-- Guaranteed response at a surviving site, before the contour approximation. -/
def floorTerm (X K : ℕ) : ℝ :=
  (16 * (K:ℝ) * X)^2 * (1 / (524288 * (K:ℝ)^5))^(8*K)

private theorem response_nn (X K : ℕ) (u : ℝ) : 0 ≤ response X K u := by
  unfold response
  exact sq_nonneg _

theorem response_lower {X K n : ℕ} (h : Scale X K) (hs : survives K n) :
    floorTerm X K ≤ response X K (-Λ n) := by
  have hk := h.hk
  have hk' : (0:ℝ) < K := by linarith
  let t : ℝ := -Λ n / (2 * K)
  let a : ℝ := 1 / (524288 * (K:ℝ)^5)
  have hw : (width K : ℝ) = 64 * (K:ℝ)^2 := by simp [width]
  have hi := packet_identity (width K) t
  rw [hw,show 2 * (64 * (K:ℝ)^2) * t = -(64 * K * Λ n) by
    unfold t
    field_simp
    <;> ring, Real.sin_neg] at hi
  have hh : a ≤ |Real.sin t| * |packet (width K) t| := by
    have he := congrArg (abs : ℝ → ℝ) hi
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * (64 * (K:ℝ)^2)),
      abs_neg, mul_assoc] at he
    have hu : cutoffSin K ≤ 2 * (64 * (K:ℝ)^2) * (|Real.sin t| * |packet (width K) t|) :=
      le_trans hs he.ge
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2 * (64 * (K:ℝ)^2))
    refine le_trans ?_ hu
    unfold a cutoffSin
    field_simp
    <;> norm_num
  have hb : a ^ (4 * K) ≤ |Real.sin t * packet (width K) t ^ (4 * K)| := by
    rw [abs_mul, abs_pow]
    refine (pow_le_pow_left₀ (by unfold a; positivity) hh (4*K)).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_of_le_one (abs_nonneg _) (Real.abs_sin_le_one t)
      (by
        have hk0 : 0 < K := by exact_mod_cast hk'
        positivity)
  change (16 * (K:ℝ) * X)^2 * a^(8*K) ≤
    (16 * (K:ℝ) * X * Real.sin t * packet (width K) t ^ (4*K))^2
  rw [mul_assoc (16 * (K:ℝ) * X),mul_pow (16 * (K:ℝ) * X)
    (Real.sin t * packet (width K) t ^ (4*K)),show 8*K = 4*K*2 by omega,pow_mul a]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (by unfold a; positivity) hb 2

variable {q : ℕ} [NeZero q]

private theorem right_zero {n : ℕ} (hd : 15 ∣ n + 2) : Λ (n+2) = 0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  intro hp
  obtain ⟨p,r,hp,_,he⟩ := (isPrimePow_nat_iff (n+2)).mp hp
  rw [← he] at hd
  have h3 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 15) hd))
  have h5 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 15) hd))
  omega

private theorem reading (grh : GRH) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : 3 ≤ n) (hd : 15 ∣ n + 2) :
    Tendsto (fun j => delta grh χ j n) atTop (𝓝 (-Λ n)) := by
  have ht : Tendsto (jump grh χ (n+2)) atTop
      (𝓝 ((χ (((n+2:ℕ) : ZMod q)⁻¹) * (χ (n+2:ℕ) * (Λ (n+2) : ℂ))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((all_sites grh χ).choose_spec (n+2) (by omega)).const_mul (χ (((n+2:ℕ) : ZMod q)⁻¹)))
  rw [right_zero hd,Complex.ofReal_zero,mul_zero,mul_zero,Complex.zero_re] at ht
  let ψ : DirichletCharacter ℂ 1 := 1
  have hl : Tendsto (jump grh ψ n) atTop
      (𝓝 ((ψ ((n : ZMod 1)⁻¹) * (ψ n * (Λ n : ℂ))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((all_sites grh ψ).choose_spec n hn).const_mul (ψ ((n : ZMod 1)⁻¹)))
  have hu : IsUnit (n : ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr (by simp)
  rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one, one_mul,
    Complex.ofReal_re] at hl
  rw [← zero_sub (Λ n)]
  exact ht.sub hl

/-- Part of the *actual* test restricted to the fixed progression. -/
def partialTest (grh : GRH) (χ : DirichletCharacter ℂ q) (X K j : ℕ) : ℝ :=
  ∑ n ∈ sites X, response X K (delta grh χ j n)

def partialLimit (X K : ℕ) : ℝ := ∑ n ∈ sites X, response X K (-Λ n)

theorem partial_tendsto (grh : GRH) (χ : DirichletCharacter ℂ q) {X K : ℕ}
    (h : Scale X K) :
    Tendsto (partialTest grh χ X K) atTop (𝓝 (partialLimit X K)) := by
  have hc : Continuous (response X K) := by
    unfold response packet
    fun_prop
  unfold partialTest partialLimit
  apply tendsto_finsetSum
  intro n hn
  obtain ⟨hb,hd⟩ := mem_filter.mp hn
  have hx := h.hx
  have hl := (mem_Ioc.mp hb).1
  exact (hc.tendsto _).comp (reading grh χ (by omega : 3 ≤ n) hd)

theorem partial_le (grh : GRH) (χ : DirichletCharacter ℂ q) (X K j : ℕ) :
    partialTest grh χ X K j ≤ measured grh χ X K j := by
  rw [measured,test_eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => response_nn _ _ _)

private theorem partial_cap {X K : ℕ} (h : Scale X K) :
    partialLimit X K ≤ 1 / (X : ℝ)^3 := by
  have hk := h.hk
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hu : partialLimit X K ≤ ∑ _n ∈ sites X, 1 / (X:ℝ)^4 := by
    refine sum_le_sum fun n hn => ?_
    have hle := vonMangoldt_le_log.trans (log_cap h (mem_filter.mp hn).1)
    apply far_response h
    · rwa [abs_neg, abs_of_nonneg vonMangoldt_nonneg]
    by_cases hz : Λ n = 0
    · exact .inl (by rw [hz,neg_zero])
    right
    rw [abs_neg,abs_of_nonneg vonMangoldt_nonneg]
    obtain ⟨p,r,hp,hr,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hz)
    rw [vonMangoldt_apply_pow hr.ne',vonMangoldt_apply_prime hp]
    have hl : (1:ℝ)/2 ≤ Real.log p := by
      have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le))
      norm_num at h2
      linarith
    nlinarith
  rw [sum_const,nsmul_eq_mul] at hu
  have hcard : (sites X).card ≤ X := (card_le_card (filter_subset _ _)).trans_eq (card_block X)
  refine hu.trans ?_
  field_simp
  exact_mod_cast hcard

/-- Lower bound for the restricted test after allowing half the limiting margin. -/
def margin (X K : ℕ) : ℝ := (X:ℝ) / (64 * K) * floorTerm X K

/-- The positive contribution is present on every sufficiently large block for
every character. The required contour index may depend on X and the character. -/
theorem actual_bounds (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ᶠ j : ℕ in atTop,
        0 < margin X (order X) ∧
        margin X (order X) < partialTest grh χ X (order X) j ∧
        partialTest grh χ X (order X) j < 2 / (X:ℝ)^3 ∧
        partialTest grh χ X (order X) j ≤ measured grh χ X (order X) j := by
  classical
  filter_upwards [enough_room,many_survive grh] with X h hs
  intro q inst χ
  let K := order X
  have hk : (1:ℝ) ≤ K := h.hk
  have hk' : (0:ℝ) < K := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hp : 0 < floorTerm X K := by unfold floorTerm; positivity
  have hlo : margin X K < partialLimit X K := by
    have hc : (X:ℝ) / (64*K) < ((kept X K).card:ℝ) := by
      change (X:ℝ) / 32 < ((kept X K).card:ℝ) * K at hs
      rw [div_lt_iff₀ (by positivity)]
      linarith
    calc
      _ < ((kept X K).card:ℝ) * floorTerm X K := mul_lt_mul_of_pos_right hc hp
      _ = ∑ _n ∈ kept X K, floorTerm X K := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ kept X K, response X K (-Λ n) :=
        sum_le_sum (fun _ hn => response_lower h (mem_filter.mp hn).2)
      _ ≤ partialLimit X K :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => response_nn _ _ _)
  have hup : partialLimit X K < 2 / (X:ℝ)^3 :=
    (partial_cap h).trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have ht := partial_tendsto grh χ h
  filter_upwards [ht.eventually (lt_mem_nhds hlo),ht.eventually (gt_mem_nhds hup)] with j hj hj'
  exact ⟨show 0 < margin X K by unfold margin; positivity, hj, hj', partial_le grh χ X K j⟩

/-- Strict positivity of the actual mixed cosine drop on all large blocks.
The one-pair criterion would require a drop greater than (16 K X)⁻². -/
theorem positive_drop (grh : GRH) (χ : DirichletCharacter ℂ q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      let K := order X
      let F := moments X K (delta grh χ j)
      walk (width K) F (8*K) 2 < walk (width K) F (8*K) 0 := by
  filter_upwards [actual_bounds grh] with X h
  filter_upwards [h χ] with j hj
  have hp := hj.1.trans (hj.2.1.trans_le hj.2.2.2)
  unfold measured test at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.many_survive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms many_survive

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.response_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_lower

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.partial_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_tendsto

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.partial_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_le

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.actual_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_bounds

/-- info: 'RiemannResearch.Analysis.JumpNonTwin.positive_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_drop

end RiemannResearch.Analysis.JumpNonTwin
