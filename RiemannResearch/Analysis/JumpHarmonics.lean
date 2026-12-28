import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Finite mixed harmonics of signed contour jumps

Source: the user's question on Mixed TP-06 paper 4567 and the argument in
paper 4569. The exponent of a prime power creates a large gap around the
twin signal. A finite cosine average uses that gap without a power mask.
The Fourier cutoff below refers to the variable conjugate to the jump.
It is not a height cutoff for the Dirichlet or zeta zeros.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.JumpHarmonics
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open SignedJumpRigidity DirichletContourReadout TwinPowerTransfer PrimorialProjection
open TwinPrimorialResidual CalibratedTwins

variable {q : ℕ} [NeZero q]

/-- A nonzero log reading comes with an integer exponent. -/
def Lattice (m : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ (1 / 2 ≤ x ∧ ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * x = Real.log m)

private theorem log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

theorem lattice_limit (grh : GRH) (χ : DirichletCharacter ℂ q) {m : ℕ} (hm : 3 ≤ m)
    {x : ℝ} (hx : Tendsto (jump grh χ m) atTop (𝓝 x)) : Lattice m x := by
  have ht : Tendsto (jump grh χ m) atTop
      (𝓝 ((χ ((m : ZMod q)⁻¹) * (χ m * (Λ m : ℂ))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((all_sites grh χ).choose_spec m hm).const_mul (χ ((m : ZMod q)⁻¹)))
  by_cases hu : IsUnit (m : ZMod q)
  · rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one, one_mul,
      Complex.ofReal_re] at ht
    rw [tendsto_nhds_unique hx ht]
    by_cases hp : IsPrimePow m
    · obtain ⟨p,k,hpp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp hp
      rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hpp]
      right
      exact ⟨log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hpp.two_le)),
        k,hk,by rw [Nat.cast_pow,Real.log_pow]⟩
    · exact Or.inl (vonMangoldt_eq_zero_iff.mpr hp)
  · left
    simpa [MulChar.map_nonunit χ hu] using tendsto_nhds_unique hx ht

theorem site_bounds {m : ℕ} {K x : ℝ} (h : Lattice m x)
    (hk : 1 ≤ K) (hm : Real.log m ≤ K) : 0 ≤ x ∧ x ≤ K := by
  rcases h with rfl | ⟨hx,k,hk',he⟩
  · constructor <;> linarith
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  constructor
  · linarith
  · nlinarith

private theorem log_step {n : ℕ} (hn : 32 ≤ n) :
    let v := Real.log (n + 2 : ℕ) - Real.log n
    0 < v ∧ v ≤ 1 / 8 ∧ (n : ℝ) * v ≤ 2 := by
  have h : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  dsimp only
  push_cast
  have hh : Real.log ((n : ℝ) + 2) - Real.log n ≤ 2 / n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  refine ⟨sub_pos.mpr (Real.log_lt_log hn' (by linarith)),?_,?_⟩
  · exact hh.trans ((div_le_iff₀ hn').mpr (by linarith))
  · rw [mul_comm]
    exact (le_div_iff₀ hn').mp hh

/-- The nonzero alternatives away from twins are separated even before
multiplication by n. Unequal exponents make the two logs differ by at
least 1/(16K). Equal exponents would put the scaled jump in (0,2]. -/
theorem exponent_gap {n : ℕ} {a b K : ℝ} (hn : 32 ≤ n) (hk : 1 ≤ K)
    (hlog : Real.log (n + 2 : ℕ) ≤ K) (ha : Lattice n a) (hb : Lattice (n + 2) b)
    (hmiss : (n : ℝ) * (b - a) ≤ 0 ∨ 4 ≤ (n : ℝ) * (b - a)) :
    b = a ∨ 1 ≤ 16 * K * |b - a| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hpos,hsmall,hstep⟩ := log_step hn
  rcases ha with rfl | ⟨ha,r,hr,er⟩
  · rcases hb with rfl | ⟨hb,_⟩
    · exact Or.inl rfl
    · right
      nlinarith [le_abs_self (b - 0)]
  rcases hb with rfl | ⟨hb,s,hs,es⟩
  · right
    nlinarith [neg_le_abs (0 - a)]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsk : (s : ℝ) ≤ 2 * K := by nlinarith
  have hid : (s : ℝ) * (b - a) =
      (Real.log (n + 2 : ℕ) - Real.log n) + ((r : ℝ) - s) * a := by
    rw [← er, ← es]
    ring
  have hh : 1 / 4 ≤ (s : ℝ) * |b - a| := by
    rcases lt_trichotomy s r with h | h | h
    · have he : (s : ℝ) + 1 ≤ r := by exact_mod_cast (show s + 1 ≤ r by omega)
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (b - a)) (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_right he (show 0 ≤ a by linarith)]
    · subst r
      rw [sub_self, zero_mul, add_zero] at hid
      have hv : 0 < b - a := pos_of_mul_pos_right (hid.symm ▸ hpos :
        0 < (s : ℝ) * (b - a)) (by positivity)
      have hl : b - a ≤ Real.log (n + 2 : ℕ) - Real.log n := by nlinarith
      rcases hmiss with h | h
      · exact ((mul_pos hn' hv).not_ge h).elim
      · linarith [mul_le_mul_of_nonneg_left hl hn'.le]
    · have he : (r : ℝ) + 1 ≤ s := by exact_mod_cast (show r + 1 ≤ s by omega)
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (b - a)) (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_right he (show 0 ≤ a by linarith)]
  right
  linarith [mul_le_mul_of_nonneg_right hsk (abs_nonneg (b - a))]

/-- A logarithmic size parameter with room for the one-pair margin. -/
structure Scale (X K : ℕ) : Prop where
  hx : 32 ≤ X
  hk : (1 : ℝ) ≤ K
  logs : Real.log (2 * X + 2 : ℕ) ≤ K
  lower : (X : ℝ) ≤ (2 : ℝ) ^ K
  room : 2048 * (K : ℝ) ^ 2 ≤ X

def width (K : ℕ) := 64 * K ^ 2

def packet (N : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ range N, Real.cos ((2 * (i : ℝ) + 1) * t)) / N

theorem packet_identity (N : ℕ) (t : ℝ) :
    2 * N * Real.sin t * packet N t = Real.sin (2 * N * t) := by
  have h : 2 * Real.sin t * (∑ i ∈ range N, Real.cos ((2 * (i : ℝ) + 1) * t)) =
      Real.sin (2 * N * t) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      have h1 : 2 * ((N : ℝ) + 1) * t = (2 * N + 1) * t + t := by ring
      have h2 : 2 * (N : ℝ) * t = (2 * N + 1) * t - t := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
  by_cases hn : N = 0
  · simp [hn]
  rw [packet, ← h]
  field_simp
  simp only [mul_comm]

theorem sin_bound {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t| / 2 ≤ |Real.sin t| := by
  have hp : 1 / 2 ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  refine le_trans ?_ (Real.mul_abs_le_abs_sin (x := t) (by linarith [Real.pi_gt_three]))
  linarith [mul_le_mul_of_nonneg_right hp (abs_nonneg t)]

private theorem packet_near {K : ℕ} (hk : (1 : ℝ) ≤ K) {t : ℝ}
    (ht : 2 * (width K : ℝ) * |t| ≤ 1 / (8 * K)) :
    1 / 2 ≤ packet (width K) t ^ (4 * K) := by
  have hK : (0 : ℝ) < K := by linarith
  have hn : (0 : ℝ) < width K := by unfold width; push_cast; positivity
  have hh : 1 - 1 / (8 * (K : ℝ)) ≤ packet (width K) t := by
    rw [packet, le_div_iff₀ hn]
    have hl := sum_le_sum (s := range (width K)) (fun i hi =>
      show 1 - 1 / (8 * (K : ℝ)) ≤ Real.cos ((2 * (i : ℝ) + 1) * t) from by
        have hi' : (i : ℝ) + 1 ≤ width K := by
          exact_mod_cast (show i + 1 ≤ width K from mem_range.mp hi)
        have h := Real.abs_cos_sub_cos_le ((2 * (i : ℝ) + 1) * t) 0
        rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos (by positivity :
          (0:ℝ) < 2 * (i : ℝ) + 1)] at h
        linarith only [ht, (abs_le.mp h).1,
          mul_le_mul_of_nonneg_right (show 2 * (i : ℝ) + 1 ≤ 2 * width K by linarith)
            (abs_nonneg t)])
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm] using hl
  have hh' : -1 ≤ -(1 / (8 * (K : ℝ))) := by
    have h : 1 / (8 * (K : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have h := one_add_mul_le_pow (show -2 ≤ -(1 / (8 * (K : ℝ))) by linarith) (4 * K)
  rw [← sub_eq_add_neg] at h
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ (by linarith) hh _))
  push_cast
  field_simp
  linarith

/-- A trigonometric polynomial of the raw, unscaled log difference. -/
def response (X K : ℕ) (u : ℝ) : ℝ :=
  let t := u / (2 * K)
  (16 * K * X * Real.sin t * packet (width K) t ^ (4 * K)) ^ 2

theorem near_response {X K n : ℕ} (h : Scale X K) (hn : n ∈ block X) {u : ℝ}
    (hl : 7 / 4 ≤ (n : ℝ) * u) (hu : (n : ℝ) * u ≤ 2) :
    1 ≤ response X K u := by
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
  have hk := h.hk
  have hroom := h.room
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hK : (0 : ℝ) < K := by linarith
  have hn' : (X : ℝ) ≤ n := by exact_mod_cast hn1.le
  have hn'' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn2
  have hp : 0 < u := pos_of_mul_pos_right (by linarith : 0 < (n : ℝ) * u) (by positivity)
  have hxu : (X : ℝ) * u ≤ 2 := (mul_le_mul_of_nonneg_right hn' hp.le).trans hu
  let t := u / (2 * K)
  have ht : 2 * (width K : ℝ) * |t| ≤ 1 / (8 * K) := by
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    unfold width t
    push_cast
    field_simp
    nlinarith only [hxu, mul_le_mul_of_nonneg_right hroom hp.le]
  have hs : |t| ≤ 1 / 2 := by
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * K)).mpr
    have hx' : (32 : ℝ) ≤ X := by exact_mod_cast h.hx
    nlinarith
  have hsin := sin_bound hs
  have ha : 2 ≤ 16 * K * (X : ℝ) * |Real.sin t| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin (by positivity))
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    unfold t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn'' hp.le]
  have hb := packet_near hk ht
  change 1 ≤ (16 * K * (X : ℝ) * Real.sin t * packet (width K) t ^ (4 * K)) ^ 2
  rw [← sq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 16 * K * X),
    abs_of_pos (by linarith : 0 < packet (width K) t ^ (4 * K))]
  exact one_le_pow₀ (by nlinarith)

theorem far_response {X K : ℕ} (h : Scale X K) {u : ℝ} (hu : |u| ≤ K)
    (hg : u = 0 ∨ 1 ≤ 16 * K * |u|) :
    response X K u ≤ 1 / (X : ℝ) ^ 4 := by
  rcases hg with rfl | hg
  · simp [response]
  have hk := h.hk
  have hK : (0 : ℝ) < K := by linarith
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  let t := u / (2 * K)
  have ht : |t| = |u| / (2 * K) := by
    unfold t
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * K)]
  have hs := sin_bound (t := t) (by rw [ht, div_le_iff₀ (by positivity)]; linarith)
  have hn : 2 ≤ 2 * (width K : ℝ) * |Real.sin t| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [ht]
    unfold width
    push_cast
    field_simp
    linarith
  have hb : |packet (width K) t| ≤ 1 / 2 := by
    have hh := Real.abs_sin_le_one (2 * (width K : ℝ) * t)
    rw [← packet_identity, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * width K)] at hh
    linarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (packet (width K) t))]
  have hw : 16 * (K : ℝ) ≤ X := by nlinarith [h.room]
  have hpow : |packet (width K) t| ^ (4 * K) ≤ 1 / (X : ℝ) ^ 4 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hb _).trans ?_
    rw [div_pow, one_pow, mul_comm 4 K, pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le h.lower _)
  have hprod : 16 * K * (X : ℝ) * |Real.sin t| ≤ (X : ℝ) ^ 2 := by
    refine le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)) ?_
    nlinarith
  change (16 * K * (X : ℝ) * Real.sin t * packet (width K) t ^ (4 * K)) ^ 2 ≤ _
  rw [← sq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 16 * K * X)]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hprod hpow (by positivity) (by positivity)) 2) ?_
  field_simp
  exact le_rfl

/-- Common-frequency cosine data. The argument u is the unscaled jump. -/
def moments (X K : ℕ) (u : ℕ → ℝ) (z : ℤ) : ℝ :=
  ∑ n ∈ block X, Real.cos (z * (u n / (2 * K)))

/-- Repeated averaging over the positive and negative odd frequencies. -/
def walk (N : ℕ) (F : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, z => F z
  | h + 1, z => (∑ i ∈ range N,
      (walk N F h (z + (2 * (i : ℤ) + 1)) + walk N F h (z - (2 * (i : ℤ) + 1)))) /
      (2 * N)

theorem walk_local (N h : ℕ) (F G : ℤ → ℝ) (z : ℤ)
    (he : ∀ t : ℤ, |t - z| ≤ 2 * (N : ℤ) * h → F t = G t) :
    walk N F h z = walk N G h z := by
  induction h generalizing z with
  | zero => simpa [walk] using he z (by simp)
  | succ h ih =>
    rw [walk,walk]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' : (i : ℤ) < N := by exact_mod_cast mem_range.mp hi
    have hb : 2 * (N : ℤ) * ↑(h + 1 : ℕ) = 2 * (N : ℤ) * h + 2 * N := by
      push_cast; ring
    congr 1
    · apply ih
      intro t ht
      apply he
      rw [hb, abs_le]
      rw [abs_le] at ht
      omega
    · apply ih
      intro t ht
      apply he
      rw [hb, abs_le]
      rw [abs_le] at ht
      omega

/-- A linear comparison of mixed moments. -/
def test (X K : ℕ) (F : ℤ → ℝ) : ℝ :=
  (16 * (K : ℝ) * X) ^ 2 / 2 *
    (walk (width K) F (8 * K) 0 - walk (width K) F (8 * K) 2)

/-- The whole comparison only reads harmonics of index at most 1024 K³ + 2. -/
theorem finite_grid (X K : ℕ) (F G : ℤ → ℝ)
    (he : ∀ t : ℤ, |t| ≤ 1024 * (K : ℤ) ^ 3 + 2 → F t = G t) :
    test X K F = test X K G := by
  have hb : 2 * (width K : ℤ) * ↑(8 * K : ℕ) = 1024 * (K : ℤ) ^ 3 := by
    unfold width
    push_cast
    ring
  have hh (z : ℤ) (hz : |z| ≤ 2) :
      walk (width K) F (8 * K) z = walk (width K) G (8 * K) z := by
    apply walk_local
    intro t ht
    apply he
    rw [hb, abs_le] at ht
    rw [abs_le] at hz ⊢
    omega
  rw [test,test,hh 0 (by norm_num),hh 2 (by norm_num)]

theorem walk_moments (X K N h : ℕ) (u : ℕ → ℝ) (z : ℤ) :
    walk N (moments X K u) h z =
      ∑ n ∈ block X, Real.cos (z * (u n / (2 * K))) *
        packet N (u n / (2 * K)) ^ h := by
  induction h generalizing z with
  | zero => simp [walk,moments]
  | succ h ih =>
    rw [walk]
    simp_rw [ih, ← sum_add_distrib]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun n _ => ?_
    let t := u n / (2 * K)
    have he (i : ℕ) :
        Real.cos ((↑(z + (2 * (i : ℤ) + 1)) : ℝ) * t) * packet N t ^ h +
          Real.cos ((↑(z - (2 * (i : ℤ) + 1)) : ℝ) * t) * packet N t ^ h =
        (2 * Real.cos (z * t) * packet N t ^ h) * Real.cos ((2 * (i : ℝ) + 1) * t) := by
      push_cast
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
      ring
    dsimp only [t] at he
    simp_rw [he, ← mul_sum, pow_succ]
    unfold packet
    by_cases hN : N = 0
    · simp [hN]
    field_simp

/-- The frequency-side difference is a sum of nonnegative site responses.
Strict positivity by itself need not certify an occupied block. -/
theorem test_eq (X K : ℕ) (u : ℕ → ℝ) :
    test X K (moments X K u) = ∑ n ∈ block X, response X K (u n) := by
  rw [test,walk_moments,walk_moments,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hh : 8 * K = 4 * K * 2 := by omega
  have hcos (y : ℝ) : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq y]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul, Int.cast_ofNat,
    hcos, hh, pow_mul, response]
  ring

private theorem walk_bound (N h : ℕ) (hn : 0 < N) (F G : ℤ → ℝ) (ε : ℝ)
    (he : ∀ t : ℤ, |F t - G t| ≤ ε) (z : ℤ) :
    |walk N F h z - walk N G h z| ≤ ε := by
  induction h generalizing z with
  | zero => exact he z
  | succ h ih =>
    rw [walk,walk,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2 * N),
      div_le_iff₀ (by positivity),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh (i : ℕ) : |(walk N F h (z + (2 * (i : ℤ) + 1)) +
          walk N F h (z - (2 * (i : ℤ) + 1))) -
          (walk N G h (z + (2 * (i : ℤ) + 1)) +
          walk N G h (z - (2 * (i : ℤ) + 1)))| ≤ ε + ε := by
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (ih _) (ih _))
    refine le_trans (sum_le_sum (s := range N) (fun i _ => hh i)) ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- Uniform absolute errors on the finite grid propagate without
amplification through the averaging steps. Only the final scaling costs. -/
theorem test_bound {X K : ℕ} (h : Scale X K) (F G : ℤ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ t : ℤ, |t| ≤ 1024 * (K : ℤ) ^ 3 + 2 → |F t - G t| ≤ ε) :
    |test X K F - test X K G| ≤ (16 * K * (X : ℝ)) ^ 2 * ε := by
  let H := fun t : ℤ => if |t| ≤ 1024 * (K : ℤ) ^ 3 + 2 then G t else F t
  have hH : test X K H = test X K G := finite_grid _ _ _ _ fun t ht => if_pos ht
  have hfg (t : ℤ) : |F t - H t| ≤ ε := by
    unfold H
    split
    · exact he t (by assumption)
    · simpa using hε
  have hk : 0 < K := by exact_mod_cast (show 0 < (K:ℝ) by linarith [h.hk])
  have hw := walk_bound (width K) (8 * K) (by unfold width; positivity) F H ε hfg
  rw [← hH, test, test, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (16 * K * (X:ℝ)) ^ 2 / 2), sub_sub_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (hw 0) (hw 2))) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- Raw difference in paper 4567, with the factor n removed. -/
def delta (grh : GRH) (χ : DirichletCharacter ℂ q) (j n : ℕ) :=
  jump grh χ (n + 2) j - jump grh (1 : DirichletCharacter ℂ 1) n j

def measured (grh : GRH) (χ : DirichletCharacter ℂ q) (X K j : ℕ) :=
  test X K (moments X K (delta grh χ j))

private theorem test_site (grh : GRH) (χ : DirichletCharacter ℂ q) {X K n : ℕ}
    (h : Scale X K) (hq : q ≤ X + 2) (hn : n ∈ block X) :
    ∀ᶠ j in atTop,
      (n.Prime ∧ (n + 2).Prime →
        3 / 4 < response X K (delta grh χ j n)) ∧
      (¬(n.Prime ∧ (n + 2).Prime) →
        response X K (delta grh χ j n) < 2 / (X : ℝ) ^ 4) := by
  obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
  have hx := h.hx
  have h32 : 32 ≤ n := by omega
  obtain ⟨a,ha,h1⟩ := jump_limit grh (1 : DirichletCharacter ℂ 1) (m := n)
    (by omega) (by omega)
  obtain ⟨b,hb,h2⟩ := jump_limit grh χ (m := n + 2) (by omega) (by omega)
  have hc : Continuous (response X K) := by
    unfold response packet
    fun_prop
  have ht : Tendsto (fun j => response X K (delta grh χ j n)) atTop
      (𝓝 (response X K (Real.log b - Real.log a))) := (hc.tendsto _).comp (h2.sub h1)
  obtain ⟨hit,miss⟩ := separation h32 ha hb
  by_cases hp : n.Prime ∧ (n + 2).Prime
  · have hu := near_response h hn (hit hp).1 (hit hp).2
    filter_upwards [ht.eventually (lt_mem_nhds
      (show 3 / 4 < response X K (Real.log b - Real.log a) by linarith))] with j hj
    exact ⟨fun _ => hj,fun hv => (hv hp).elim⟩
  have hal := lattice_limit grh _ (by omega : 3 ≤ n) h1
  have hbl := lattice_limit grh _ (by omega : 3 ≤ n + 2) h2
  have hlog : Real.log (n + 2 : ℕ) ≤ K :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (show n + 2 ≤ 2 * X + 2 by omega) :
      (↑(n+2:ℕ):ℝ) ≤ ↑(2*X+2:ℕ))).trans h.logs
  have hgap := exponent_gap h32 h.hk hlog hal hbl (miss hp)
  obtain ⟨ha0,ha1⟩ := site_bounds hal h.hk
    ((Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ n + 2 by omega) :
        (n:ℝ) ≤ ↑(n+2:ℕ))).trans hlog)
  obtain ⟨hb0,hb1⟩ := site_bounds hbl h.hk hlog
  have hh := far_response h (u := Real.log b - Real.log a)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (hgap.imp_left sub_eq_zero.mpr)
  have hlu := hh.trans_lt (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) (by positivity))
  filter_upwards [ht.eventually (gt_mem_nhds hlu)] with j hj
  exact ⟨fun h' => (hp h').elim,fun _ => hj⟩

/-- Finite harmonic comparison at fixed X, with no limit taken in X first. -/
theorem stable_hit_iff (grh : GRH) (χ : DirichletCharacter ℂ q) {X K : ℕ}
    (h : Scale X K) (hq : q ≤ X + 2) :
    ∀ᶠ j in atTop, ∀ y : ℝ, |y - measured grh χ X K j| ≤ 1 / 8 →
      (1 / 2 < y ↔ 0 < count (block X)) := by
  have hh := (Filter.eventually_all_finset (block X)).mpr
    (fun n hn => test_site grh χ h hq hn)
  filter_upwards [hh] with j hj
  intro y hy
  rw [measured, test_eq, abs_le] at hy
  constructor
  · intro hp
    by_contra h0
    have hub : ∑ n ∈ block X, response X K (delta grh χ j n) ≤
        ∑ _n ∈ block X, 2 / (X : ℝ) ^ 4 := by
      refine sum_le_sum fun n hn => ((hj n hn).2 ?_).le
      exact fun h' => h0 (card_pos.mpr ⟨n,mem_filter.mpr ⟨hn,h'⟩⟩)
    rw [sum_const, card_block, nsmul_eq_mul] at hub
    have hx : (32:ℝ) ≤ X := by exact_mod_cast h.hx
    have hz : 0 < (X:ℝ) := by linarith
    have he : (X:ℝ) * (2 / (X:ℝ) ^ 4) ≤ 1 / 4 := by
      have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hx 3
      field_simp
      linarith
    linarith only [hp,hy.2,hub,he]
  · intro hp
    obtain ⟨n,hn⟩ := card_pos.mp (show 0 < ((block X).filter
      (fun n => n.Prime ∧ (n + 2).Prime)).card from hp)
    obtain ⟨hn,hp'⟩ := mem_filter.mp hn
    have hle : response X K (delta grh χ j n) ≤
        ∑ i ∈ block X, response X K (delta grh χ j i) := by
      apply single_le_sum _ hn
      intro i _
      unfold response
      exact sq_nonneg _
    linarith only [hle,hy.1,(hj n hn).1 hp']

theorem hit_iff (grh : GRH) (χ : DirichletCharacter ℂ q) {X K : ℕ}
    (h : Scale X K) (hq : q ≤ X + 2) :
    ∀ᶠ j in atTop, 1 / 2 < measured grh χ X K j ↔ 0 < count (block X) := by
  filter_upwards [stable_hit_iff grh χ h hq] with j hj
  exact hj _ (by rw [sub_self,abs_zero]; norm_num)

/-- Direct comparison with the mixed Fourier integral of paper 4567. -/
theorem integral_iff (grh : GRH) (χ : DirichletCharacter ℂ q) {X K : ℕ}
    (h : Scale X K) (hq : q ≤ X + 2) :
    ∀ᶠ j in atTop,
      onePair X ≤ (∫ ξ, SignedJumpRigidity.spectrum grh χ X j ξ).re / X ↔
        1 / 2 < measured grh χ X K j := by
  filter_upwards [hit_iff grh χ h hq,mass_eq grh χ h.hx hq] with j hj hm
  rw [(spectrum_eq grh χ X j).2,hm,PrimorialProjection.threshold_iff (by have := h.hx; omega),hj]

def order (X : ℕ) : ℕ := ⌈4 * Real.log X⌉₊

theorem enough_room : ∀ᶠ X : ℕ in atTop, Scale X (order X) := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun X : ℕ => (Real.log X)^2 / (X : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => (Real.log x)^2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_pow_atTop (1 : ℝ) 2 (by norm_num)
    exact ht.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (32:ℕ),hlog.eventually (eventually_ge_atTop 1),
      hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 51200))] with X hx hl hs
  change (Real.log X)^2 / (X:ℝ) < 1 / 51200 at hs
  have h0 : (0:ℝ) < X := by positivity
  have hlb : 4 * Real.log X ≤ (order X : ℝ) := Nat.le_ceil _
  have hub : (order X : ℝ) < 4 * Real.log X + 1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * Real.log X)
  refine ⟨hx,by linarith,?_,?_,?_⟩
  · have he : 2 * X + 2 ≤ X^2 := by nlinarith
    have hh := Real.log_le_log (show (0:ℝ) < ↑(2*X+2:ℕ) by positivity)
      (by exact_mod_cast he : (↑(2*X+2:ℕ):ℝ) ≤ ↑(X^2:ℕ))
    rw [Nat.cast_pow,Real.log_pow] at hh
    norm_num at hh ⊢
    linarith
  · apply (Real.log_le_log_iff h0 (by positivity)).mp
    rw [Real.log_pow]
    nlinarith [log_two]
  · have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (order X) : (0:ℝ) ≤ order X)
      (by linarith : (order X : ℝ) ≤ 5 * Real.log X) 2
    rw [div_lt_iff₀ h0] at hs
    linarith

/-- The strict finite comparison is the remaining cofinal assertion.
The character can be fixed before any block is chosen. -/
theorem twins_iff (grh : GRH) (χ : DirichletCharacter ℂ q) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      1 / 2 < measured grh χ X (order X) j := by
  rw [← count_iff block_covers]
  have ht : ∀ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      1 / 2 < measured grh χ X (order X) j ↔ 0 < count (block X) := by
    filter_upwards [enough_room,eventually_ge_atTop q] with X h hh
    exact hit_iff grh χ h (by omega)
  constructor
  · exact fun h => (h.and_eventually ht).mono fun _ hh =>
      hh.2.mono fun _ hj => hj.mpr hh.1
  · intro h
    refine (h.and_eventually ht).mono fun X hX => ?_
    obtain ⟨j,h1,h2⟩ := (hX.1.and hX.2).exists
    exact h2.mp h1

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.lattice_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lattice_limit

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.exponent_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponent_gap

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.packet_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_identity

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.near_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_response

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.far_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_response

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.finite_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_grid

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.test_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_eq

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.hit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hit_iff

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.integral_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_iff

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.enough_room' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enough_room

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.twins_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.test_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_bound

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.stable_hit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable_hit_iff

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.site_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_bounds

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.sin_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sin_bound

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.walk_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_local

/-- info: 'RiemannResearch.Analysis.JumpHarmonics.walk_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_moments

end RiemannResearch.Analysis.JumpHarmonics
