import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.PrimorialPowerScreen
import Mathlib.Data.Nat.ModEq
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Wiener
import RiemannResearch.Analysis.PrimorialBandDecay
import RiemannResearch.Analysis.PrimorialAdjacent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.LiminfLimsup
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-!
# Sharp upper limits for screened misses
Source: the two endpoint arguments in Write Up Theorems Recommended,
30 December 2026. Keep the spectral error and the progression means separate.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.PrimorialProjection.Adjacent
open TwinPowerTransfer TwinPrimorialResidual CalibratedTwins
open RiemannResearch.NumberTheory.GRHProgressions

variable (X q : ℕ) [NeZero q]

private theorem all_means {f : ℕ → ℝ} {s : ZMod q} {G : ℝ} (hG : 0 ≤ G)
    (hx : 2 * q ≤ X) (h : AP X q f s G) :
    ∀ n : ℕ, |P X q f n - profile q ((n : ZMod q) + s)| ≤ meanError X q G := by
  intro n
  let N : ℝ := (fiber X q n).card
  let F := profile q ((n : ZMod q) + s)
  let A := ∑ i ∈ fiber X q n, f i
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hx' : (2 : ℝ) * q ≤ X := by exact_mod_cast hx
  have hX : (0 : ℝ) < X := by linarith
  have hN : |N - (X : ℝ) / q| ≤ 1 := size_error X q n
  have hl : (X : ℝ) ≤ 2 * q * N := by
    have he : (X : ℝ) / q ≤ N + 1 := by linarith [(abs_le.mp hN).1]
    linarith [(div_le_iff₀ hq).mp he]
  have hn' : 0 < N := pos_of_mul_pos_right (hX.trans_le hl) (by positivity : 0 ≤ 2 * (q : ℝ))
  have hm : |A - N * F| ≤ G + q := by
    have he : |A - (X : ℝ) / q * F| ≤ G := h n
    refine (abs_sub_le _ ((X : ℝ) / q * F) _).trans (add_le_add he ?_)
    have hF : 0 ≤ F := (profile_bounds q _).1
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hF]
    exact (mul_le_of_le_one_left (profile_bounds q _).1 hN).trans (profile_bounds q _).2
  change |A / N - F| ≤ 2 * q * (G + q) / (X : ℝ)
  rw [show A / N - F = (A - N * F) / N by field_simp, abs_div, abs_of_pos hn',
    div_le_div_iff₀ hn' hX]
  exact (mul_le_mul_of_nonneg_right hm hX.le).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ G + q)).trans (le_of_eq (by ring)))

private def err (C : ℝ) (q X : ℕ) :=
  meanError X q (progressionBudget C X q) * (Real.log X + 4 + 48 * q)

private theorem err_limit (C : ℝ) : Tendsto (err C q) atTop (𝓝 0) := by
  have h (k : ℕ) (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
       (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have a (k : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ k / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using h k (1 / 2) (by norm_num)
  have b (k : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using h k 1 one_pos
  let A := Real.log (6 * (q : ℝ))
  let B := Real.log 3 + q
  let D := 4 + 48 * (q : ℝ)
  have main := ((((a 3).add ((a 2).const_mul (2 * A + D))).add
    ((a 1).const_mul (A ^ 2 + 2 * A * D))).add ((a 0).const_mul (A ^ 2 * D))).const_mul (4 * C)
  have aux := ((b 2).add ((b 1).const_mul (B + D))).add ((b 0).const_mul (B * D))
  have ht := (main.add aux).const_mul (2 * (q : ℝ))
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq := NeZero.pos q
  have hs : 0 < Real.sqrt n := by positivity
  unfold err meanError progressionBudget
  rw [Real.log_mul (by positivity : 6 * (q : ℝ) ≠ 0) hp.ne',
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hp.ne']
  dsimp [A, B, D]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]

private def ideal (n : ℕ) :=
  (left n - profile q n) * (right n - profile q ((n : ZMod q) + 2))

private def principal :=
  ideal q (2 * X + 1) + ideal q (2 * X + 2) - ideal q (X + 1)

private theorem lambda_cap {n : ℕ} (hx : 2 ≤ X) (hn : 1 < n) (hu : n ≤ 2 * X + 4) :
    Λ n ≤ Real.log X + 4 := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hn' : 0 < n := by omega
  have h := Real.log_le_log (by positivity : (0 : ℝ) < n)
    (by exact_mod_cast (show n ≤ X * 4 by omega) : (n : ℝ) ≤ X * 4)
  rw [Real.log_mul hx'.ne' (by norm_num)] at h
  apply vonMangoldt_le_log.trans
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem compare_term {C : ℝ} (hC : 0 < C) (hx : 2 ≤ X) (hq : 2 * q ≤ X)
    (ha : AP (X + 1) q left 0 (progressionBudget C (X + 1) q))
    (hb : AP X q right 2 (progressionBudget C X q)) (n : ℕ) (hn : X < n)
    (hu : n ≤ 2 * X + 2) :
    |term X q n - ideal q n| ≤ err C q X + err C q (X + 1) := by
  have hg (m : ℕ) (hm : 2 ≤ m) : 0 ≤ progressionBudget C m q := by
    have hlog : 0 ≤ Real.log (3 * (m : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * m by omega))
    unfold progressionBudget
    positivity
  have h1 := all_means (X + 1) q (hg _ (by omega)) (by omega) ha n
  rw [add_zero] at h1
  have h2 := all_means X q (hg _ hx) hq hb n
  have ht := (crude_small X q hq n).1
  have hp := profile_bounds q ((n : ZMod q) + 2)
  have hl : Real.log X ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ X)
  have hL : |left n - P (X + 1) q left n| ≤ Real.log X + 4 + 48 * (q : ℝ) := by
    have up : left n ≤ Real.log X + 4 := lambda_cap X (n := n) (by omega) (by omega) (by omega)
    have lo : 0 ≤ left n := vonMangoldt_nonneg
    rw [abs_le]
    constructor <;> linarith only [up, lo, ht.1, ht.2]
  have hR : |right n - profile q ((n : ZMod q) + 2)| ≤
      Real.log ((X + 1 : ℕ) : ℝ) + 4 + 48 * (q : ℝ) := by
    have up : right n ≤ Real.log X + 4 := lambda_cap X (n := n + 2) (by omega) (by omega) (by omega)
    have lo : 0 ≤ right n := vonMangoldt_nonneg
    rw [abs_le]
    constructor <;> linarith only [up, lo, hp.1, hp.2, hl]
  unfold term ideal
  rw [show ∀ a b u v i j : ℝ, (a - u) * (b - v) - (a - i) * (b - j) =
    (v - j) * (-(a - u)) + (u - i) * (-(b - j)) from by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg]
  exact add_le_add (mul_le_mul h2 hL (abs_nonneg _) ((abs_nonneg _).trans h2))
    (mul_le_mul h1 hR (abs_nonneg _) ((abs_nonneg _).trans h1))

private theorem principal_limit (grh : Goldbach.GRH)
    (hd : Tendsto (fun t => deviation t q) atTop (𝓝 0)) :
    Tendsto (fun t => jump t q - principal t q) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := both_AP_of_GRH grh
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hd' := (hd.comp hs).sub hd
  have a := err_limit q C
  have b := a.add (a.comp hs)
  have he := ((b.add b).add b).add hd'.abs
  simp only [add_zero, sub_zero, abs_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * q)] with t ht hq
  have hc := compare_term t q hC ht hq (h (t + 1) q (by omega)).1 (h t q ht).2
  rw [Real.norm_eq_abs, jump_exact]
  unfold principal
  rw [show ∀ a b c d e f g k : ℝ, a + b - c + d - e - (f + g - k) =
    (a - f + (b - g) - (c - k)) + (d - e) from by intros; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ?_ (hc _ (by omega) (by omega)))
  exact (abs_add_le _ _).trans (add_le_add (hc _ (by omega) (by omega))
    (hc _ (by omega) (by omega)))

private theorem endpoint_zero {n : ℕ} (hn : NoPower n) (h : ¬ n.Prime) : Λ n = 0 := by
  by_contra he
  obtain ⟨p, k,_, hk, heq⟩ := (proper_iff n).mp ⟨vonMangoldt_ne_zero_iff.mp he, h⟩
  exact hn p k hk heq

private theorem endpoint_miss (hs : Screen X)
    (hm : ¬ ((2 * X + 1).Prime ∧ (2 * X + 3).Prime)) :
    left (2 * X + 1) = 0 ∨ right (2 * X + 1) = 0 := by
  by_cases hp : (2 * X + 1).Prime
  · right
    rw [right, show 2 * X + 1 + 2 = 2 * X + 3 by omega]
    exact endpoint_zero hs.2.2 (fun h => hm ⟨hp, h⟩)
  · exact Or.inl (endpoint_zero hs.2.1 hp)


private theorem exclude_power {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (he : ¬ p ^ 2 ∣ n) : NoPower n := by
  rintro a k hk rfl
  have h := hp.dvd_of_dvd_pow hd
  apply he
  apply dvd_trans _ (pow_dvd_pow a hk)
  rw [sq, sq]
  exact mul_dvd_mul h h

private theorem zero_pair {n p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (ha : p ∣ n) (hb : r ∣ n) : Λ n = 0 := by
  by_contra h
  obtain ⟨a, k, ha',_, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp h)
  exact hne (((Nat.prime_dvd_prime_iff_eq hp ha').mp (hp.dvd_of_dvd_pow ha)).trans
    ((Nat.prime_dvd_prime_iff_eq hr ha').mp (hr.dvd_of_dvd_pow hb)).symm)

private theorem progression_boundary (j : ℕ) (hj : 0 < j)
    (hp : (24246030 * j + 17).Prime) : Boundary (24246030 * j + 14) := by
  let t := 24246030 * j + 14
  have h29 : Nat.Prime 29 := by decide
  have h31 : Nat.Prime 31 := by decide
  have ha : 29 ∣ 2 * t + 1 := by dsimp [t]; omega
  have hb : 31 ∣ 2 * t + 3 := by dsimp [t]; omega
  have hc : ¬ 29 ^ 2 ∣ 2 * t + 1 := by
    change ¬ 841 ∣ 2 * t + 1
    dsimp [t]
    omega
  have hd : ¬ 31 ^ 2 ∣ 2 * t + 3 := by
    change ¬ 961 ∣ 2 * t + 3
    dsimp [t]
    omega
  refine ⟨⟨by omega, exclude_power h29 ha hc, exclude_power h31 hb hd⟩,?_,?_,
    zero_pair Nat.prime_three (by decide : Nat.Prime 5) (by decide) (by omega) (by omega), hp⟩
  · intro hh
    have := (Nat.prime_dvd_prime_iff_eq h29 hh).mp ha
    omega
  · intro hh
    have := (Nat.prime_dvd_prime_iff_eq h31 hh).mp hb
    omega

private theorem prime_div_bound {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    Λ n ≤ Real.log p := by
  by_cases h : Λ n = 0
  · rw [h]
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  obtain ⟨a, k, ha, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp h)
  rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime ha,
    (Nat.prime_dvd_prime_iff_eq hp ha).mp (hp.dvd_of_dvd_pow hd)]

private theorem mod_one (z : ZMod 1) : profile 1 z = 1 := by
  have hu : IsUnit z := by rw [Subsingleton.elim z (1 : ZMod 1)]; exact isUnit_one
  rw [profile, if_pos hu]
  norm_num

private theorem mod_three_unit (n : ℕ) (h : ¬ 3 ∣ n) : profile 3 n = 3 / 2 := by
  have hc : n.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h).symm
  rw [profile, if_pos ((ZMod.isUnit_iff_coprime n 3).mpr hc),
    Nat.totient_prime Nat.prime_three]
  norm_num

private theorem mod_three_zero (n : ℕ) (h : 3 ∣ n) : profile 3 n = 0 := by
  have hu : ¬IsUnit (n : ZMod 3) := fun hu =>
    (Nat.prime_three.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime n 3).mp hu).symm) h
  rw [profile, if_neg hu]

private theorem principal_one :
    principal X 1 = (Λ (2 * X + 1) - 1) * (Λ (2 * X + 3) - 1) +
      (Λ (2 * X + 2) - 1) * (Λ (2 * X + 4) - 1) - (Λ (X + 1) - 1) * (Λ (X + 3) - 1) := by
  simp only [principal, ideal, left, right, mod_one]

private theorem principal_three (hr : X % 3 = 2) :
    principal X 3 = (Λ (2 * X + 1) - 3 / 2) * (Λ (2 * X + 3) - 3 / 2) - Λ (X + 1) * (Λ (X + 3) - 3 / 2) := by
  have hz : Λ (2 * X + 2) = 0 :=
    zero_pair Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega)
  have h (n : ℕ) : (n : ZMod 3) + 2 = ((n + 2 : ℕ) : ZMod 3) := by push_cast; rfl
  simp only [principal, ideal, left, right, h]
  rw [mod_three_unit (2 * X + 1) (by omega), mod_three_unit (2 * X + 1 + 2) (by omega),
      mod_three_zero (2 * X + 2) (by omega), hz, sub_zero, zero_mul, add_zero,
      mod_three_zero (X + 1) (by omega), sub_zero, mod_three_unit (X + 1 + 2) (by omega)]

def Hit (t : ℕ) := (2 * t + 1).Prime ∧ (2 * t + 3).Prime

def threeBound : ℝ := 9 / 4 + 3 / 2 * Real.log 3

theorem threeBound_lt_four : threeBound < 4 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / (10 / 9) ^ 10)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h2
  norm_num at h2
  unfold threeBound
  linarith

private theorem odd_bound (hs : Screen X) (hm : ¬Hit X) {d : ℝ} (hd : 0 ≤ d) :
    (Λ (2 * X + 1) - d) * (Λ (2 * X + 3) - d) ≤ d ^ 2 := by
  have h : Λ (2 * X + 1) = 0 ∨ Λ (2 * X + 3) = 0 := endpoint_miss X hs hm
  rcases h with h|h <;> rw [h]
  · nlinarith only [mul_nonneg hd (vonMangoldt_nonneg (n := 2 * X + 3))]
  · nlinarith only [mul_nonneg hd (vonMangoldt_nonneg (n := 2 * X + 1))]

private theorem miss_three (hs : Screen X) (hm : ¬Hit X) : principal X 3 ≤ threeBound := by
  have hr := hs.1
  rw [principal_three X hr]
  have ha : Λ (X + 1) ≤ Real.log 3 := by
    simpa using prime_div_bound (n := X + 1) Nat.prime_three (by omega)
  unfold threeBound
  nlinarith only [odd_bound X hs hm (by norm_num : (0 : ℝ) ≤ 3 / 2), ha,
    mul_nonneg (vonMangoldt_nonneg (n := X + 1)) (vonMangoldt_nonneg (n := X + 3))]

private theorem miss_one (hs : Screen X) (hm : ¬Hit X)
    (hg : 2 ≤ Real.log ((X + 3 : ℕ) : ℝ)) :
    principal X 1 ≤ Real.log ((X + 3 : ℕ) : ℝ) + 1 := by
  have hr := hs.1
  have even (n : ℕ) (he : 2 ∣ n) : Λ n ≤ 1 := by
    have h := prime_div_bound Nat.prime_two he
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have eh : (Λ (2 * X + 2) - 1) * (Λ (2 * X + 4) - 1) ≤ 1 := by
    nlinarith only [mul_nonneg (vonMangoldt_nonneg (n := 2 * X + 2))
      (sub_nonneg.mpr (even (2 * X + 4) (by omega))), vonMangoldt_nonneg (n := 2 * X + 4)]
  have h0 : 0 ≤ Λ (X + 1) := vonMangoldt_nonneg
  have h1 : Λ (X + 1) ≤ 2 := by
    have h := prime_div_bound (n := X + 1) Nat.prime_three (by omega)
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h2 : Λ (X + 3) ≤ Real.log ((X + 3 : ℕ) : ℝ) := vonMangoldt_le_log
  rw [principal_one]
  have ho := odd_bound X hs hm (zero_le_one : (0 : ℝ) ≤ 1)
  by_cases h : 1 ≤ Λ (X + 3)
  · nlinarith only [eh, ho, h2, mul_nonneg h0 (sub_nonneg.mpr h)]
  · have hn : 0 ≤ 1-Λ (X + 3) := by linarith
    nlinarith only [eh, ho, hg, vonMangoldt_nonneg (n := X + 3),
      mul_nonneg (sub_nonneg.mpr h1) hn]

private theorem sharp_one :
    ∃ᶠ t : ℕ in atTop, Boundary t ∧ principal t 1 = Real.log ((t + 3 : ℕ) : ℝ) + 1 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨p, hp, hpr, he⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 50000000)
    (by decide : (48492060 : ℕ) ≠ 0) (by decide : Nat.Coprime 24246047 48492060)
  change p % 48492060 = 24246047 at he
  have h := Nat.mod_add_div p 48492060
  let j := 2 * (p / 48492060) + 1
  let t := 24246030 * j + 14
  have ht : t + 3=p := by unfold t j; omega
  have hb : Boundary t := progression_boundary j (by unfold j; omega) (ht.symm ▸ hpr)
  have hr := hb.1.1
  have ht4 : t % 4 = 0 := by unfold t j; omega
  have ha := endpoint_zero hb.1.2.1 hb.2.1
  have hb' := endpoint_zero hb.1.2.2 hb.2.2.1
  have he' : Λ (t + 1) = 0 := hb.2.2.2.1
  refine ⟨t, by omega, hb,?_⟩
  rw [principal_one, ha, hb', he', vonMangoldt_apply_prime hb.2.2.2.2,
    zero_pair (n := 2 * t + 2) Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega),
    show Λ (2 * t + 4) = 0 from by
      by_contra hh
      obtain ⟨p', k, hp', hk, hpow⟩ :=
        (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hh)
      have h2 : 2 ∣ p'^k := by rw [hpow]; omega
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp
        (Nat.prime_two.dvd_of_dvd_pow h2)
      subst p'
      have hge : 3 ≤ k := by
        by_contra! hk'
        interval_cases k <;> norm_num at hpow <;> omega
      have hd := pow_dvd_pow 2 hge
      rw [hpow] at hd
      norm_num at hd
      omega]
  ring

/-- Every twelfth exponent from 13 gives a screened miss. -/
def spikeIndex (n : ℕ) := 3 ^ (1 + 12 * (n + 1)) - 1

/-- Keep track of 5, 7 and 9 together. Since the exponent starts at 13,
the period of 12 works even though 3 is a nonunit modulo 315. -/
private theorem spike_mod (n : ℕ) : 3 ^ (1 + 12 * (n + 1)) ≡ 108 [MOD 315] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 1 + 12 * (n.succ + 1) = (1 + 12 * (n + 1)) + 12 by omega, pow_add]
    exact (ih.mul_right (3 ^ 12)).trans (by decide)

private theorem five_incompatible (m : ℕ) : 5 ^ m % 63 ≠ 47 := by
  have hp : 5 ^ 6 ≡ 1 [MOD 63] := by decide
  have hr := (hp.pow (m / 6)).mul_left (5 ^ (m % 6))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hr
  change 5 ^ m % 63 = 5 ^ (m % 6) % 63 at hr
  rw [hr]
  have hlt := Nat.mod_lt m (by decide : 0 < 6)
  generalize m % 6 = r at hlt ⊢
  interval_cases r <;> decide

/-- The departing right factor is divisible by 5. Its residue modulo
63 rules out every power of 5, even if it is a multiple of 25. -/
private theorem spike_right_zero {t : ℕ} (h : t + 1 ≡ 108 [MOD 315]) :
    Λ (t + 3) = 0 := by
  have ha : t + 3 ≡ 110 [MOD 315] := h.add_right 2
  have hd : 5 ∣ t + 3 := by
    have h5 := ha.of_dvd (by decide : 5 ∣ 315)
    change (t + 3) % 5 = 0 at h5
    exact Nat.dvd_of_mod_eq_zero h5
  have h63 := ha.of_dvd (by decide : 63 ∣ 315)
  change (t + 3) % 63 = 47 at h63
  by_contra hn
  obtain ⟨p, m, hp, _, he⟩ :=
    (isPrimePow_nat_iff (t + 3)).mp (vonMangoldt_ne_zero_iff.mp hn)
  have he' : t + 3 = p ^ m := by omega
  rw [he'] at hd h63
  have h5 : Nat.Prime 5 := by decide
  have hpeq := (Nat.prime_dvd_prime_iff_eq h5 hp).mp (h5.dvd_of_dvd_pow hd)
  rw [← hpeq] at h63
  exact five_incompatible m h63

theorem spike_data (N : ℕ) : let t := spikeIndex N;
    N ≤ t ∧ Screen t ∧ ¬ Hit t ∧ Λ (2 * t + 1) = 0 ∧ Λ (2 * t + 3) = 0 ∧
      Λ (t + 3) = 0 ∧ Λ (t + 1) = Real.log 3 := by
  let k := 1 + 12 * (N + 1)
  let t := spikeIndex N
  have hk : 2 ≤ k := by unfold k; omega
  have ht : k < 3 ^ k :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) k)
  have he : t + 1 = 3 ^ k := by
    change 3 ^ k - 1 + 1 = 3 ^ k
    omega
  have hx : N + 10 ≤ t := by
    have : N + 10 ≤ k := by unfold k; omega
    omega
  have hr : t % 3 = 2 := by
    have h3 := dvd_pow_self 3 (by omega : k ≠ 0)
    rw [← he] at h3
    omega
  have hmod : t + 1 ≡ 108 [MOD 315] := by rw [he]; exact spike_mod N
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h1 : ¬ (2 * t + 1).Prime := by
    have ha := hmod.of_dvd (by decide : 5 ∣ 315)
    change (t + 1) % 5 = 3 at ha
    have hd : 5 ∣ 2 * t + 1 := by omega
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq h5 hp).mp hd
    omega
  have h2 : ¬ (2 * t + 3).Prime := by
    have ha := hmod.of_dvd (by decide : 7 ∣ 315)
    change (t + 1) % 7 = 3 at ha
    have hd : 7 ∣ 2 * t + 3 := by omega
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq h7 hp).mp hd
    omega
  have hp := power_screen_all (by omega : 0 < k) he
  refine ⟨show N ≤ t by omega, ⟨hr, hp⟩, fun h => h1 h.1, endpoint_zero hp.1 h1,
    endpoint_zero hp.2 h2, spike_right_zero hmod, ?_⟩
  change Λ (t + 1) = Real.log 3
  rw [he, vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime Nat.prime_three]
  norm_num

private theorem sharp_three :
    ∃ᶠ t : ℕ in atTop, (Screen t ∧ ¬Hit t) ∧ principal t 3 = threeBound := by
  rw [frequently_atTop]
  intro N
  obtain ⟨hn, hs, hm, ha, hb, hw, hl⟩ := spike_data N
  refine ⟨spikeIndex N, hn, ⟨hs, hm⟩, ?_⟩
  rw [principal_three _ hs.1, ha, hb, hw, hl, threeBound]
  ring

def missFilter : Filter ℕ :=
  atTop ⊓ Filter.principal {t | Screen t ∧ ¬Hit t}

private theorem realize {F : ℕ → ℝ} {L : ℝ}
    (upper : ∀ c > L, ∀ᶠ t in missFilter, F t < c)
    (lower : ∀ c < L, ∃ᶠ t in missFilter, c < F t) :
    limsup F missFilter = L := by
  have hb : missFilter.IsBoundedUnder (· ≤ ·) F :=
    ⟨L + 1, (upper (L + 1) (by linarith)).mono (fun _ ht => ht.le)⟩
  have hc : missFilter.IsCoboundedUnder (· ≤ ·) F :=
    IsCoboundedUnder.of_frequently_ge ((lower (L - 1) (by linarith)).mono fun _ h => h.le)
  exact le_antisymm ((limsup_le_iff hc hb).mpr upper) ((le_limsup_iff hc hb).mpr lower)

private theorem endpoint_log :
    Tendsto (fun t : ℕ => Real.log ((t + 3 : ℕ) : ℝ) - Real.log t) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b := (a.const_add 1).log (by norm_num)
  rw [add_zero, Real.log_one] at b
  apply b.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hp.ne']
  push_cast
  congr 1
  field_simp

private theorem grow_log : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable (grh : Goldbach.GRH)

include grh in
private theorem endpoint_one {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → jump t 1 - Real.log t < c := by
  have e := (principal_limit 1 grh (deviation_tendsto 1)).add endpoint_log
  rw [add_zero] at e
  filter_upwards [e.eventually (eventually_lt_nhds (show 0 < c - 1 by linarith)),
    grow_log.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with t ht hg ht1
  intro hs hm
  have hlg : Real.log t ≤ Real.log ((t + 3 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show t ≤ t + 3 by omega))
  change jump t 1 - principal t 1 + (Real.log ((t + 3 : ℕ) : ℝ) - Real.log t) < c - 1 at ht
  linarith only [ht, miss_one t hs hm (le_trans hg hlg)]

include grh in
theorem endpoint_false_positives {c : ℝ} (hc : c < 1) :
    ∃ᶠ t : ℕ in atTop, Boundary t ∧ Real.log t + c < jump t 1 := by
  have e := (principal_limit 1 grh (deviation_tendsto 1)).add endpoint_log
  rw [add_zero] at e
  apply (sharp_one.and_eventually
    (e.eventually (eventually_gt_nhds (show c - 1 < 0 by linarith)))).mono
  rintro t ⟨⟨ht, hh⟩, he⟩
  change c - 1 < jump t 1 - principal t 1 + (Real.log ((t + 3 : ℕ) : ℝ) - Real.log t) at he
  exact ⟨ht, by linarith only [hh, he]⟩

include grh in
theorem logarithmic_miss_limsup :
    limsup (fun t : ℕ => jump t 1 - Real.log t) missFilter = 1 := by
  apply realize
  · intro c hc
    apply eventually_inf_principal.mpr
    exact (endpoint_one grh hc).mono fun _ h hs => h hs.1 hs.2
  · intro c hc
    apply frequently_inf_principal.mpr
    apply (endpoint_false_positives grh hc).mono
    rintro t ⟨h, hj⟩
    exact ⟨⟨h.1, fun ht => h.2.1 ht.1⟩, by linarith only [hj]⟩

include grh in
private theorem endpoint_three {c : ℝ} (hc : threeBound < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → jump t 3 < c := by
  have e := principal_limit 3 grh (deviation_tendsto 3)
  filter_upwards [e.eventually (eventually_lt_nhds
    (show 0 < c - threeBound by linarith))] with t ht
  intro hs hm
  linarith only [ht, miss_three t hs hm]

include grh in
theorem modulus_three_miss_limsup :
    limsup (fun t : ℕ => jump t 3) missFilter = threeBound := by
  apply realize
  · intro c hc
    apply eventually_inf_principal.mpr
    exact (endpoint_three grh hc).mono fun _ h hs => h hs.1 hs.2
  · intro c hc
    apply frequently_inf_principal.mpr
    have e := principal_limit 3 grh (deviation_tendsto 3)
    apply (sharp_three.and_eventually (e.eventually (eventually_gt_nhds
      (show c - threeBound < 0 by linarith)))).mono
    rintro t ⟨⟨ht, hh⟩, he⟩
    exact ⟨ht, by linarith only [hh, he]⟩

include grh in
theorem logarithmic_test {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → (Real.log t + c < jump t 1 ↔ Hit t) := by
  have hA' := fixed_admissible 1
  unfold Admissible at hA'
  filter_upwards [endpoint_one grh hc, eventual_test, hA',
    grow_log.eventually (eventually_ge_atTop (c + 4))] with t hu he hA hl
  intro hs
  obtain ⟨d, hd, hb, hm⟩ := hA
  constructor
  · intro h
    by_contra h'
    linarith only [hu hs h', h]
  · intro h
    have hj := (he hs.1 1 d hd hb hm).mpr h
    nlinarith only [hl, hj, hc, sq_nonneg (Real.log t - 2)]

include grh in
theorem four_test :
    ∀ᶠ t : ℕ in atTop, Screen t → ((4 : ℝ) < jump t 3 ↔ Hit t) := by
  have hA' := fixed_admissible 3
  unfold Admissible at hA'
  filter_upwards [endpoint_three grh threeBound_lt_four, eventual_test, hA',
    grow_log.eventually (eventually_ge_atTop 4)] with t hu he hA hl
  intro hs
  obtain ⟨d, hd, hb, hm⟩ := hA
  constructor
  · intro h
    by_contra h'
    exact h.not_ge (hu hs h').le
  · intro h
    have hj := (he hs.1 3 d hd hb hm).mpr h
    nlinarith only [hl, hj, sq_nonneg (Real.log t - 2)]


private theorem hits_iff (test : ℕ → Prop)
    (ht : ∀ᶠ t : ℕ in atTop, Screen t → (test t ↔ Hit t)) :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ test t := by
  constructor
  · intro h
    have hf := (twins_iff_jump _ (fixed_admissible 3)).mp h
    have hA' := fixed_admissible 3
    unfold Admissible at hA'
    unfold Crosses at hf
    apply (hf.and_eventually (ht.and (eventual_test.and hA'))).mono
    rintro t ⟨⟨hr, hj⟩, hb, he, d, hd, hs, hm⟩
    have hit := (he hr 3 d hd hs hm).mp hj
    have sc : Screen t := ⟨hr, prime_passes hit.1, prime_passes hit.2⟩
    exact ⟨sc, (hb sc).mpr hit⟩
  · intro h N
    obtain ⟨t, ⟨hs, hj⟩, he, hn⟩ := (h.and_eventually (ht.and (eventually_ge_atTop N))).exists
    refine ⟨2 * t + 1, by omega,?_⟩
    rw [show 2 * t + 1 + 2 = 2 * t + 3 by omega]
    exact (he hs).mp hj

include grh in
theorem twins_iff_four :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ 4 < jump t 3 :=
  hits_iff _ (four_test grh)

include grh in
theorem twins_iff_offset {c : ℝ} (hc : 1 < c) :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ Real.log t + c < jump t 1 :=
  hits_iff _ (logarithmic_test grh hc)

#print axioms twins_iff_four
#print axioms twins_iff_offset

#print axioms logarithmic_miss_limsup
#print axioms modulus_three_miss_limsup
#print axioms logarithmic_test
#print axioms four_test

/-! ### Fixed-modulus detection without GRH

Sources: Joint criteria, Note 451, and Write Up Theorems Recommended,
Screened jumps reciprocal tests, 1 January 2027. We retain the exact
adjacent-block identity and use only the one-sided estimate on misses.
The reduced-class means use the fixed-modulus Wiener–Ikehara theorem.
See https://write-up-theorems-recommended.dreamymeter1.chatgpt.site/#screened-jumps
-/

open RiemannResearch.NumberTheory.PrimeNumberTheorem

theorem card_limit_three (a : ZMod 3) :
    Tendsto (fun X : ℕ => ((fiber X 3 a).card : ℝ) / X) atTop (𝓝 (1/3)) := by
  have hz : Tendsto (fun X : ℕ => (1 : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun X : ℕ => ((fiber X 3 a).card : ℝ) / X - 1/3) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hp : 0 < (X : ℝ) := by exact_mod_cast hX
    have hN : |((fiber X 3 a).card : ℝ) - (X : ℝ) / 3| ≤ 1 := by
      simpa only [Nat.cast_ofNat] using size_error X 3 a
    rw [Real.norm_eq_abs, show ((fiber X 3 a).card : ℝ) / X - 1/3 =
        (((fiber X 3 a).card : ℝ) - (X : ℝ) / 3) / X by field_simp,
        abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hN hp.le
  simpa only [sub_add_cancel, zero_add] using h.add_const (1 / 3 : ℝ)

/-- WeakPNT_AP uses the half-open sum, while psiClass includes its upper endpoint. -/
private theorem psi_three_affine (b : ZMod 3) (hb : IsUnit b) (h m : ℕ) (hm : 0 < m) :
    Tendsto (fun X : ℕ => psiClass b (m * X + h) / X) atTop (𝓝 ((m : ℝ) / 2)) := by
  have hc : b.val.Coprime 3 := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using hb)
  have hw := WeakPNT_AP (by decide : 3 ≥ 1) hc b.val_lt
  rw [show Nat.totient 3 = 2 by decide] at hw
  let N (X : ℕ) := m * X + h + 1
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with X hX
    have := Nat.mul_le_mul_right X (show 1 ≤ m from hm)
    dsimp [N]
    omega
  have hratio : Tendsto (fun X : ℕ => (N X : ℝ) / X) atTop (𝓝 (m : ℝ)) := by
    have hh : Tendsto (fun X : ℕ => ((h : ℝ) + 1) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := hh.const_add (m : ℝ)
    rw [add_zero] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hp : 0 < (X : ℝ) := by exact_mod_cast hX
    dsimp [N]
    push_cast
    field_simp
    ring
  have ht := (hw.comp hN).mul hratio
  rw [show 1 / ((2 : ℕ) : ℝ) * m = (m : ℝ) / 2 by push_cast; ring] at ht
  apply ht.congr'
  filter_upwards with X
  have hf : ((range (N X)).filter fun n : ℕ => n % 3 = b.val) =
      ((range (N X)).filter fun n : ℕ => (n : ZMod 3) = b) := by
    ext n
    have he : n % 3 = b.val % 3 ↔ (n : ZMod 3) = b := by
      rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
    rw [Nat.mod_eq_of_lt b.val_lt] at he
    simp only [mem_filter, he]
  have hp : (N X : ℝ) ≠ 0 := by dsimp [N]; positivity
  simp only [Function.comp_apply, cumsum, ← sum_filter, hf]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]
  rfl

theorem mean_limit_fixed_three (h : ℕ) (a : ZMod 3) (ha : IsUnit (a + (h : ZMod 3))) :
    Tendsto (fun X : ℕ => classMean X 3 (fun n => Λ (n+h)) a) atTop (𝓝 (3/2)) := by
  have ht := ((psi_three_affine _ ha h 2 (by decide)).sub
    (psi_three_affine _ ha h 1 (by decide))).div (card_limit_three a) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hp : 0 < (X : ℝ) := by exact_mod_cast hX
  unfold classMean
  rw [Pi.div_apply, fiber_shift_exact, ← sub_div, div_div_div_cancel_right₀ hp.ne']


/-- At the departing and the even left endpoint only powers of three contribute. -/
theorem nonunit_limit_three :
    Tendsto (fun X : ℕ => classMean X 3 left 0 * (Real.log X + 4)) atTop (𝓝 0) := by
  have b (k : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
       (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hlim := ((b 2).add ((b 1).const_mul (Real.log 2 + 4))).add
    ((b 0).const_mul (Real.log 2 * 4))
  simp only [mul_zero, add_zero] at hlim
  have hsum : Tendsto (fun X : ℕ =>
      (∑ n ∈ fiber X 3 0, left n) * (Real.log X + 4) / X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hp : 0 < (X : ℝ) := by exact_mod_cast hX
    have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X from hX))
    have hs : |∑ n ∈ fiber X 3 0, left n| ≤ Real.log (2 * (X : ℝ)) := by
      simpa only [Nat.cast_zero, add_zero, left] using
        nonunit_shift_bound X 0 (0 : ZMod 3) (by simp)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'] at hs
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp,
        abs_of_nonneg (by positivity : 0 ≤ Real.log X + 4)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ Real.log X + 4)) hp.le).trans ?_
    exact le_of_eq (by ring)
  have ht := hsum.div (card_limit_three 0) (by norm_num)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hp : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [Pi.div_apply, div_div_div_cancel_right₀ hp.ne', classMean, div_mul_eq_mul_div]

/-- Number of screened misses above c through X. -/
def falsePositiveCount (c : ℝ) (X : ℕ) : ℕ := by
  classical
  exact ((range (X + 1)).filter fun t => Screen t ∧ ¬Hit t ∧ c < jump t 3).card

/-- Remove the possible bonus at a departing power of three. -/
def correctedJump (t : ℕ) : ℝ := jump t 3 - 3 / 2 * Λ (t + 1)

/-- Normalize using q/φ(q) and the same q on both blocks. -/
def normalizedJump (t q : ℕ) [NeZero q] : ℝ :=
  9 * jump t q / (4 * ((q : ℝ) / q.totient) ^ 2)

/-- H_X^{jump}. The window tests the odd start. -/
def crossingMass (X : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ (range (X + 1)).filter
    (fun t => Screen t ∧ X < 2 * t + 1 ∧ 2 * t + 1 ≤ 2 * X), max (jump t 3 - 4) 0

private def missEnvelope (t : ℕ) : ℝ :=
  classMean (t + 1) 3 left 2 * classMean t 3 right 2 +
    Real.log 3 * classMean t 3 right 0 +
    2 * (classMean (t + 1) 3 left 0 * (Real.log ((t + 1 : ℕ) : ℝ) + 4)) +
    deviation (t + 1) 3 - deviation t 3

private theorem unit_right_zero :
    Tendsto (fun t : ℕ => classMean t 3 right 0) atTop (𝓝 (3 / 2)) := by
  apply mean_limit_fixed_three 2 0
  rw [zero_add]
  exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)

private theorem missEnvelope_limit : Tendsto missEnvelope atTop (𝓝 threeBound) := by
  have hu : IsUnit (2 : ZMod 3) := by
    simpa using (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  have hl : Tendsto (fun t : ℕ => classMean t 3 left 2) atTop (𝓝 (3/2)) :=
    mean_limit_fixed_three 0 2 (by simpa using hu)
  have hr : Tendsto (fun t : ℕ => classMean t 3 right 2) atTop (𝓝 (3/2)) := by
    apply mean_limit_fixed_three 2 2
    rw [show (2 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 1 by decide]
    exact isUnit_one
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hd := deviation_tendsto 3
  have he := (((((hl.comp hs).mul hr).add (unit_right_zero.const_mul (Real.log 3))).add
    ((nonunit_limit_three.comp hs).const_mul 2)).add (hd.comp hs)).sub hd
  rw [show threeBound = 3/2 * (3/2) + Real.log 3 * (3/2) + 2 * 0 + 0 - 0 by
    unfold threeBound; ring]
  exact he

private theorem jump_le_missEnvelope (ht : 6 ≤ X) (hs : Screen X) (hm : ¬Hit X)
    (hb : classMean X 3 right 0 ≤ 2) : jump X 3 ≤ missEnvelope X := by
  have hr := hs.1
  have hy : ((X + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  have he : ((2 * X + 2 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  have ho : ((2 * X + 1 : ℕ) : ZMod 3) = 2 := by
    have h : ((2 * X + 1 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by change (2 * X + 1) % 3 = 2 % 3; omega)
    simpa using h
  have hmeans := crude_small X 3 (by omega)
  have hA := (hmeans (X+1)).1.1
  have hB := (hmeans (X+1)).2.1
  have hU := (hmeans (2*X+1)).1.1
  have hV := (hmeans (2*X+1)).2.1
  simp only [P, hy, ho] at hA hB hU hV
  have odd : term X 3 (2*X+1) ≤ classMean (X+1) 3 left 2 * classMean X 3 right 2 := by
    have hl : 0 ≤ left (2*X+1) := vonMangoldt_nonneg
    have hu : 0 ≤ right (2*X+1) := vonMangoldt_nonneg
    simp only [term, P, ho]
    rcases endpoint_miss X hs hm with h | h
    · rw [h]
      nlinarith only [mul_nonneg hU hu]
    · rw [h]
      nlinarith only [mul_nonneg hV hl]
  have hlog : 2 ≤ Real.log ((X + 1 : ℕ) : ℝ) + 4 := by
    have h : 1 ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X + 1)
    linarith only [Real.log_nonneg h]
  have even : term X 3 (2 * X + 2) ≤
      classMean (X+1) 3 left 0 * (Real.log ((X + 1 : ℕ) : ℝ) + 4) := by
    have hz : left (2 * X + 2) = 0 :=
      zero_pair Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega)
    have hu : 0 ≤ right (2 * X + 2) := vonMangoldt_nonneg
    simp only [term, P, he, hz]
    nlinarith only [mul_nonneg hA hu, mul_le_mul_of_nonneg_left (hb.trans hlog) hA]
  have dep : -term X 3 (X+1) ≤ Real.log 3 * classMean X 3 right 0 +
      classMean (X+1) 3 left 0 * (Real.log ((X + 1 : ℕ) : ℝ) + 4) := by
    have ha : left (X+1) ≤ Real.log 3 := by
      simpa [left] using prime_div_bound (n := X + 1) Nat.prime_three (by omega)
    have hu : right (X+1) ≤ Real.log ((X + 1 : ℕ) : ℝ) + 4 :=
      lambda_cap (X+1) (n := X+1+2) (by omega) (by omega) (by omega)
    have hl : 0 ≤ left (X+1) := vonMangoldt_nonneg
    have hv : 0 ≤ right (X+1) := vonMangoldt_nonneg
    simp only [term, P, hy]
    nlinarith only [mul_nonneg hl hv, mul_nonneg hA hB, mul_le_mul_of_nonneg_right ha hB,
      mul_le_mul_of_nonneg_left hu hA]
  rw [jump_exact, missEnvelope]
  linarith only [odd, even, dep]

/-- At fixed modulus three the upper bound needs no zero-location assumption. -/
theorem miss_three_unconditional {c : ℝ} (hc : threeBound < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬Hit t → jump t 3 < c := by
  filter_upwards [eventually_ge_atTop 6, missEnvelope_limit.eventually (eventually_lt_nhds hc),
    unit_right_zero.eventually (eventually_lt_nhds (show (3:ℝ)/2 < 2 by norm_num))] with t ht he hb
  intro hs hm
  exact (jump_le_missEnvelope t ht hs hm hb.le).trans_lt he

/-- Note 451. At all sufficiently late screened indices, four detects precisely the hits. -/
theorem four_test_unconditional :
    ∀ᶠ t : ℕ in atTop, Screen t → ((4 : ℝ) < jump t 3 ↔ Hit t) := by
  have hA' := fixed_admissible 3
  unfold Admissible at hA'
  filter_upwards [miss_three_unconditional threeBound_lt_four, eventual_test, hA',
    grow_log.eventually (eventually_ge_atTop 4)] with t hu he hA hl
  intro hs
  obtain ⟨d, hd, hb, hm⟩ := hA
  constructor
  · intro h
    by_contra h'
    exact h.not_ge (hu hs h').le
  · intro h
    have hj := (he hs.1 3 d hd hb hm).mpr h
    nlinarith only [hl, hj, sq_nonneg (Real.log t - 2)]

/-- Recurrence of the crossings is a separate assertion. -/
theorem twins_iff_four_unconditional :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ 4 < jump t 3 :=
  hits_iff _ four_test_unconditional

/-! ### Exact separation of exceptional screened misses

Refinement of the modulus-three recommendation (Write Up Theorems Recommended,
screened jumps, 1 January 2027). Keep the two means on their respective blocks.
The departing and even left endpoints belong to the same class, so their
right means cancel. Only the left mean of class zero needs a rate.
-/

/-- The background after the incoming and departing point values are separated. -/
def backgroundThree (t : ℕ) : ℝ :=
  classMean (t + 1) 3 left 2 * classMean t 3 right 2 +
    classMean (t + 1) 3 left 0 * (Λ (t + 3) - Λ (2 * t + 4)) +
    deviation (t + 1) 3 - deviation t 3

/-- A signed identity on the full residue class, including hits and powers. -/
theorem three_split (t : ℕ) (hr : t % 3 = 2) :
    jump t 3 = backgroundThree t +
      Λ (2 * t + 1) * Λ (2 * t + 3) -
      Λ (2 * t + 1) * classMean t 3 right 2 -
      classMean (t + 1) 3 left 2 * Λ (2 * t + 3) +
      Λ (t + 1) * (classMean t 3 right 0 - Λ (t + 3)) := by
  have hy : ((t + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  have he : ((2 * t + 2 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  have ho : ((2 * t + 1 : ℕ) : ZMod 3) = 2 := by
    have h : ((2 * t + 1 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by change (2 * t + 1) % 3 = 2 % 3; omega)
    simpa using h
  have hz : Λ (2 * t + 2) = 0 :=
    zero_pair Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega)
  rw [jump_exact, backgroundThree]
  simp only [term, P, hy, he, ho]
  simp only [left, right, hz, show 2 * t + 1 + 2 = 2 * t + 3 by omega,
    show 2 * t + 2 + 2 = 2 * t + 4 by omega, show t + 1 + 2 = t + 3 by omega]
  ring

private theorem unit_left_two :
    Tendsto (fun t : ℕ => classMean (t + 1) 3 left 2) atTop (𝓝 (3 / 2)) := by
  have hu : IsUnit (2 : ZMod 3) := by
    simpa using (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  have hl : Tendsto (fun t : ℕ => classMean t 3 left 2) atTop (𝓝 (3 / 2)) :=
    mean_limit_fixed_three 0 2 (by simpa using hu)
  exact hl.comp (tendsto_add_atTop_nat 1)

private theorem unit_right_two :
    Tendsto (fun t : ℕ => classMean t 3 right 2) atTop (𝓝 (3 / 2)) := by
  apply mean_limit_fixed_three 2 2
  rw [show (2 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 1 by decide]
  exact isUnit_one

theorem backgroundThree_limit : Tendsto backgroundThree atTop (𝓝 (9 / 4)) := by
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h : Tendsto (fun t : ℕ => classMean (t + 1) 3 left 0 *
      (Λ (t + 3) - Λ (2 * t + 4))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (nonunit_limit_three.comp hs)
    filter_upwards [eventually_ge_atTop 6] with t ht
    have hp := ((crude_small t 3 (by omega)) 0).1.1
    simp only [P, Nat.cast_zero] at hp
    have ha := lambda_cap (t + 1) (n := t + 3) (by omega) (by omega) (by omega)
    have hb := lambda_cap (t + 1) (n := 2 * t + 4) (by omega) (by omega) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
      constructor <;> linarith only [ha, hb, vonMangoldt_nonneg (n := t + 3),
        vonMangoldt_nonneg (n := 2 * t + 4)])) hp
  have hd := deviation_tendsto 3
  have ht := (((unit_left_two.mul unit_right_two).add h).add (hd.comp hs)).sub hd
  norm_num at ht
  exact ht

/-- The exceptional level is produced by a power of three at departure
and three vanishing Mangoldt values. -/
def ThreeSpike (t : ℕ) : Prop :=
  Λ (t + 1) ≠ 0 ∧ Λ (2 * t + 1) = 0 ∧ Λ (2 * t + 3) = 0 ∧ Λ (t + 3) = 0

/-- On the screen the departing left endpoint is a multiple of three.
A nonzero Mangoldt value forces a strictly positive exponent. -/
theorem screened_power_three {t : ℕ} (hs : Screen t) (h : Λ (t + 1) ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ t + 1 = 3 ^ k := by
  have hr := hs.1
  have hd : 3 ∣ t + 1 := by omega
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff (t + 1)).mp
    (vonMangoldt_ne_zero_iff.mp h)
  have he' : t + 1 = p ^ k := by omega
  rw [he'] at hd
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hd)
  exact ⟨k, by omega, by rw [he', heq]⟩


private theorem departure_value {t : ℕ} (hs : Screen t) (h : Λ (t + 1) ≠ 0) :
    Λ (t + 1) = Real.log 3 := by
  obtain ⟨k, hk, he⟩ := screened_power_three hs h
  rw [he, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime Nat.prime_three]
  norm_num

private theorem log_five : (3 : ℝ) / 2 < Real.log 5 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9 / 10)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1 / (5 * (9 / 10)^15))
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at b
  norm_num at b
  linarith

private theorem dep_gap {t : ℕ} (hs : Screen t) (h : Λ (t + 1) ≠ 0)
    (hw : Λ (t + 3) ≠ 0) : Real.log 5 ≤ Λ (t + 3) := by
  have hr := hs.1
  have h2 : ¬ 2 ∣ t + 1 := fun he =>
    h (zero_pair Nat.prime_two Nat.prime_three (by decide) he (by omega))
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hw)
  have he' : t + 3 = p ^ k := by omega
  have hd : p ∣ t + 3 := he'.symm ▸ dvd_pow_self p hk.ne'
  have hp5 : 5 ≤ p := by
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp3 : p ≠ 3 := by rintro rfl; omega
    have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have := hp.two_le
    omega
  rw [he', vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hp5)

/-- Height of a spike, with the actual departing class mean. -/
def crestThree (t : ℕ) : ℝ :=
  backgroundThree t + Real.log 3 * classMean t 3 right 0

theorem crestThree_limit : Tendsto crestThree atTop (𝓝 threeBound) := by
  have ht := backgroundThree_limit.add (unit_right_zero.const_mul (Real.log 3))
  rw [show threeBound = 9 / 4 + Real.log 3 * (3 / 2) by unfold threeBound; ring]
  exact ht

theorem spike_exact {t : ℕ} (hs : Screen t) (hp : ThreeSpike t) :
    jump t 3 = crestThree t := by
  obtain ⟨hl, ha, hb, hw⟩ := hp
  rw [three_split t hs.1, ha, hb, hw, departure_value hs hl, crestThree]
  ring

private theorem large_odd {t n : ℕ} (ht : 1 ≤ t) (hn : t ≤ n)
    (hl : 4 ≤ Real.log t) (hp : NoPower n) (he : Λ n ≠ 0) : 4 ≤ Λ n := by
  have h : n.Prime := by
    by_contra h
    exact he (endpoint_zero hp h)
  rw [vonMangoldt_apply_prime h]
  exact hl.trans (Real.log_le_log (by exact_mod_cast (show 0 < t from ht))
    (by exact_mod_cast hn))

/-- Sharp dichotomy. After a finite initial segment each screened miss either
equals the upper curve or lies at or below the lower curve. -/
theorem nonspike_le_background :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → ¬ ThreeSpike t → jump t 3 ≤ backgroundThree t := by
  filter_upwards [unit_left_two.eventually (eventually_gt_nhds (by norm_num : (1:ℝ) < 3 / 2)),
    unit_right_two.eventually (eventually_gt_nhds (by norm_num : (1:ℝ) < 3 / 2)),
    unit_right_zero.eventually (eventually_lt_nhds log_five),
    (unit_right_zero.const_mul (Real.log 3)).eventually (eventually_lt_nhds
      (show Real.log 3 * (3 / 2) < 4 by
        have := threeBound_lt_four
        unfold threeBound at this
        linarith)), grow_log.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with t hu hv hb hbonus hlog ht
  intro hs hm hx
  have hod := endpoint_miss t hs hm
  change Λ (2 * t + 1) = 0 ∨ Λ (2 * t + 3) = 0 at hod
  have ha : 0 ≤ Λ (2 * t + 1) := vonMangoldt_nonneg
  have hc : 0 ≤ Λ (2 * t + 3) := vonMangoldt_nonneg
  have hu' : 1 ≤ classMean (t + 1) 3 left 2 := hu.le
  have hv' : 1 ≤ classMean t 3 right 2 := hv.le
  have hap := le_mul_of_one_le_right ha hv'
  have hcp := le_mul_of_one_le_left hc hu'
  have hp : Λ (2 * t + 1) * Λ (2 * t + 3) = 0 := mul_eq_zero.mpr hod
  rw [three_split t hs.1, hp]
  by_cases hd : Λ (t + 1) = 0
  · rw [hd]
    linarith only [ha, hc, hap, hcp]
  rw [departure_value hs hd]
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hQ : Real.log 3 * (classMean t 3 right 0 - Λ (t + 3)) < 4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_self _ (vonMangoldt_nonneg (n := t + 3))) hl) hbonus
  by_cases h₁ : Λ (2 * t + 1) = 0
  · by_cases h₂ : Λ (2 * t + 3) = 0
    · have hw : Λ (t + 3) ≠ 0 := fun he => hx ⟨hd, h₁, h₂, he⟩
      have hg : classMean t 3 right 0 ≤ Λ (t + 3) := hb.le.trans (dep_gap hs hd hw)
      linarith only [ha, hc, hap, hcp, mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hg)]
    · linarith only [ha, hap, hcp, hQ, large_odd ht (by omega) hlog hs.2.2 h₂]
  · linarith only [hc, hap, hcp, hQ, large_odd ht (by omega) hlog hs.2.1 h₁]

/-- In the open gap, all late false positives are precisely the spikes. -/
theorem false_positive_iff_spike {c : ℝ} (hc : 9 / 4 < c) (hc' : c < threeBound) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → (c < jump t 3 ↔ ThreeSpike t) := by
  filter_upwards [nonspike_le_background, backgroundThree_limit.eventually
    (eventually_lt_nhds hc), crestThree_limit.eventually (eventually_gt_nhds hc')]
    with t h hb he
  intro hs hm
  constructor
  · intro hj
    by_contra hx
    exact hj.not_ge ((h hs hm hx).trans hb.le)
  · intro hp
    rw [spike_exact hs hp]
    exact he

private theorem spikeIndex_info (n : ℕ) :
    n ≤ spikeIndex n ∧ Screen (spikeIndex n) ∧ ¬ Hit (spikeIndex n) ∧
      ThreeSpike (spikeIndex n) := by
  obtain ⟨hn, hs, hm, ha, hb, hw, hl⟩ := spike_data n
  exact ⟨hn, hs, hm, by rw [hl]; exact (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne',
    ha, hb, hw⟩

theorem spikeIndex_limit :
    Tendsto (fun n => jump (spikeIndex n) 3) atTop (𝓝 threeBound) := by
  have ht : Tendsto spikeIndex atTop atTop :=
    tendsto_atTop_mono (fun n => (spikeIndex_info n).1) tendsto_id
  apply (crestThree_limit.comp ht).congr
  intro n
  obtain ⟨_, hs, _, hp⟩ := spikeIndex_info n
  exact (spike_exact hs hp).symm

theorem modulus_three_miss_limsup_unconditional :
    limsup (fun t : ℕ => jump t 3) missFilter = threeBound := by
  apply realize
  · intro c hc
    apply eventually_inf_principal.mpr
    exact (miss_three_unconditional hc).mono fun _ h hs => h hs.1 hs.2
  · intro c hc
    apply frequently_inf_principal.mpr
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hj⟩ := ((eventually_ge_atTop N).and
      (spikeIndex_limit.eventually (eventually_gt_nhds hc))).exists
    obtain ⟨h, hs, hm, _⟩ := spikeIndex_info n
    exact ⟨spikeIndex n, hn.trans h, ⟨hs, hm⟩, hj⟩

private theorem corrected_crest_limit :
    Tendsto (fun t => crestThree t - 3 / 2 * Real.log 3) atTop (𝓝 (9 / 4)) := by
  simpa only [threeBound, add_sub_cancel_right] using
    crestThree_limit.sub_const (3 / 2 * Real.log 3)

theorem corrected_miss_upper {c : ℝ} (hc : 9 / 4 < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → correctedJump t < c := by
  filter_upwards [nonspike_le_background, backgroundThree_limit.eventually
    (eventually_lt_nhds hc), corrected_crest_limit.eventually (eventually_lt_nhds hc)]
    with t h hb he
  intro hs hm
  unfold correctedJump
  by_cases hp : ThreeSpike t
  · rw [spike_exact hs hp, departure_value hs hp.1]
    exact he
  exact lt_of_le_of_lt ((sub_le_self _ (mul_nonneg (by norm_num) vonMangoldt_nonneg)).trans
    (h hs hm hp)) hb

theorem corrected_miss_limsup :
    limsup correctedJump missFilter = 9 / 4 := by
  apply realize
  · intro c hc
    apply eventually_inf_principal.mpr
    exact (corrected_miss_upper hc).mono fun _ h hs => h hs.1 hs.2
  · intro c hc
    apply frequently_inf_principal.mpr
    rw [frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.1 (corrected_crest_limit.eventually (eventually_gt_nhds hc))
    obtain ⟨hn, hs, hm, hp⟩ := spikeIndex_info (N + M)
    refine ⟨spikeIndex (N + M), by omega, ⟨hs, hm⟩, ?_⟩
    rw [correctedJump, spike_exact hs hp, departure_value hs hp.1]
    exact hM _ (by omega)

private theorem hits_grow (c : ℝ) :
    ∀ᶠ t : ℕ in atTop, Screen t → Hit t → c < correctedJump t := by
  have hA' := fixed_admissible 3
  unfold Admissible at hA'
  filter_upwards [eventual_test, hA',
    grow_log.eventually (eventually_ge_atTop (c + 3 / 2 * Real.log 3 + 2))]
    with t he hA hl
  intro hs hh
  obtain ⟨d, hd, hb, hm⟩ := hA
  have hj := (he hs.1 3 d hd hb hm).mpr hh
  have hr := hs.1
  have h3 : Λ (t + 1) ≤ Real.log 3 := by
    simpa using prime_div_bound (n := t + 1) Nat.prime_three (by omega)
  unfold correctedJump
  nlinarith only [hl, hj, h3, sq_nonneg (Real.log t - 1)]

theorem corrected_test {c : ℝ} (hc : 9 / 4 < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → (c < correctedJump t ↔ Hit t) := by
  filter_upwards [hits_grow c, corrected_miss_upper hc] with t hh hu
  intro hs
  exact ⟨fun h => Classical.byContradiction fun hm => h.not_ge (hu hs hm).le, hh hs⟩

theorem twins_iff_corrected_cutoff {c : ℝ} (hc : 9 / 4 < c) :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ c < correctedJump t :=
  hits_iff _ (corrected_test hc)

theorem sharp_test {c : ℝ} (hc : threeBound < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → (c < jump t 3 ↔ Hit t) := by
  filter_upwards [hits_grow c, miss_three_unconditional hc] with t hh hu
  intro hs
  refine ⟨fun h => Classical.byContradiction fun hm => h.not_ge (hu hs hm).le, fun ht => ?_⟩
  exact (hh hs ht).trans_le (sub_le_self _ (mul_nonneg (by norm_num) vonMangoldt_nonneg))

theorem twins_iff_sharp_cutoff {c : ℝ} (hc : threeBound < c) :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ c < jump t 3 :=
  hits_iff _ (sharp_test hc)

/-- An attainable moving cutoff tending to the sharp constant. This avoids
a claim about the sign of the residual at the fixed boundary itself. -/
theorem crest_test :
    ∀ᶠ t : ℕ in atTop, Screen t → (crestThree t < jump t 3 ↔ Hit t) := by
  filter_upwards [nonspike_le_background, four_test_unconditional,
    crestThree_limit.eventually (eventually_lt_nhds threeBound_lt_four),
    unit_right_zero.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 3 / 2))]
    with t h hfour hlt hp
  intro hs
  constructor
  · intro hj
    by_contra hm
    by_cases hx : ThreeSpike t
    · exact hj.ne (spike_exact hs hx).symm
    have hl : backgroundThree t ≤ crestThree t :=
      le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg (by norm_num)) hp.le)
    exact hj.not_ge ((h hs hm hx).trans hl)
  · exact fun hh => hlt.trans ((hfour hs).mpr hh)

/-- The original schedule criterion with no unbounded-jump quantifier. -/
theorem corrected_iff_crest (V : ℕ → ℕ) [∀ t, NeZero (V t)] :
    (∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔
      ∃ᶠ t : ℕ in atTop, Screen t ∧ crestThree t < jump t 3 :=
  (twins_iff_band V).symm.trans (hits_iff _ crest_test)

/-- Both fixed-cutoff versions hold for every positive schedule. -/
theorem corrected_iff_fixed_cutoffs (V : ℕ → ℕ) [∀ t, NeZero (V t)]
    {c d : ℝ} (hc : threeBound < c) (hd : 9 / 4 < d) :
    ((∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔
      ∃ᶠ t : ℕ in atTop, Screen t ∧ c < jump t 3) ∧
    ((∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔
      ∃ᶠ t : ℕ in atTop, Screen t ∧ d < correctedJump t) :=
  ⟨(twins_iff_band V).symm.trans (twins_iff_sharp_cutoff hc),
   (twins_iff_band V).symm.trans (twins_iff_corrected_cutoff hd)⟩

#print axioms four_test_unconditional
#print axioms twins_iff_four_unconditional
end RiemannResearch.Analysis.PrimorialProjection.Adjacent

run_cmd do
  for decl in [
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.power_screen_all,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.modulus_three_miss_limsup_unconditional,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.corrected_miss_limsup,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.false_positive_iff_spike,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.twins_iff_corrected_cutoff,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.twins_iff_sharp_cutoff,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.crest_test,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.corrected_iff_fixed_cutoffs,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.corrected_iff_crest,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.four_test_unconditional,
      ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.twins_iff_four_unconditional] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
