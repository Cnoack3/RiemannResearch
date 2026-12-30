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

set_option exponentiation.threshold 512 in
private theorem sharp_three :
    ∃ᶠ t : ℕ in atTop, (Screen t ∧ ¬Hit t) ∧ principal t 3 = threeBound := by
  rw [frequently_atTop]
  intro N
  let k := 1 + 420 * (N + 1)
  let t := 3 ^ k - 1
  have hk : 1 ≤ k := by unfold k; omega
  have ht : k < 3 ^ k :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) k)
  have he : t + 1 = 3 ^ k := by unfold t; omega
  have hx : N + 10 ≤ t := by
    have : N + 10 ≤ k := by unfold k; omega
    omega
  have hr : t % 3 = 2 := by
    have h3 := dvd_pow_self 3 (by omega : k ≠ 0)
    rw [← he] at h3
    omega
  have hpow : 3 ^ 420 ≡ 1 [MOD 1225] := by decide
  have hmod : t + 1 ≡ 3 [MOD 1225] := by
    rw [he, show k = 1 + 420 * (N + 1) from rfl, pow_add, pow_one, pow_mul]
    simpa only [one_pow, mul_one] using (hpow.pow (N + 1)).mul_left 3
  change (t + 1)%1225 = 3 at hmod
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hn (n p : ℕ) (hp : p.Prime) (ha : p ∣ n) (hb : ¬ p ^ 2 ∣ n) (hc : p < n) :
      NoPower n ∧ ¬ n.Prime :=
    ⟨exclude_power hp ha hb, fun h => hc.ne ((Nat.prime_dvd_prime_iff_eq hp h).mp ha)⟩
  have h1 := hn (2 * t + 1) 5 h5 (by omega) (by change ¬ 25 ∣ _; omega) (by omega)
  have h2 := hn (2 * t + 3) 7 h7 (by omega) (by change ¬ 49 ∣ _; omega) (by omega)
  have h3 := hn (t + 3) 5 h5 (by omega) (by change ¬ 25 ∣ _; omega) (by omega)
  refine ⟨t, by omega, ⟨⟨hr, h1.1, h2.1⟩, fun h => h1.2 h.1⟩,?_⟩
  rw [principal_three t hr, endpoint_zero h1.1 h1.2, endpoint_zero h2.1 h2.2,
    endpoint_zero h3.1 h3.2, he, vonMangoldt_apply_pow (by omega : k ≠ 0),
    vonMangoldt_apply_prime Nat.prime_three]
  unfold threeBound
  push_cast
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
end RiemannResearch.Analysis.PrimorialProjection.Adjacent
