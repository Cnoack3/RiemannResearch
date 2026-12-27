import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.MangoldtCumulativeDivergence
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ModEq
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.MellinAdjacent
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Adjacent uncorrected band residuals at a common modulus

Source: the user's question about combining the recommended write-ups.
Use the block difference from MellinAdjacent and the signed comparison
from PrimorialParseval. Empirical means are recomputed on each block.
See PrimorialAdjacent.md for the remaining one-sided question.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.PrimorialProjection.Adjacent
open TwinPowerTransfer TwinPrimorialResidual CalibratedTwins
open RiemannResearch.NumberTheory.GRHProgressions

variable (X q : ℕ) [NeZero q]

def observed : ℝ := X * residual X q (band X) (fun n => band X (n + 2))

def jump : ℝ := observed (X + 1) q - observed X q

def projected : ℝ := pair (block X) (P X q left) (P X q right)

def diagonal (n : ℕ) : ℝ := Λ n * Λ (n + 2)

/-- The left mean is from the new block, the right mean from the old block. -/
def term (n : ℕ) : ℝ :=
  (left n - P (X + 1) q left n) * (right n - P X q right n)

private theorem cross_zero (f g : ℕ → ℝ) (Y : ℕ) :
    (∑ n ∈ block X, (f n - P X q f n) * P Y q g n) = 0 := by
  rw [← total X q]
  refine sum_eq_zero fun a _ => ?_
  calc
    _ = ∑ n ∈ fiber X q a, (f n - P X q f n) * classMean Y q g a := by
      refine sum_congr rfl fun n hn => ?_
      rw [show P Y q g n = classMean Y q g a by rw [P, (mem_filter.mp hn).2]]
    _ = 0 := by rw [← sum_mul, sum_sub_distrib, sum_P, sub_self, zero_mul]

private theorem old_block :
    (∑ n ∈ block X, term X q n) = raw X - projected X q := by
  have h := cross_zero X q right left (X + 1)
  have g := cross_zero X q left right X
  simp only [sub_mul, sum_sub_distrib] at h g
  simp only [term, raw, projected, pair, sub_mul, mul_sub, sum_sub_distrib]
  change _ = (∑ n ∈ block X, left n * right n) - _
  simp only [mul_comm] at h g ⊢
  linarith only [h,g]

private theorem new_block :
    (∑ n ∈ block (X + 1), term X q n) = raw (X + 1) - projected (X + 1) q := by
  have h := cross_zero (X + 1) q right left (X + 1)
  have g := cross_zero (X + 1) q left right X
  simp only [sub_mul, sum_sub_distrib] at h g
  simp only [term, raw, projected, pair, sub_mul, mul_sub, sum_sub_distrib]
  change _ = (∑ n ∈ block (X + 1), left n * right n) - _
  simp only [mul_comm] at h g ⊢
  linarith only [h,g]

def deviation : ℝ := observed X q - (raw X - projected X q)

/-- All interior terms cancel despite the change of the projection. -/
theorem jump_exact :
    jump X q = term X q (2 * X + 1) + term X q (2 * X + 2) - term X q (X + 1) +
      deviation (X + 1) q - deviation X q := by
  have h := MellinTwinResidual.block_delta X (term X q)
  change (∑ n ∈ block (X + 1), term X q n) - (∑ n ∈ block X, term X q n) = _ at h
  rw [new_block, old_block] at h
  unfold jump deviation
  linarith only [h]

/-- The unnormalized error is uniformly bounded, including for q > X. -/
theorem row_mass (hx : 2 ≤ X) {h : ℕ} (hh : h ≤ 2) :
    ∑ n ∈ block X, Λ (n + h) ≤ 24 * (X:ℝ) := by
  have hd : (block X).image (fun n => n + h) ⊆ Icc 0 (3 * X) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  calc
    _ = ∑ k ∈ (block X).image (fun n => n + h), Λ k := by
      rw [sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e)]
    _ ≤ ∑ k ∈ Icc 0 (3 * X), Λ k :=
      sum_le_sum_of_subset_of_nonneg hd fun _ _ _ => vonMangoldt_nonneg
    _ = Chebyshev.psi ((3 * X : ℕ) : ℝ) := by rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    _ ≤ _ := by
      have hz := Chebyshev.psi_le_const_mul_self (x := ((3 * X : ℕ) : ℝ)) (by positivity)
      push_cast at hz ⊢
      nlinarith only [hz, mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (Nat.cast_nonneg X : (0:ℝ) ≤ X),
        Nat.cast_nonneg X (α := ℝ)]

theorem bounded_deviation :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y m : ℕ) [NeZero m], 16 ≤ Y → |deviation Y m| ≤ K := by
  obtain ⟨C,hc,hb⟩ := band_error
  refine ⟨2 * C * (48 + C), by positivity, ?_⟩
  intro Y m inst hy
  have hy' : (16:ℝ) ≤ Y := by exact_mod_cast hy
  have hy0 : (0:ℝ) < Y := by linarith
  have hr := corrected_error Y m (by positivity : 0 ≤ C / (Y:ℝ)) (hb Y hy)
  have he : deviation Y m = Y * (corrected Y m (band Y) - W Y) := by
    unfold deviation observed corrected W leakage projected
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hy0]
  refine (mul_le_mul_of_nonneg_left hr hy0.le).trans ?_
  have h0 : ∑ n ∈ block Y, left n ≤ 24 * (Y:ℝ) := row_mass Y (by omega) (h := 0) (by decide)
  have h2 : ∑ n ∈ block Y, right n ≤ 24 * (Y:ℝ) := row_mass Y (by omega) (h := 2) le_rfl
  have hm : (∑ n ∈ block Y, left n) + (∑ n ∈ block Y, right n) + Y * (C/Y) ≤
      Y * (48 + C) := by
    rw [show (Y:ℝ) * (C/Y) = C by field_simp]
    nlinarith only [h0,h2,hc,hy']
  unfold rowCost
  calc
    _ ≤ (Y:ℝ) * (2 * (C/Y * (Y * (48 + C)) / Y)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hy0.le)
          (by norm_num)) hy0.le
    _ = _ := by field_simp

def SmallMeans (d : ℝ) : Prop := ∀ n : ℕ,
  (0 ≤ P (X + 1) q left n ∧ P (X + 1) q left n ≤ d) ∧
  (0 ≤ P X q right n ∧ P X q right n ≤ d)

private theorem crude_mean (hq : 2 * q ≤ X) {h : ℕ} (hh : h ≤ 2) (n : ℕ) :
    0 ≤ P X q (fun k => Λ (k + h)) n ∧
    P X q (fun k => Λ (k + h)) n ≤ 48 * (q:ℝ) := by
  have hq0 := NeZero.pos q
  have hr : (0:ℝ) < q := by exact_mod_cast hq0
  have hx : (2:ℝ) * q ≤ X := by exact_mod_cast hq
  have hn : (X:ℝ)/q ≤ ((fiber X q n).card:ℝ) + 1 := by
    linarith [(abs_le.mp (size_error X q n)).1]
  have hl : (X:ℝ) ≤ 2 * q * ((fiber X q n).card:ℝ) := by
    linarith [(div_le_iff₀ hr).mp hn]
  have hp : (0:ℝ) < (fiber X q n).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : (0:ℝ) < X) hl) (by positivity)
  unfold P classMean
  refine ⟨div_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ ∑ k ∈ block X, Λ (k + h) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
    _ ≤ 24 * (X:ℝ) := row_mass X (by omega) hh
    _ ≤ _ := by linarith only [hl]

theorem crude_small (hq : 2 * q ≤ X) : SmallMeans X q (48 * (q:ℝ)) :=
  fun n => ⟨crude_mean (X + 1) q (by omega) (h := 0) (by decide) n, crude_mean X q hq le_rfl n⟩

private theorem mangoldt_cap {n : ℕ} (hx : 2 ≤ X) (hn : 1 < n) (hu : n ≤ 2 * X + 4) :
    Λ n ≤ Real.log X + 4 := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hn' : 0 < n := by omega
  have h := Real.log_le_log (by positivity : (0:ℝ) < n)
    (by exact_mod_cast (show n ≤ X * 4 by omega) : (n:ℝ) ≤ X * 4)
  rw [Real.log_mul hx'.ne' (by norm_num)] at h
  apply vonMangoldt_le_log.trans
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

private theorem composite_cap {n : ℕ} (hx : 2 ≤ X) (hn : 1 < n)
    (hu : n ≤ 2 * X + 4) (hc : ¬ n.Prime) : 2 * Λ n ≤ Real.log X + 4 := by
  have hcap : Real.log n ≤ Real.log X + 4 := by
    have hx' : 0 < X := by omega
    have hn' : 0 < n := by omega
    have h := Real.log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (show n ≤ X * 4 by omega) : (n:ℝ) ≤ X * 4)
    rw [Real.log_mul (by positivity) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  refine le_trans ?_ hcap
  by_cases hpp : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (proper_iff n).mp ⟨hpp,hc⟩
    rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp,
      Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  · rw [vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    exact Real.log_nonneg (by exact_mod_cast hn.le)

private theorem small_divisor {n : ℕ} (hn : 1 < n) (hd : 2 ∣ n ∨ 3 ∣ n) :
    Λ n ≤ 3 := by
  have hm : n.minFac ≤ 3 := by
    rcases hd with h|h
    · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h).trans (by decide)
    · exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h
  rw [vonMangoldt_apply]
  split
  · have h := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < n.minFac by exact_mod_cast (Nat.minFac_prime hn.ne').pos)
    linarith [show (n.minFac:ℝ) ≤ 3 by exact_mod_cast hm]
  · norm_num

def allowance (d : ℝ) := 2 * d * (Real.log X + 4) + d^2

private theorem term_error {d : ℝ} (hx : 2 ≤ X) (hd : 0 ≤ d) (hm : SmallMeans X q d)
    {n : ℕ} (hn : X < n) (hu : n ≤ 2 * X + 2) :
    |term X q n - diagonal n| ≤ allowance X d := by
  have ha : left n ≤ Real.log X + 4 := mangoldt_cap X hx (by omega) (by omega)
  have hb : right n ≤ Real.log X + 4 := mangoldt_cap X hx (by omega) (by omega)
  have ha0 : 0 ≤ left n := vonMangoldt_nonneg
  have hb0 : 0 ≤ right n := vonMangoldt_nonneg
  obtain ⟨⟨hs,hs'⟩,ht,ht'⟩ := hm n
  change |(left n - P (X + 1) q left n) * (right n - P X q right n) - left n * right n| ≤ _
  unfold allowance
  have hh := mul_le_mul hs' ht' ht hd
  have h1 := mul_le_mul hs' hb hb0 hd
  have h2 := mul_le_mul ht' ha ha0 hd
  rw [abs_le]
  constructor <;> nlinarith only [hh,h1,h2,mul_nonneg hs ht,
    mul_nonneg hs hb0,mul_nonneg ht ha0, sq_nonneg d, mul_nonneg hd (ha0.trans ha)]

def budget (K d : ℝ) := 3 * allowance X d + 6 * (Real.log X + 4) + 2 * K

/-- A signed comparison with a single Mangoldt product at the new odd site. -/
theorem jump_bound {K d : ℝ} (hx : 2 ≤ X) (hr : X % 3 = 2)
    (hd : 0 ≤ d) (hm : SmallMeans X q d)
    (h0 : |deviation X q| ≤ K) (h1 : |deviation (X + 1) q| ≤ K) :
    |jump X q - diagonal (2 * X + 1)| ≤ budget X K d := by
  have aux (n : ℕ) (hn : X < n) (hu : n ≤ 2 * X + 2) (hp : 2 ∣ n ∨ 3 ∣ n) :
      |diagonal n| ≤ 3 * (Real.log X + 4) := by
    unfold diagonal
    rw [abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
    exact mul_le_mul (small_divisor (by omega : 1 < n) hp)
      (mangoldt_cap X hx (by omega) (by omega)) vonMangoldt_nonneg (by norm_num)
  have ha := term_error X q hx hd hm (n := 2 * X + 1) (by omega) (by omega)
  have hb := term_error X q hx hd hm (n := 2 * X + 2) (by omega) le_rfl
  have hc := term_error X q hx hd hm (n := X + 1) (by omega) (by omega)
  have he := aux (2 * X + 2) (by omega) le_rfl (Or.inl (by omega))
  have hf := aux (X + 1) (by omega) (by omega) (Or.inr (by omega))
  rw [jump_exact, budget]
  rw [abs_le] at ha hb hc he hf h0 h1 ⊢
  constructor <;> linarith only [ha,hb,hc,he,hf,h0,h1]

/-- The raw observable has a fixed gap on the logarithmic scale. -/
theorem jump_test {K d : ℝ} (hx : 2 ≤ X) (hr : X % 3 = 2) (hl : 100 ≤ Real.log X)
    (hd : 0 ≤ d) (hm : SmallMeans X q d)
    (h0 : |deviation X q| ≤ K) (h1 : |deviation (X + 1) q| ≤ K)
    (hs : budget X K d ≤ Real.log X ^ 2 / 8) :
    3 / 4 * Real.log X ^ 2 < jump X q ↔ (2 * X + 1).Prime ∧ (2 * X + 3).Prime := by
  have ht := abs_le.mp ((jump_bound X q hx hr hd hm h0 h1).trans hs)
  rw [diagonal, show 2 * X + 1 + 2 = 2 * X + 3 by omega] at ht
  have hpos : 0 < Real.log X := by linarith
  constructor
  · intro hj
    have huge : 5 / 8 * Real.log X ^ 2 < Λ (2 * X + 1) * Λ (2 * X + 3) := by linarith only [ht,hj]
    have ha := mangoldt_cap X hx (n := 2 * X + 1) (by omega) (by omega)
    have hb := mangoldt_cap X hx (n := 2 * X + 3) (by omega) (by omega)
    have hsep : (Real.log X + 4)^2 ≤ 5 / 4 * Real.log X ^ 2 := by
      nlinarith only [hl, sq_nonneg (Real.log X - 100)]
    constructor
    · by_contra h
      have h' := composite_cap X hx (by omega) (by omega) h
      nlinarith only [huge,hsep,mul_le_mul h' hb vonMangoldt_nonneg (by linarith)]
    · by_contra h
      have h' := composite_cap X hx (by omega) (by omega) h
      nlinarith only [huge,hsep,mul_le_mul h' ha vonMangoldt_nonneg (by linarith)]
  · rintro ⟨hp,htwin⟩
    rw [vonMangoldt_apply_prime hp, vonMangoldt_apply_prime htwin] at ht
    have hx0 : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog (n : ℕ) (hn : X ≤ n) : Real.log X ≤ Real.log n :=
      Real.log_le_log hx0 (by exact_mod_cast hn)
    have hm' := mul_le_mul (hlog (2 * X + 1) (by omega)) (hlog (2 * X + 3) (by omega))
      hpos.le (hpos.le.trans (hlog (2 * X + 1) (by omega)))
    nlinarith only [ht,hm',sq_pos_of_pos hpos]

private theorem small_budget {K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hl : 1000 * (K + 1) ≤ Real.log X) (hs : 1000 * d ≤ Real.log X) :
    budget X K d ≤ Real.log X ^ 2 / 8 := by
  have h1 : 1000 ≤ Real.log X := by linarith
  have h2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.log X + 4 by linarith)
  have h3 := mul_self_le_mul_self (by positivity : 0 ≤ 1000 * d) hs
  unfold budget allowance
  nlinarith only [h1,h2,h3,hl,sq_nonneg (Real.log X - 1000)]

theorem eventual_test :
    ∀ᶠ t : ℕ in atTop, t % 3 = 2 → ∀ (m : ℕ) [NeZero m], ∀ d : ℝ,
      0 ≤ d → 1000 * d ≤ Real.log t → SmallMeans t m d →
      (3 / 4 * Real.log t ^ 2 < jump t m ↔ (2 * t + 1).Prime ∧ (2 * t + 3).Prime) := by
  obtain ⟨K,hK,hb⟩ := bounded_deviation
  have hg : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hg.eventually (eventually_ge_atTop (1000 * (K + 1)))]
    with t ht hl
  change 1000 * (K + 1) ≤ Real.log t at hl
  intro hr m inst d hd hs hm
  exact jump_test t m (by omega) hr (by linarith) hd hm (hb t m ht)
    (hb (t + 1) m (by omega)) (small_budget t hK hd hl hs)

def Admissible (Q : ℕ → ℕ) [∀ t, NeZero (Q t)] : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ d : ℝ, 0 ≤ d ∧ 1000 * d ≤ Real.log t ∧ SmallMeans t (Q t) d

def Crosses (Q : ℕ → ℕ) [∀ t, NeZero (Q t)] : Prop :=
  ∃ᶠ t : ℕ in atTop, t % 3 = 2 ∧ 3 / 4 * Real.log t ^ 2 < jump t (Q t)

theorem twins_iff_jump (Q : ℕ → ℕ) [∀ t, NeZero (Q t)] (hQ : Admissible Q) :
    Twins ↔ Crosses Q := by
  let m : ℕ → ℕ := fun _ => 0
  rw [MellinTwinResidual.adjacent_iff m (Eventually.of_forall (fun t => Nat.zero_le t))]
  have same : ∀ᶠ t : ℕ in atTop, t % 3 = 2 →
      (1 / 2 < MellinTwinResidual.difference m t 3 (1 / 4) ↔
       3 / 4 * Real.log t ^ 2 < jump t (Q t)) := by
    filter_upwards [hQ, eventual_test, eventually_ge_atTop 3] with t ht he hs
    obtain ⟨d,hd,hd',hm⟩ := ht
    intro hr
    rw [he hr (Q t) d hd hd' hm]
    exact MellinTwinResidual.moving_test m le_rfl hs hr (Nat.zero_le _) (Nat.zero_le _)
      (by norm_num : (0:ℝ) ≤ 1 / 4) le_rfl (by norm_num)
  unfold Crosses
  constructor
  · intro h
    exact (h.and_eventually same).mono fun _ ht => ⟨ht.1.1,(ht.2 ht.1.1).mp ht.1.2⟩
  · intro h
    exact (h.and_eventually same).mono fun _ ht => ⟨ht.1.1,(ht.2 ht.1.1).mpr ht.1.2⟩

/-- This links two independent modulus schedules. Only the adjacent one
needs the small-mean bound. -/
theorem corrected_iff_jump (Q V : ℕ → ℕ) [∀ t, NeZero (Q t)] [∀ t, NeZero (V t)]
    (hQ : Admissible Q) :
    (∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔ Crosses Q :=
  (twins_iff_band V).symm.trans (twins_iff_jump Q hQ)

theorem fixed_admissible : Admissible (fun _ => q) := by
  have hg : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 * q),
    hg.eventually (eventually_ge_atTop (1000 * (48 * (q:ℝ))))] with t ht hl
  exact ⟨48 * (q:ℝ), by positivity, hl, crude_small t q ht⟩

/-- Unlike the pointwise discrepancy of a model projection, we need
only an upper bound for the means themselves. -/
def cap (C : ℝ) : ℝ :=
  2 * ((q:ℝ) / q.totient) + 2 * q * progressionBudget C X q / X

private theorem mean_cap {f : ℕ → ℝ} {s : ZMod q} {C : ℝ} (hc : 0 < C)
    (hq : 2 * q ≤ X) (hf : ∀ n, 0 ≤ f n)
    (hb : AP X q f s (progressionBudget C X q)) (n : ℕ) :
    0 ≤ P X q f n ∧ P X q f n ≤ cap X q C := by
  have hq0 := NeZero.pos q
  have hr : (0:ℝ) < q := by exact_mod_cast hq0
  have hx : (2:ℝ) * q ≤ X := by exact_mod_cast hq
  have hx0 : (0:ℝ) < X := by linarith
  have hn : (X:ℝ)/q ≤ ((fiber X q n).card:ℝ) + 1 := by
    linarith [(abs_le.mp (size_error X q n)).1]
  have hl : (X:ℝ) ≤ 2 * q * ((fiber X q n).card:ℝ) := by
    linarith [(div_le_iff₀ hr).mp hn]
  have hp : (0:ℝ) < (fiber X q n).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le hx0 hl) (by positivity)
  have hb' := (abs_le.mp (hb n)).2
  have ha : profile q ((n : ZMod q) + s) ≤ (q:ℝ) / q.totient := by
    unfold profile
    split <;> first | exact le_rfl | positivity
  have hg : 0 ≤ progressionBudget C X q := by
    have hlog : 0 ≤ Real.log (3 * (X:ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
    unfold progressionBudget
    positivity
  have hcap : 0 ≤ cap X q C := by unfold cap; positivity
  unfold P classMean
  refine ⟨div_nonneg (sum_nonneg fun i _ => hf i) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ (X:ℝ) / q * ((q:ℝ) / q.totient) + progressionBudget C X q := by
      linarith only [hb', mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (X:ℝ) / q)]
    _ = cap X q C * ((X:ℝ)/(2 * q)) := by
      unfold cap
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
      (by linarith only [hl])) hcap

theorem admissible_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ → ℕ) [∀ t, NeZero (Q t)],
      (∀ᶠ t : ℕ in atTop, 2 * Q t ≤ t ∧
        1000 * max (cap t (Q t) C) (cap (t + 1) (Q t) C) ≤ Real.log t) → Admissible Q := by
  obtain ⟨C,hC,hb⟩ := both_AP_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro Q inst hs
  filter_upwards [hs, eventually_ge_atTop 2] with t ht hx
  have ha := mean_cap (t + 1) (Q t) hC (by omega)
    (fun n => show 0 ≤ left n from vonMangoldt_nonneg) (hb (t + 1) (Q t) (by omega)).1
  have hz := mean_cap t (Q t) hC ht.1
    (fun n => show 0 ≤ right n from vonMangoldt_nonneg) (hb t (Q t) hx).2
  exact ⟨_, (hz 0).1.trans ((hz 0).2.trans (le_max_left _ _)), ht.2,
    fun n => ⟨⟨(ha n).1,(ha n).2.trans (le_max_right _ _)⟩,
              ⟨(hz n).1,(hz n).2.trans (le_max_left _ _)⟩⟩⟩

/-- No test of primality occurs in this screen. -/
def NoPower (n : ℕ) := ∀ a k : ℕ, 2 ≤ k → a^k ≠ n

def Screen (t : ℕ) := t % 3 = 2 ∧ NoPower (2 * t + 1) ∧ NoPower (2 * t + 3)

theorem prime_passes {n : ℕ} (h : n.Prime) : NoPower n := by
  rintro a k hk rfl
  exact Nat.Prime.not_prime_pow hk h

private theorem screened_zero {n : ℕ} (hn : NoPower n) (h : ¬ n.Prime) : Λ n = 0 := by
  by_contra he
  obtain ⟨p,k,_,hk,heq⟩ := (proper_iff n).mp ⟨vonMangoldt_ne_zero_iff.mp he,h⟩
  exact hn p k hk heq

private theorem screened_miss (hs : Screen X)
    (hm : ¬ ((2 * X + 1).Prime ∧ (2 * X + 3).Prime)) :
    left (2 * X + 1) = 0 ∨ right (2 * X + 1) = 0 := by
  by_cases hp : (2 * X + 1).Prime
  · right
    rw [right, show 2 * X + 1 + 2 = 2 * X + 3 by omega]
    exact screened_zero hs.2.2 (fun h => hm ⟨hp,h⟩)
  · exact Or.inl (screened_zero hs.2.1 hp)

/-- Spectral estimate of the left mean. The point X + 1 lies outside
the new interval, so we evaluate at X + 2 in the same class modulo one. -/
def level : ℝ := P (X + 1) 1 (complement (band (X + 1))) (X + 2) * Real.log ((X + 3 : ℕ) : ℝ)

def excess : ℝ := jump X 1 - level X

private theorem log_bound : Real.log ((X + 3:ℕ):ℝ) ≤ 4 * ((X + 1:ℕ):ℝ) := by
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((X + 3:ℕ):ℝ) by positivity)
  push_cast at he ⊢
  linarith [Nat.cast_nonneg X (α := ℝ)]

def base : ℝ := P (X + 1) 1 left (X + 1)

theorem level_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 16 ≤ t →
      |level t - base t * Real.log ((t + 3:ℕ):ℝ)| ≤ C := by
  obtain ⟨C,hc,hb⟩ := band_error
  refine ⟨4 * C, by positivity, ?_⟩
  intro t ht
  have h : Close (t + 1) (complement (band (t + 1))) left (C/((t + 1:ℕ):ℝ)) := by
    intro n hn
    obtain ⟨ha,hd⟩ := mem_Ioc.mp hn
    unfold complement left
    rw [show 1 - band (t + 1) n - Λ n = -(band (t + 1) n - (1-Λ n)) by ring, abs_neg]
    exact hb _ (by omega) n ha (by omega)
  have he := contract (t + 1) 1 h (t + 2) (mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hz : base t = P (t + 1) 1 left (t + 2) := by
    unfold base P
    exact congrArg (classMean (t + 1) 1 left) (Subsingleton.elim _ _)
  have hl : 0 ≤ Real.log ((t + 3:ℕ):ℝ) := Real.log_nonneg (by
    exact_mod_cast (by omega : 1 ≤ t + 3))
  rw [level, hz, ← sub_mul, abs_mul, abs_of_nonneg hl]
  exact (mul_le_mul he (log_bound t) hl (by positivity)).trans (le_of_eq (by
    have hp : (0:ℝ) < ((t + 1:ℕ):ℝ) := by positivity
    rw [mul_comm 4, ← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_comm]))

private theorem means_one (hx : 2 ≤ X) : SmallMeans X 1 48 := by
  simpa only [Nat.cast_one, mul_one] using crude_small X 1 (by omega)

private theorem term_small (hx : 2 ≤ X) {n : ℕ} (ha : left n ≤ 48) (hb : right n ≤ 48) :
    |term X 1 n| ≤ 48^2 := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := means_one X hx n
  have h5 : 0 ≤ left n := vonMangoldt_nonneg
  have h6 : 0 ≤ right n := vonMangoldt_nonneg
  rw [term, abs_mul, sq]
  exact mul_le_mul (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _) (by norm_num)

private theorem even_small (hx : 2 ≤ X) : |term X 1 (2 * X + 2)| ≤ 48^2 := by
  apply term_small X hx
  · exact (small_divisor (by omega : 1 < 2 * X + 2) (Or.inl (by omega))).trans (by norm_num)
  · exact (small_divisor (by omega : 1 < 2 * X + 2 + 2) (Or.inl (by omega))).trans (by norm_num)

private theorem upper_odd (hx : 2 ≤ X) (hs : Screen X)
    (hm : ¬ ((2 * X + 1).Prime ∧ (2 * X + 3).Prime)) : term X 1 (2 * X + 1) ≤ 48^2 := by
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := means_one X hx (2 * X + 1)
  have ht := mul_le_mul ha' hb' hb (by norm_num : (0:ℝ) ≤ 48)
  have hu := mul_nonneg ha (show 0 ≤ right (2 * X + 1) from vonMangoldt_nonneg)
  have hv := mul_nonneg hb (show 0 ≤ left (2 * X + 1) from vonMangoldt_nonneg)
  unfold term
  rcases screened_miss X hs hm with h | h <;> rw [h] <;> nlinarith only [ht,hu,hv]

private theorem lower_lost (hx : 2 ≤ X) (hr : X % 3 = 2) :
    -(base X * Real.log ((X + 3:ℕ):ℝ)) - 144 ≤ term X 1 (X + 1) := by
  obtain ⟨⟨ha,_⟩,hb,hb'⟩ := means_one X hx (X + 1)
  have hl : left (X + 1) ≤ 3 := small_divisor (by omega) (Or.inr (by omega))
  have hr' : right (X + 1) ≤ Real.log ((X + 3:ℕ):ℝ) := vonMangoldt_le_log
  unfold term base
  nlinarith only [mul_le_mul hl hb' hb (by norm_num), mul_le_mul_of_nonneg_left hr' ha,
    mul_nonneg ha hb, mul_nonneg (show 0 ≤ left (X + 1) from vonMangoldt_nonneg)
      (show 0 ≤ right (X + 1) from vonMangoldt_nonneg)]

theorem miss_ceiling :
    ∃ H : ℝ, ∀ t : ℕ, 16 ≤ t → Screen t →
      ¬ ((2 * t + 1).Prime ∧ (2 * t + 3).Prime) → excess t ≤ H := by
  obtain ⟨C,_,hc⟩ := level_error
  obtain ⟨K,_,hk⟩ := bounded_deviation
  refine ⟨2 * 48^2 + 144 + C + 2 * K, ?_⟩
  intro t ht hs hm
  rw [excess,jump_exact]
  linarith only [upper_odd t (by omega) hs hm, (abs_le.mp (even_small t (by omega))).2,
    lower_lost t (by omega) hs.1, (abs_le.mp (hc t ht)).1,
    (abs_le.mp (hk t 1 ht)).1, (abs_le.mp (hk (t + 1) 1 (by omega))).2]

/-- Even a very slowly diverging positive excess would suffice. -/
theorem twins_iff_excess :
    Twins ↔ ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H < excess t := by
  constructor
  · intro h H
    have hf := (twins_iff_jump _ (fixed_admissible 1)).mp h
    obtain ⟨C,hc,he⟩ := level_error
    have hg : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hA := fixed_admissible 1
    unfold Admissible at hA
    unfold Crosses at hf
    apply (hf.and_eventually (hA.and (eventual_test.and
      ((eventually_ge_atTop 16).and (hg.eventually (eventually_ge_atTop
      (1000 + |H| + C))))))).mono
    rintro t ⟨⟨hr,hj⟩,⟨d,hd,hs,hm⟩,ht,hy,hl⟩
    change 1000 + |H| + C ≤ Real.log t at hl
    obtain ⟨hp,hp'⟩ := (ht hr 1 d hd hs hm).mp hj
    refine ⟨⟨hr,prime_passes hp,prime_passes hp'⟩,?_⟩
    have hcap : Real.log ((t + 3:ℕ):ℝ) ≤ Real.log t + 4 := by
      have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hh := Real.log_le_log (by positivity : (0:ℝ) < ((t + 3:ℕ):ℝ))
        (by exact_mod_cast (show t + 3 ≤ t * 4 by omega) : ((t + 3:ℕ):ℝ) ≤ t * 4)
      rw [Real.log_mul ht0.ne' (by norm_num)] at hh
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have ha : base t ≤ 48 := (means_one t (by omega) (t + 1)).1.2
    have hu := mul_le_mul ha hcap (Real.log_nonneg (by
      exact_mod_cast (by omega : 1 ≤ t + 3))) (by norm_num)
    unfold excess
    nlinarith only [hu,(abs_le.mp (he t hy)).2,hj,hl,hc,le_abs_self H,abs_nonneg H,
      sq_nonneg (Real.log t - 1000)]
  · intro h
    obtain ⟨H,hH⟩ := miss_ceiling
    intro N
    obtain ⟨t,⟨hs,hh⟩,ht⟩ := ((h H).and_eventually (eventually_ge_atTop (N + 16))).exists
    exact ⟨2 * t + 1,by omega, by
      rw [show 2 * t + 1 + 2 = 2 * t + 3 by omega]
      by_contra hm
      exact hh.not_ge (hH t (by omega) hs hm)⟩

open Zeta23 in
theorem reversible_iff_excess (rh : RiemannHypothesis) :
    Tendsto PrimeShift.Reversible.cumulative atTop atTop ↔
      ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H < excess t := by
  rw [PrimeShift.Reversible.divergence_iff rh, ← twins_iff_excess]
  rfl

/-! ### Screened misses approaching the ceiling -/

private theorem one_factor {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (he : ¬ p^2 ∣ n) : NoPower n := by
  rintro a k hk rfl
  have h := hp.dvd_of_dvd_pow hd
  apply he
  apply dvd_trans _ (pow_dvd_pow a hk)
  rw [sq, sq]
  exact mul_dvd_mul h h

private theorem two_factors {n : ℕ} (ha : 3 ∣ n) (hb : 5 ∣ n) : Λ n = 0 := by
  by_contra hn
  obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hn)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hu := (Nat.prime_dvd_prime_iff_eq h3 hr).mp (h3.dvd_of_dvd_pow ha)
  have hv := (Nat.prime_dvd_prime_iff_eq h5 hr).mp (h5.dvd_of_dvd_pow hb)
  omega

/-- At these indices neither incoming odd number is a prime power.
The departing companion is prime. -/
def Boundary (t : ℕ) : Prop :=
  Screen t ∧ ¬ (2 * t + 1).Prime ∧ ¬ (2 * t + 3).Prime ∧ left (t + 1) = 0 ∧ (t + 3).Prime

private theorem boundary_of_progression (j : ℕ) (hj : 0 < j)
    (hp : (24246030 * j + 17).Prime) : Boundary (24246030 * j + 14) := by
  let t := 24246030 * j + 14
  have h29 : Nat.Prime 29 := by decide
  have h31 : Nat.Prime 31 := by decide
  have ha : 29 ∣ 2 * t + 1 := by dsimp [t]; omega
  have hb : 31 ∣ 2 * t + 3 := by dsimp [t]; omega
  have hc : ¬ 29^2 ∣ 2 * t + 1 := by
    change ¬ 841 ∣ 2 * t + 1
    dsimp [t]
    omega
  have hd : ¬ 31^2 ∣ 2 * t + 3 := by
    change ¬ 961 ∣ 2 * t + 3
    dsimp [t]
    omega
  refine ⟨⟨by omega, one_factor h29 ha hc, one_factor h31 hb hd⟩,?_,?_,
    two_factors (by omega) (by omega),hp⟩
  · intro hh
    have := (Nat.prime_dvd_prime_iff_eq h29 hh).mp ha
    omega
  · intro hh
    have := (Nat.prime_dvd_prime_iff_eq h31 hh).mp hb
    omega

theorem boundary_frequent : ∃ᶠ t : ℕ in atTop, Boundary t := by
  rw [frequently_atTop]
  intro N
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 100)
    (by decide : (24246030:ℕ) ≠ 0) (by decide : Nat.Coprime 17 24246030)
  change p % 24246030 = 17 at he
  have h := Nat.mod_add_div p 24246030
  have heq : 24246030 * (p / 24246030) + 17 = p := by omega
  exact ⟨24246030 * (p / 24246030) + 14,by omega,
    boundary_of_progression _ (by omega) (heq.symm ▸ hpr)⟩

theorem boundary_error :
    ∃ H : ℝ, ∀ t : ℕ, 16 ≤ t → Boundary t → |excess t| ≤ H := by
  obtain ⟨C,_,hc⟩ := level_error
  obtain ⟨K,_,hk⟩ := bounded_deviation
  refine ⟨3 * 48^2 + C + 2 * K, ?_⟩
  rintro t ht ⟨hs,hn,hn',hl,hp⟩
  have ha : left (2 * t + 1) = 0 := screened_zero hs.2.1 hn
  have hb : right (2 * t + 1) = 0 := by
    rw [right, show 2 * t + 1 + 2 = 2 * t + 3 by omega]
    exact screened_zero hs.2.2 hn'
  have ho := term_small t (by omega) (n := 2 * t + 1) (by rw [ha]; norm_num) (by rw [hb]; norm_num)
  have hr : right (t + 1) = Real.log ((t + 3:ℕ):ℝ) := vonMangoldt_apply_prime hp
  have hid : term t 1 (t + 1) = -(base t * Real.log ((t + 3:ℕ):ℝ)) +
      base t * P t 1 right (t + 1) := by
    rw [term, hl, hr, base]
    ring
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := means_one t (by omega) (t + 1)
  have hu : base t * P t 1 right (t + 1) ≤ 48 * 48 := mul_le_mul h2 h4 h3 (by norm_num)
  have hv : 0 ≤ base t * P t 1 right (t + 1) := mul_nonneg h1 h3
  rw [excess,jump_exact,hid,abs_le]
  constructor <;> linarith only [abs_le.mp ho,abs_le.mp (even_small t (by omega)),
    hu,hv,abs_le.mp (hc t ht),abs_le.mp (hk t 1 ht),abs_le.mp (hk (t + 1) 1 (by omega))]

private theorem base_eq (t : ℕ) :
    base t = 2 * (Chebyshev.psi ((2 * (t + 1):ℕ):ℝ) / ((2 * (t + 1):ℕ):ℝ)) -
      Chebyshev.psi ((t + 1:ℕ):ℝ) / ((t + 1:ℕ):ℝ) := by
  let Y := t + 1
  have hf : fiber Y 1 Y = block Y := by
    apply filter_true_of_mem
    intro n _
    exact Subsingleton.elim _ _
  have hi : Ioc 0 Y ⊆ Ioc 0 (2 * Y) := by
    intro n hn
    simp only [mem_Ioc] at hn ⊢
    omega
  have he : Ioc 0 (2 * Y) \ Ioc 0 Y = block Y := by
    apply Finset.ext
    intro n
    rw [Finset.mem_sdiff, block, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
    omega
  have hs : ∑ n ∈ block Y, left n = Chebyshev.psi ((2 * Y:ℕ):ℝ) - Chebyshev.psi Y := by
    rw [Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast,
      ← sum_sdiff_eq_sub hi,he]
    rfl
  change classMean Y 1 left Y = 2 * (Chebyshev.psi ((2 * Y:ℕ):ℝ) / ((2 * Y:ℕ):ℝ)) -
    Chebyshev.psi Y / Y
  rw [classMean,hf,card_block,hs]
  have hy : (0:ℝ) < Y := by dsimp [Y]; positivity
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  <;> ring

theorem base_limit : Tendsto base atTop (𝓝 1) := by
  have ha : Tendsto (fun t : ℕ => ((t + 1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hb : Tendsto (fun t : ℕ => ((2 * (t + 1):ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (show ∀ n : ℕ, id n ≤ 2 * (n + 1) by intro n; simp only [id]; omega) tendsto_id)
  have h := MangoldtCumulativeDivergence.psi_ratio_tendsto
  have hlim := ((h.comp hb).const_mul 2).sub (h.comp ha)
  rw [show (2:ℝ) * 1-1 = 1 by norm_num] at hlim
  exact hlim.congr' (Eventually.of_forall fun t => (base_eq t).symm)

theorem level_offset :
    ∃ C : ℝ, ∀ t : ℕ, 16 ≤ t → |level t - base t * Real.log t| ≤ C := by
  obtain ⟨C,_,hc⟩ := level_error
  refine ⟨C + 192,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ : 0 ≤ base t ∧ base t ≤ 48 := (means_one t (by omega) (t + 1)).1
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < ((t + 3:ℕ):ℝ))
    (by exact_mod_cast (show t + 3 ≤ t * 4 by omega) : ((t + 3:ℕ):ℝ) ≤ t * 4)
  rw [Real.log_mul ht0.ne' (by norm_num)] at hh
  have hu : Real.log ((t + 3:ℕ):ℝ) - Real.log t ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hl : Real.log t ≤ Real.log ((t + 3:ℕ):ℝ) :=
    Real.log_le_log ht0 (by exact_mod_cast (by omega : t ≤ t + 3))
  rw [abs_le]
  constructor <;> nlinarith only [abs_le.mp (hc t ht),hb,
    mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left hu ha]

private theorem log_grows : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- No coefficient below one can be a reliable test on screened indices. -/
theorem false_crossings {c : ℝ} (hc : c < 1) :
    ∃ᶠ t : ℕ in atTop, Boundary t ∧ c * Real.log t < jump t 1 := by
  obtain ⟨C,hC⟩ := level_offset
  obtain ⟨H,hH⟩ := boundary_error
  let d := (1-c)/2
  have hd : 0 < d := by unfold d; linarith
  have hb : ∀ᶠ t : ℕ in atTop, c + d < base t :=
    base_limit.eventually (eventually_gt_nhds (by unfold d; linarith))
  apply (boundary_frequent.and_eventually (hb.and ((eventually_ge_atTop 16).and
    (log_grows.eventually (eventually_gt_atTop ((C + H)/d)))))).mono
  rintro t ⟨ht,hb',hy,hl⟩
  have hp : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hu := (abs_le.mp (hH t hy ht)).1
  unfold excess at hu
  exact ⟨ht, by nlinarith only [hu,(abs_le.mp (hC t hy)).1,
    mul_le_mul_of_nonneg_right hb'.le hp,(div_lt_iff₀ hd).mp hl]⟩

theorem miss_upper {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t : ℕ in atTop, Screen t → ¬ ((2 * t + 1).Prime ∧ (2 * t + 3).Prime) →
      jump t 1 < c * Real.log t := by
  obtain ⟨C,hC⟩ := level_offset
  obtain ⟨H,hH⟩ := miss_ceiling
  let d := (c-1)/2
  have hd : 0 < d := by unfold d; linarith
  have hb : ∀ᶠ t : ℕ in atTop, base t < c-d :=
    base_limit.eventually (eventually_lt_nhds (by unfold d; linarith))
  filter_upwards [hb,eventually_ge_atTop 16,
    log_grows.eventually (eventually_gt_atTop ((C + H)/d))] with t hb' hy hl
  intro hs hm
  have hp : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hu := hH t hy hs hm
  unfold excess at hu
  nlinarith only [hu,(abs_le.mp (hC t hy)).2,
    mul_le_mul_of_nonneg_right hb'.le hp,(div_lt_iff₀ hd).mp hl]

private theorem large_jumps (h : Twins) (c : ℝ) :
    ∃ᶠ t : ℕ in atTop, Screen t ∧ c * Real.log t < jump t 1 := by
  have hf := (twins_iff_jump _ (fixed_admissible 1)).mp h
  have hA := fixed_admissible 1
  unfold Admissible at hA
  unfold Crosses at hf
  apply (hf.and_eventually (hA.and (eventual_test.and
    (log_grows.eventually (eventually_gt_atTop (2 * |c| + 1)))))).mono
  rintro t ⟨⟨hr,hj⟩,⟨d,hd,hs,hm⟩,ht,hl⟩
  change 2 * |c| + 1 < Real.log t at hl
  obtain ⟨hp,hp'⟩ := (ht hr 1 d hd hs hm).mp hj
  refine ⟨⟨hr,prime_passes hp,prime_passes hp'⟩,?_⟩
  have hv : 0 < Real.log t := by linarith [abs_nonneg c]
  have hu : c < 3 / 4 * Real.log t := by linarith [le_abs_self c,abs_nonneg c]
  nlinarith only [hj,mul_lt_mul_of_pos_right hu hv]

theorem twins_iff_log {c : ℝ} (hc : 1 < c) :
    Twins ↔ ∃ᶠ t : ℕ in atTop, Screen t ∧ c * Real.log t < jump t 1 := by
  refine ⟨fun h => large_jumps h c,?_⟩
  intro h N
  obtain ⟨t,⟨hs,hh⟩,ht,hu⟩ := (h.and_eventually ((eventually_ge_atTop N).and
    (miss_upper hc))).exists
  exact ⟨2 * t + 1,by omega, by
    rw [show 2 * t + 1 + 2 = 2 * t + 3 by omega]
    by_contra hm
    exact hh.not_ge (hu hs hm).le⟩

theorem corrected_iff_log (V : ℕ → ℕ) [∀ t, NeZero (V t)] {c : ℝ} (hc : 1 < c) :
    (∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔
      ∃ᶠ t : ℕ in atTop, Screen t ∧ c * Real.log t < jump t 1 :=
  (twins_iff_band V).symm.trans (twins_iff_log hc)

theorem twins_iff_unsigned :
    Twins ↔ ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H * Real.log t < |jump t 1| := by
  refine ⟨fun h H => (large_jumps h H).mono fun t ht =>
    ⟨ht.1,ht.2.trans_le (le_abs_self _)⟩,?_⟩
  intro h N
  obtain ⟨K,hK,hk⟩ := bounded_deviation
  obtain ⟨t,⟨hs,hh⟩,ht,hl⟩ := ((h (10000 + 2 * K)).and_eventually
    ((eventually_ge_atTop (N + 16)).and (log_grows.eventually (eventually_ge_atTop 1)))).exists
  refine ⟨2 * t + 1,by omega,?_⟩
  rw [show 2 * t + 1 + 2 = 2 * t + 3 by omega]
  by_contra hm
  have hz : diagonal (2 * t + 1) = 0 := by
    change left (2 * t + 1) * right (2 * t + 1) = 0
    exact mul_eq_zero.mpr (screened_miss t hs hm)
  have he := jump_bound t 1 (by omega) hs.1 (by norm_num) (means_one t (by omega))
    (hk t 1 (by omega)) (hk (t + 1) 1 (by omega))
  rw [hz,sub_zero,budget,allowance] at he
  change 1 ≤ Real.log t at hl
  nlinarith only [hh,he,hl,mul_le_mul_of_nonneg_left hl hK]

/-! ### Removing the logarithmic correction by a nonunit projection -/

private theorem means_three (hx : 6 ≤ X) : SmallMeans X 3 144 := by
  have h := crude_small X 3 (by omega)
  norm_num at h
  exact h

private theorem log_square {z : ℝ} (hz : 1 ≤ z) : Real.log z ^ 2 ≤ 4 * z := by
  have hz0 : 0 < z := by linarith
  have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hz0)
  have hl : Real.log z = (↑(2:ℕ) : ℝ) * Real.log (Real.sqrt z) := by
    rw [← Real.log_pow,Real.sq_sqrt hz0.le]
  have hu : Real.log z ≤ 2 * Real.sqrt z := by
    norm_num at hl
    linarith
  nlinarith only [Real.sq_sqrt hz0.le,mul_self_le_mul_self (Real.log_nonneg hz) hu]

/-- For the departing row, the new mean samples a nonunit class.
Even multiplication by the full companion weight costs only a constant. -/
theorem departing_nonunit (hx : 6 ≤ X) (hr : X % 3 = 2) :
    P (X + 1) 3 left (X + 1) * right (X + 1) ≤ 48 := by
  let Y := X + 1
  let a : ZMod 3 := Y
  have hz : a = 0 := by
    apply (ZMod.natCast_eq_zero_iff Y 3).mpr
    dsimp [Y]
    omega
  have hn : ¬ IsUnit (a + (↑(0:ℕ) : ZMod 3)) := by simp [hz]
  have hs : (∑ n ∈ fiber Y 3 a, left n) ≤ Real.log (2 * (Y:ℝ)) := by
    simpa only [Nat.add_zero, Nat.cast_zero, add_zero, left] using
      (abs_le.mp (nonunit_shift_bound Y 0 a hn)).2
  have hc := (abs_le.mp (size_error Y 3 a)).1
  have hy : (7:ℝ) ≤ Y := by exact_mod_cast (show 7 ≤ Y by dsimp [Y]; omega)
  norm_num at hc
  have hm : (Y:ℝ) ≤ 6 * ((fiber Y 3 a).card:ℝ) := by linarith
  have hp : (0:ℝ) < (fiber Y 3 a).card := by linarith
  have hu : right Y ≤ Real.log (2 * (Y:ℝ)) := by
    refine vonMangoldt_le_log.trans (Real.log_le_log (by positivity) ?_)
    exact_mod_cast (show Y + 2 ≤ 2 * Y by dsimp [Y]; omega)
  have hl : 1 ≤ 2 * (Y:ℝ) := by linarith
  change ((∑ n ∈ fiber Y 3 a, left n) / ((fiber Y 3 a).card:ℝ)) * right Y ≤ 48
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  have hu' := mul_le_mul hs hu (show 0 ≤ right Y from vonMangoldt_nonneg) (Real.log_nonneg hl)
  nlinarith only [hu',log_square hl,hm]

theorem three_miss_ceiling :
    ∃ H : ℝ, ∀ t : ℕ, 16 ≤ t → Screen t →
      ¬ ((2 * t + 1).Prime ∧ (2 * t + 3).Prime) → jump t 3 ≤ H := by
  obtain ⟨K,_,hk⟩ := bounded_deviation
  refine ⟨2 * 144^2 + 480 + 2 * K,?_⟩
  intro t ht hs hm
  have ho : term t 3 (2 * t + 1) ≤ 144^2 := by
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := means_three t (by omega) (2 * t + 1)
    have hv := mul_le_mul ha' hb' hb (by norm_num : (0:ℝ) ≤ 144)
    have hu := mul_nonneg ha (show 0 ≤ right (2 * t + 1) from vonMangoldt_nonneg)
    have hw := mul_nonneg hb (show 0 ≤ left (2 * t + 1) from vonMangoldt_nonneg)
    unfold term
    rcases screened_miss t hs hm with h | h <;> rw [h] <;> nlinarith only [hv,hu,hw]
  have he : |term t 3 (2 * t + 2)| ≤ 144^2 := by
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := means_three t (by omega) (2 * t + 2)
    have h1 : 0 ≤ left (2 * t + 2) := vonMangoldt_nonneg
    have h2 : 0 ≤ right (2 * t + 2) := vonMangoldt_nonneg
    have h3 : left (2 * t + 2) ≤ 3 := small_divisor (by omega) (Or.inl (by omega))
    have h4 : right (2 * t + 2) ≤ 3 := small_divisor (by omega) (Or.inl (by omega))
    rw [term, abs_mul, sq]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith))
      (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _) (by norm_num)
  have hd : -480 ≤ term t 3 (t + 1) := by
    obtain ⟨⟨ha,_⟩,hb,hb'⟩ := means_three t (by omega) (t + 1)
    have hr := hs.1
    have hl : left (t + 1) ≤ 3 := small_divisor (by omega) (Or.inr (by omega))
    unfold term
    nlinarith only [mul_le_mul hl hb' hb (by norm_num), departing_nonunit t (by omega) hr,
      mul_nonneg ha hb, mul_nonneg (show 0 ≤ left (t + 1) from vonMangoldt_nonneg)
        (show 0 ≤ right (t + 1) from vonMangoldt_nonneg)]
  rw [jump_exact]
  linarith only [ho,(abs_le.mp he).2,hd,(abs_le.mp (hk t 3 ht)).1,
    (abs_le.mp (hk (t + 1) 3 (by omega))).2]

/-- The raw jump alone suffices at modulus three. -/
theorem twins_iff_three :
    Twins ↔ ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H < jump t 3 := by
  constructor
  · intro h H
    have hf := (twins_iff_jump _ (fixed_admissible 3)).mp h
    have hA := fixed_admissible 3
    unfold Admissible at hA
    unfold Crosses at hf
    apply (hf.and_eventually (hA.and (eventual_test.and
      (log_grows.eventually (eventually_ge_atTop (2 * |H| + 2)))))).mono
    rintro t ⟨⟨hr,hj⟩,⟨d,hd,hs,hm⟩,ht,hl⟩
    change 2 * |H| + 2 ≤ Real.log t at hl
    obtain ⟨hp,hp'⟩ := (ht hr 3 d hd hs hm).mp hj
    refine ⟨⟨hr,prime_passes hp,prime_passes hp'⟩,?_⟩
    nlinarith only [hl,hj,le_abs_self H,abs_nonneg H,sq_nonneg (Real.log t - 1)]
  · intro h N
    obtain ⟨H,hH⟩ := three_miss_ceiling
    obtain ⟨t,⟨hs,hh⟩,ht⟩ := ((h H).and_eventually (eventually_ge_atTop (N + 16))).exists
    exact ⟨2 * t + 1,by omega, by
      rw [show 2 * t + 1 + 2 = 2 * t + 3 by omega]
      by_contra hm
      exact hh.not_ge (hH t (by omega) hs hm)⟩

theorem corrected_iff_three (V : ℕ → ℕ) [∀ t, NeZero (V t)] :
    (∃ᶠ t : ℕ in atTop, onePair t / 2 < corrected t (V t) (band t)) ↔
      ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H < jump t 3 :=
  (twins_iff_band V).symm.trans twins_iff_three

open Zeta23 in
theorem reversible_iff_three (rh : RiemannHypothesis) :
    Tendsto PrimeShift.Reversible.cumulative atTop atTop ↔
      ∀ H : ℝ, ∃ᶠ t : ℕ in atTop, Screen t ∧ H < jump t 3 := by
  rw [PrimeShift.Reversible.divergence_iff rh, ← twins_iff_three]
  rfl

#print axioms departing_nonunit
#print axioms three_miss_ceiling
#print axioms corrected_iff_three
#print axioms reversible_iff_three
#print axioms false_crossings
#print axioms corrected_iff_log
#print axioms twins_iff_unsigned
#print axioms boundary_frequent
#print axioms boundary_error
#print axioms base_limit
#print axioms level_offset
#print axioms reversible_iff_excess
#print axioms twins_iff_excess
#print axioms jump_exact
#print axioms jump_bound
#print axioms corrected_iff_jump
#print axioms fixed_admissible
#print axioms admissible_of_GRH

end RiemannResearch.Analysis.PrimorialProjection.Adjacent
