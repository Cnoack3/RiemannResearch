import RiemannResearch.Analysis.ParetoMixedGridMoment
import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.PrimeGridMass
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A finite prime cutoff for Pareto moments

Source: the user-provided cofinal moment problem and section 11 of
PARETO_MIXED_SIMPLICITY.md. The estimates use absolute values only for the
omitted prime powers. Even for odd exponents the finite hypothesis uses
the signed readings. Its occurrence at unbounded heights remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.ParetoMixed
open PrimeMultiplicity

/-- Absolute coefficient budget for the divided differences at width a. -/
def coeffBudget : ℕ → ℝ → ℝ
  | 0, a => a
  | n+1, a => (width (n+1)^2 * coeffBudget n a + a^2 * coeffBudget n (width (n+1))) /
    (width (n+1)^2 - a^2)

theorem weight_budget (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (hb : a < width n)
    (u : ℝ) : |weight n a u| ≤ coeffBudget n a * Real.exp (-|u|) := by
  have hp : 0 < a := by linarith
  induction n generalizing a with
  | zero =>
    rw [weight, dd, coeffBudget, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg u)])
  | succ n ih =>
    let b := width (n+1)
    have h1 : 1 < b := (width_bounds _).1
    have h2 : b < width n := width_succ_lt n
    have hd : 0 < b^2 - a^2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
    have hu := ih ha (hb.trans h2) hp
    have hv := ih h1.le h2 (by linarith)
    change |(b^2 * weight n a u - a^2 * weight n b u) / (b^2 - a^2)| ≤
      (b^2 * coeffBudget n a + a^2 * coeffBudget n b) / (b^2 - a^2) * _
    rw [abs_div, abs_of_pos hd, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg b),
      mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

theorem budget_nonneg (n : ℕ) : 0 ≤ coeffBudget n 1 := by
  have h := (abs_nonneg _).trans (weight_budget n le_rfl (width_bounds n).1 0)
  simpa using h

def quarter (i : ℕ) := Real.exp (-(Real.log i)/4)

theorem quarter_pos (i : ℕ) : 0 < quarter i := Real.exp_pos _

theorem quarter_four {i : ℕ} (hi : 1 ≤ i) : quarter i ^ 4 * (i:ℝ) = 1 := by
  have h : (0:ℝ) < i := by exact_mod_cast (show 0 < i from hi)
  rw [quarter, ← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(-Real.log i/4) = -Real.log i by
    push_cast; ring, Real.exp_neg, Real.exp_log h, inv_mul_cancel₀ h.ne']

private theorem quarter_step {i : ℕ} (hi : 1 ≤ i) :
    quarter i ^ 5 ≤ 8 * (quarter i - quarter (i+1)) := by
  let a := quarter i
  let b := quarter (i+1)
  have ha : 0 < a := quarter_pos _
  have hb : 0 < b := quarter_pos _
  have h : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hab : b ≤ a := by
    apply Real.exp_le_exp.mpr
    have hle := Real.log_le_log (by linarith : (0:ℝ) < i)
      (show (i:ℝ) ≤ ((i+1:ℕ):ℝ) by push_cast; linarith)
    linarith
  have he : a^4 * (i:ℝ) = 1 := quarter_four hi
  have hf : b^4 * ((i:ℝ)+1) = 1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quarter_four (i := i+1) (by omega)
  have hg : a^4 ≤ 2*b^4 := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < i)
    linarith only [he,hf,mul_le_mul_of_nonneg_right h (pow_nonneg hb.le 4)]
  have hs : a^4 - b^4 ≤ 4*a^3*(a-b) := by
    have h0 : 0 ≤ (a-b)^2 * (3*a^2 + 2*a*b + b^2) := by positivity
    linarith only [h0]
  have hd : a^4*b^4 = a^4-b^4 := by
    linarith only [congrArg (fun x => x*b^4) he, congrArg (fun x => x*a^4) hf]
  change a^5 ≤ 8*(a-b)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a^3)
  linarith only [hs,hd,mul_le_mul_of_nonneg_left hg (pow_nonneg ha.le 4)]

theorem lift_tail_term (n : ℕ) (y : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    |liftMode n 1 y i| ≤ 32 * coeffBudget n 1 * (quarter i - quarter (i+1)) := by
  have hlog : 0 ≤ Real.log i := Real.log_nonneg (by exact_mod_cast hi)
  have hc := budget_nonneg n
  have hp := quarter_pos i
  have hw := weight_budget n le_rfl (width_bounds n).1 (Real.log i)
  rw [abs_of_nonneg hlog] at hw
  have hΛ : 0 ≤ Λ i := ArithmeticFunction.vonMangoldt_nonneg
  have hL : Λ i * quarter i ≤ 4 := by
    have ht := Real.add_one_le_exp (Real.log i / 4)
    have ha : Λ i ≤ Real.log i := ArithmeticFunction.vonMangoldt_le_log
    rw [quarter, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have he : Real.exp (-(Real.log i)/2) * Real.exp (-Real.log i) = quarter i ^ 6 := by
    rw [quarter, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [liftMode, abs_mul, abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  calc
    _ = coeffBudget n 1 * ((Λ i * quarter i) * quarter i ^ 5) := by
      rw [show Λ i * Real.exp (-(Real.log i)/2) *
          (coeffBudget n 1 * Real.exp (-Real.log i)) =
        coeffBudget n 1 * Λ i * (Real.exp (-(Real.log i)/2) * Real.exp (-Real.log i))
        by ring, he]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le 5)
      have hu := mul_le_mul_of_nonneg_left (quarter_step hi) hc
      linarith only [hu, mul_le_mul_of_nonneg_left h hc]

theorem partialRow_tail (n : ℕ) (y : ℝ) {P Q : ℕ} (hp : 1 ≤ P) (hq : P ≤ Q) :
    |partialRow n Q y - partialRow n P y| ≤ 32 * coeffBudget n 1 * quarter P := by
  have h : |partialRow n Q y - partialRow n P y| ≤
      32 * coeffBudget n 1 * (quarter P - quarter Q) := by
    induction Q, hq using Nat.le_induction with
    | base => simp
    | succ Q hq ih =>
      have he : partialRow n (Q+1) y - partialRow n P y =
          partialRow n Q y - partialRow n P y - liftMode n 1 y Q := by
        unfold partialRow
        rw [Finset.sum_range_succ]
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      linarith only [ih, lift_tail_term n y (hp.trans hq)]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (quarter_pos _).le)
    (mul_nonneg (by norm_num) (budget_nonneg _)))

theorem row_error (n : ℕ) (y : ℝ) {P : ℕ} (hp : 1 ≤ P) :
    |row n 1 y - partialRow n P y| ≤ 32 * coeffBudget n 1 * quarter P := by
  have ht : Tendsto (fun Q => partialRow n Q y) atTop (𝓝 (row n 1 y)) := by
    have hs := (lift_sum n (by norm_num : (1:ℝ)/2 < 1) (width_bounds n).1 y).tendsto_sum_nat
    simpa only [partialRow, sub_sub_cancel] using
      hs.const_sub (dd (fun b => background b y) n 1)
  exact le_of_tendsto (ht.sub_const _).abs
    ((eventually_ge_atTop P).mono fun _ hq => partialRow_tail n y hp hq)

/-- The cutoff uses the actual number of nodes, including both endpoints. -/
def primeCut (H : ℝ) (n : ℕ) : ℕ :=
  ⌈(128 * coeffBudget n 1 * ((n:ℝ)+1) *
    ((nodes (meshIndex n) H).card : ℝ)) ^ 4⌉₊ + 1

theorem primeCut_bound (H : ℝ) (n : ℕ) :
    ((nodes (meshIndex n) H).card : ℝ) * ((n:ℝ)+1) *
      (32 * coeffBudget n 1 * quarter (primeCut H n) / 2) ≤ 1/8 := by
  let L := 128 * coeffBudget n 1 * ((n:ℝ)+1) * ((nodes (meshIndex n) H).card : ℝ)
  have hp : 1 ≤ primeCut H n := Nat.succ_pos _
  have hc : L^4 ≤ (primeCut H n : ℝ) := by
    change L^4 ≤ ((⌈L^4⌉₊ + 1 : ℕ):ℝ)
    push_cast
    linarith [Nat.le_ceil (L^4)]
  have hu : (quarter (primeCut H n) * L)^4 ≤ 1 := by
    rw [mul_pow, ← quarter_four hp]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hl : quarter (primeCut H n) * L ≤ 1 := by
    by_contra! ht
    exact (not_lt_of_ge hu) (one_lt_pow₀ ht (by decide))
  dsimp [L] at hl
  linarith only [hl]

private theorem power_error {x y δ : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x - y| ≤ δ) (m : ℕ) : |x^m - y^m| ≤ (m:ℝ)*δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1) - y^(m+1) = (x^m-y^m)*x + y^m*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, Nat.cast_succ]
    linarith only [ih,hd,mul_le_of_le_one_right (abs_nonneg (x^m-y^m)) hx,
      mul_le_of_le_one_left (abs_nonneg (x-y)) (show |y|^m ≤ 1 from pow_le_one₀ (abs_nonneg y) hy)]

/-- Negative contributions at odd powers are included. -/
private theorem moment_transfer {s : Finset ℕ} (hs : 1 ≤ s.card) (n : ℕ)
    (x y : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : (s.card:ℝ) * ((n:ℝ)+1) * δ ≤ 1/8)
    (hx : ∀ j ∈ s, -δ ≤ x j) (hd : ∀ j ∈ s, |y j - x j| ≤ δ)
    (hb : ∑ j ∈ s, (x j)^(n+1) ≤ 1/4) :
    ∑ j ∈ s, (y j)^(n+1) ≤ 1/2 := by
  have hs' : (1:ℝ) ≤ s.card := by exact_mod_cast hs
  have hq : ((n:ℝ)+1)*δ ≤ 1/8 := by
    linarith only [hc,mul_le_mul_of_nonneg_right hs'
      (show 0 ≤ ((n:ℝ)+1)*δ by positivity)]
  have hc' : (s.card:ℝ)*δ ≤ 1/8 := by
    linarith only [hc,show 0 ≤ (s.card:ℝ)*(n:ℝ)*δ by positivity]
  have ht : δ ≤ 1/8 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ]
  have hl (j : ℕ) (hj : j ∈ s) : 0 ≤ (x j)^(n+1) + δ := by
    by_cases ha : 0 ≤ x j
    · positivity
    have hh : |x j| ≤ δ := by rw [abs_of_neg (lt_of_not_ge ha)]; linarith [hx j hj]
    have he : |(x j)^(n+1)| ≤ δ := by
      rw [abs_pow, pow_succ]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (show |x j|^n ≤ 1 from pow_le_one₀ (abs_nonneg _) (by linarith))).trans hh
    linarith [(abs_le.mp he).1]
  have hxy (j : ℕ) (hj : j ∈ s) : |y j| ≤ 1 ∧ |x j| ≤ 1 := by
    have hu := Finset.single_le_sum (f := fun i => (x i)^(n+1)+δ) hl hj
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hu
    have hx' : x j ≤ 1-δ := by
      by_contra! h
      have hm := pow_le_pow_left₀ (by linarith : 0 ≤ 1-δ) h.le (n+1)
      have hg := (abs_le.mp (power_error (x := 1) (y := 1-δ) (δ := δ)
        (by norm_num) (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith) (n+1))).2
      rw [Nat.cast_succ, one_pow] at hg
      linarith only [hu,hb,hc',hδ,hq,hm,hg]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hd j hj)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hx j hj]
  have he : ∑ j ∈ s, (y j)^(n+1) ≤
      ∑ j ∈ s, ((x j)^(n+1) + ((n:ℝ)+1)*δ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨ha,hb'⟩ := hxy j hj
    have h := (abs_le.mp (power_error ha hb' (hd j hj) (n+1))).2
    rw [Nat.cast_succ] at h
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at he
  linarith only [he,hb,hc]

/-- A single finite test implies the requested bound at every larger cutoff. -/
theorem all_larger (rh : RiemannHypothesis) {H : ℝ} {n : ℕ}
    (h : partialMoment H n (primeCut H n) ≤ 1/4) {Q : ℕ} (hQ : primeCut H n ≤ Q) :
    partialMoment H n Q ≤ 1/2 := by
  have hp : 1 ≤ primeCut H n := Nat.succ_pos _
  have hc := budget_nonneg n
  have ht := quarter_pos (primeCut H n)
  refine moment_transfer (s := nodes (meshIndex n) H) (by simp [nodes]) n
    (fun j => partialRow n (primeCut H n) (node (meshIndex n) j) / 2)
    (fun j => partialRow n Q (node (meshIndex n) j) / 2)
    (δ := 32 * coeffBudget n 1 * quarter (primeCut H n) / 2)
    (by positivity) (primeCut_bound H n) ?_ ?_ h
  · intro j _
    have hu := (abs_le.mp (row_error n (node (meshIndex n) j) hp)).2
    linarith only [hu,row_nonneg rh n (node (meshIndex n) j)]
  · intro j _
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (partialRow_tail n _ hp hQ) (by norm_num)

def FiniteTest (H : ℝ) : Prop := ∃ n, partialMoment H n (primeCut H n) ≤ 1/4

theorem to_smallGrid (rh : RiemannHypothesis) {H : ℝ} (h : FiniteTest H) : SmallGrid H := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,((eventually_ge_atTop (primeCut H n)).mono fun _ hQ =>
    all_larger rh hn hQ).frequently⟩

theorem finiteTest_of_simple (rh : RiemannHypothesis)
    (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) {H : ℝ} (hh : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop, partialMoment H n (primeCut H n) ≤ 1/4 := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
  have hlin : Tendsto (fun n : ℕ => (n:ℝ)*(7/8:ℝ)^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num)
  have hb : Tendsto (fun n : ℕ => H*((n:ℝ)*(7/8:ℝ)^n) +
      (H+2)*(7/8:ℝ)^n) atTop (𝓝 0) := by
    simpa using (hlin.const_mul H).add (hq.const_mul (H+2))
  filter_upwards [compact_upper_of_simple rh hs H,
    hb.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with n hn h
  have hp : 1 ≤ primeCut H n := Nat.succ_pos _
  have hc : 1 ≤ ((nodes (meshIndex n) H).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (nodes (meshIndex n) H).card by simp [nodes])
  have ht := quarter_pos (primeCut H n)
  have hu := budget_nonneg n
  have he : 32 * coeffBudget n 1 * quarter (primeCut H n) ≤ 1/4 := by
    have hj := one_le_mul_of_one_le_of_one_le hc
      (show (1:ℝ) ≤ (n:ℝ)+1 by simp)
    linarith only [primeCut_bound H n, mul_le_mul_of_nonneg_right hj
      (show 0 ≤ 32 * coeffBudget n 1 * quarter (primeCut H n) / 2 by positivity)]
  refine le_trans ?_ h.le
  calc
    partialMoment H n (primeCut H n) ≤ ∑ _j ∈ nodes (meshIndex n) H, (7/8:ℝ)^n := by
      refine Finset.sum_le_sum fun j hj => ?_
      let y := node (meshIndex n) j
      have hr : |partialRow n (primeCut H n) y / 2| ≤ 7/8 := by
        have ht' : row n 1 y < 3/2 := hn _ (node_bounds hh hj)
        obtain ⟨ha,hb'⟩ := abs_le.mp (row_error n y hp)
        rw [abs_le]
        constructor <;> linarith only [ha,hb',ht',he,row_nonneg rh n y]
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hr (n+1)).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, nodes, Finset.card_range, mesh_scale]
      push_cast
      have ht' := Nat.ceil_lt_add_one (show 0 ≤ H*((n:ℝ)+1) by positivity)
      linarith only [mul_le_mul_of_nonneg_right ht'.le
        (show 0 ≤ (7/8:ℝ)^n by positivity)]

theorem finiteTest_iff (rh : RiemannHypothesis) :
    (∃ᶠ H : ℝ in atTop, FiniteTest H) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · exact fun h => (smallGrid_iff rh).mp (h.mono fun _ ht => to_smallGrid rh ht)
  · intro hs
    exact ((eventually_ge_atTop (0:ℝ)).mono fun _ hh =>
      (finiteTest_of_simple rh hs hh).exists).frequently

/-- info: 'RiemannResearch.Analysis.ParetoMixed.all_larger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_larger

/-- info: 'RiemannResearch.Analysis.ParetoMixed.finiteTest_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteTest_iff

end RiemannResearch.Analysis.ParetoMixed
