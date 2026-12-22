import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Divisors
import RiemannResearch.Analysis.AnalyticZeroPersistence

/-!
# A positive Selberg sum on a geometric sequence

The zero-order and mean-square definitions and proofs adapt the user's
SharpUpper_Direct.lean (December 2026). Here the mean uses primes only, with
the prime-square correction. Analytic inputs are explicit hypotheses.
See Akbary–Ng–Shahabi, arXiv:1306.1657, Corollary 1.15(i), for the mean
square before removing the higher powers. The accompanying note proves
the Mellin expansion on paper. The one-sided estimate remains open.
-/

noncomputable section
open Filter
open scoped Topology BigOperators ENat

namespace RiemannResearch.Analysis.SelbergSharp

/-- Use precisely the exclusions in Mathlib's RiemannHypothesis. -/
def IsZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

abbrev ZeroPoint := {s : ℂ // IsZero s}

def Simple : Prop := ∀ s : ℂ, IsZero s → deriv riemannZeta s ≠ 0

def mult (z : ZeroPoint) : ℕ := analyticOrderNatAt riemannZeta z.val

theorem location (rh : RiemannHypothesis) (z : ZeroPoint) : z.val.re = 1 / 2 :=
  rh _ z.property.1 z.property.2.1 z.property.2.2

theorem analytic (z : ZeroPoint) : AnalyticAt ℂ riemannZeta z.val :=
  analyticOn_riemannZeta _ z.property.2.2

/-- If the order were infinite, a whole disk would consist of zeros.
A small positive horizontal displacement contradicts RH. -/
theorem finite_order (rh : RiemannHypothesis) (z : ZeroPoint) :
    analyticOrderAt riemannZeta z.val ≠ ⊤ := by
  intro h
  have he := analyticOrderAt_eq_top.mp h
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp he
  let t := min (r / 2) (1 / 4)
  have ht : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht' : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hq : t ≤ 1 / 4 := min_le_right _ _
  let w := z.val + (t : ℂ)
  have hw : w.re = 1 / 2 + t := by simp [w, location rh z]
  have hd : dist w z.val < r := by
    simpa only [w,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht] using ht'
  have hn : ¬ ∃ n : ℕ, w = -2 * (n + 1) := by
    rintro ⟨n,hn⟩
    have hh := congrArg Complex.re hn
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : w ≠ 1 := by
    intro e
    rw [e,Complex.one_re] at hw
    linarith
  linarith [rh w (hball hd) hn h1]

theorem mult_pos (rh : RiemannHypothesis) (z : ZeroPoint) : 0 < mult z := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := Nat.cast_analyticOrderNatAt (finite_order rh z)
  unfold mult at hz
  rw [hz,Nat.cast_zero] at h
  exact ((analytic z).analyticOrderAt_ne_zero.mpr z.property.1) h.symm

theorem mult_one_iff (rh : RiemannHypothesis) (z : ZeroPoint) :
    mult z = 1 ↔ deriv riemannZeta z.val ≠ 0 := by
  have h : ((mult z : ℕ) : ℕ∞) = analyticOrderAt riemannZeta z.val :=
    Nat.cast_analyticOrderNatAt (finite_order rh z)
  constructor
  · intro hm
    have h₁ : analyticOrderAt riemannZeta z.val = ((1 : ℕ) : ℕ∞) := by rw [← h,hm]
    have hd := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analytic z)).mp h₁).2
    simpa only [iteratedDeriv_one] using hd
  · intro hd
    have he := (analytic z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero z.property.1 hd
    rw [he] at h
    exact_mod_cast h

/-- First powers only. -/
def chebyshev (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime then Real.log n else 0

def meanSquare (X : ℝ) : ℝ :=
  (∫ x in (1 : ℝ)..X, ((chebyshev x - x + Real.sqrt x) / x)^2) / Real.log X

def baseline : ℝ := 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)

def mass (z : ZeroPoint) : ℝ :=
  (mult z : ℝ) / (1 / 4 + z.val.im ^ 2)

def energy (z : ZeroPoint) : ℝ :=
  (mult z : ℝ) ^ 2 / (1 / 4 + z.val.im ^ 2)

/-- Analytic input from the logarithmic derivative of the completed zeta product on RH. -/
def ProductIdentity : Prop := HasSum mass baseline

/-- Analytic input from Cramér's theorem on RH. The order is squared. -/
def CramerIdentity (L : ℝ) : Prop :=
  HasSum energy L ∧ Tendsto meanSquare atTop (𝓝 L)

/-- Open step. Arbitrarily late success suffices. -/
def SharpUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ X : ℝ, A < X ∧ meanSquare X ≤ baseline + ε

theorem excess_exact (z : ZeroPoint) :
    energy z - mass z =
      (mult z : ℝ) * ((mult z : ℝ) - 1) / (1 / 4 + z.val.im ^ 2) := by
  unfold energy mass
  ring

theorem excess_nonneg (rh : RiemannHypothesis) (z : ZeroPoint) :
    0 ≤ energy z - mass z := by
  have hm : (1 : ℝ) ≤ mult z := by exact_mod_cast (show 1 ≤ mult z from mult_pos rh z)
  rw [excess_exact]
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) (by positivity)

theorem one_zero_bound (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (z : ZeroPoint) :
    (mult z : ℝ) * ((mult z : ℝ) - 1) / (1 / 4 + z.val.im ^ 2) ≤ L - baseline := by
  classical
  rw [← excess_exact]
  have he : HasSum (fun w => energy w - mass w) (L - baseline) := hc.1.sub hb
  apply ge_of_tendsto (show Tendsto (fun s : Finset ZeroPoint => ∑ w ∈ s, (energy w - mass w))
    atTop (𝓝 (L - baseline)) from he)
  filter_upwards [eventually_ge_atTop ({z} : Finset ZeroPoint)] with s hs
  exact Finset.single_le_sum (fun w _ => excess_nonneg rh w) (hs (Finset.mem_singleton_self z))

theorem repeated_zero_cost (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (z : ZeroPoint) (hd : deriv riemannZeta z.val = 0) :
    2 / (1 / 4 + z.val.im ^ 2) ≤ L - baseline := by
  have hn : mult z ≠ 1 := fun h => (mult_one_iff rh z).mp h hd
  have hp := mult_pos rh z
  have hm : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  exact (div_le_div_of_nonneg_right (by nlinarith : (2 : ℝ) ≤
    (mult z : ℝ) * ((mult z : ℝ) - 1)) (by positivity)).trans (one_zero_bound rh hb hc z)

theorem sharp_iff_limit {L : ℝ} (hc : CramerIdentity L) : SharpUpper ↔ L ≤ baseline := by
  constructor
  · intro h
    by_contra! he
    have hd : 0 < (L - baseline) / 2 := by linarith
    obtain ⟨A,hA⟩ := eventually_atTop.1
      (hc.2.eventually (lt_mem_nhds (show baseline + (L-baseline)/2 < L by linarith)))
    obtain ⟨X,hX,hb⟩ := h _ hd A
    exact (not_lt_of_ge hb) (hA X hX.le)
  · intro h ε hε A
    have he := hc.2.eventually (gt_mem_nhds (show L < baseline + ε by linarith))
    obtain ⟨X,hX,hh⟩ := ((eventually_gt_atTop A).and he).exists
    exact ⟨X,hX,le_of_lt hh⟩

/-- Neither product input by itself rules out a single repeated zero. -/
theorem simple_iff_sharp (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) : Simple ↔ SharpUpper := by
  rw [sharp_iff_limit hc]
  constructor
  · intro hs
    have he : energy = mass := by
      funext z
      have hm := (mult_one_iff rh z).mpr (hs _ z.property)
      simp [energy,mass,hm]
    have hl := hc.1
    rw [he] at hl
    exact (hl.unique hb).le
  · intro hu s hs hd
    have h := repeated_zero_cost rh hb hc ⟨s,hs⟩ hd
    exact (not_lt_of_ge (sub_nonpos.mpr hu)) (lt_of_lt_of_le (by positivity) h)

theorem simple_of_sharp (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (hsharp : SharpUpper) : Simple :=
  (simple_iff_sharp rh hb hc).mpr hsharp

/-- Selberg's second generalized von Mangoldt function, the coefficients
of the quotient of the second derivative of zeta by zeta. -/
def lambdaTwo (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * Real.log n +
    ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d *
      ArithmeticFunction.vonMangoldt (n / d)

def F (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, lambdaTwo n * (1 / (n : ℝ) - 1 / (x : ℝ))

def ell (j : ℕ) : ℝ := j * Real.log 4

def statistic (j : ℕ) : ℝ :=
  (2 : ℝ)^j / ell j *
    (F (4^(2*j)) - F (4^j) - 3 * ell j ^ 2 +
      2 * (1 + Real.eulerMascheroniConstant) * ell j)

/-- Constant term left free. The two-scale difference eliminates it. -/
def remainder (b : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ)^j / ell j *
    (ell j ^ 2 - 2 * (1 + Real.eulerMascheroniConstant) * ell j + b - F (4^j))

theorem two_scale (b : ℝ) (j : ℕ) :
    statistic j = remainder b j - (2 / (2 : ℝ)^j) * remainder b (2*j) := by
  have hl : ell (2*j) = 2 * ell j := by unfold ell; push_cast; ring
  unfold statistic remainder
  rw [hl, show (2 : ℝ)^(2*j) = ((2 : ℝ)^j)^2 by rw [mul_comm, pow_mul]]
  have hp : (2 : ℝ)^j ≠ 0 := by positivity
  by_cases he : ell j = 0
  · simp [he]
  field_simp
  ring

/-- A one-sided cap on a real sequence. -/
def Upper (a : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, a j ≤ B + ε

/-- Real part of the nth power on the unit circle. -/
def wave (z : Circle) (n : ℕ) : ℝ := ((z ^ n : Circle) : ℂ).re

theorem wave_le (z : Circle) (n : ℕ) : wave z n ≤ 1 := by
  have h : dist ((z ^ n : Circle) : ℂ) 0 = 1 := (z ^ n).property
  rw [dist_zero_right] at h
  exact (Complex.re_le_norm _).trans h.le

theorem wave_close (z : Circle) (n : ℕ) (ε : ℝ) (h : dist (z^n) 1 < ε) :
    1 - ε ≤ wave z n := by
  change dist ((z ^ n : Circle) : ℂ) ((1 : Circle) : ℂ) < ε at h
  rw [dist_comm, dist_eq_norm] at h
  have hr := (Complex.re_le_norm _).trans h.le
  simp at hr
  simp [wave]
  linarith

/-- Uniform late approximation by any sufficiently large finite set of modes. -/
def Approx {ι : Type*} (z : ι → Circle) (w : ι → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ S : Finset ι in atTop, ∀ᶠ n : ℕ in atTop,
    |a n - ∑ i ∈ S, w i * wave (z i) n| < ε


/-- For each length and tolerance, one late row of multiples suffices. -/
def DilationCap (a : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ r : ℕ, 0 < r → r ≤ H → a (k*r) ≤ B + ε

theorem Upper.dilation {a : ℕ → ℝ} {B : ℝ} (h : Upper a B) : DilationCap a B := by
  intro ε hε H N
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h ε hε)
  refine ⟨M+N+1, by omega, fun r hr _ => hM _ ?_⟩
  exact le_trans (by omega : M ≤ M+N+1) (Nat.le_mul_of_pos_right _ hr)

/-- A uniform return-time bound, including for every integral dilation
of the prescribed phases. The size of the bound need not be effective. -/
theorem uniform_return (ι : Type*) [Fintype ι] (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ z : ι → Circle, ∃ r : ℕ, 0 < r ∧ r ≤ H ∧
      ∀ i, dist (z i ^ r) 1 < ε := by
  classical
  let U : ℕ → Set (ι → Circle) := fun n =>
    ⋂ i, {z | dist (z i ^ (n+1)) 1 < ε}
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (((continuous_apply i).pow (n+1)).dist continuous_const) continuous_const
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro z _
    obtain ⟨r, hr, h⟩ := finite_circle_phases_return z ε hε 0
    cases r with
    | zero => omega
    | succ n => exact Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr h⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨t.sup (fun n => n+1), fun z => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ z))
  obtain ⟨hmem, hz⟩ := Set.mem_iUnion.mp hn
  exact ⟨n+1, Nat.succ_pos n, Finset.le_sup (f := fun n => n+1) hmem,
    fun i => Set.mem_iInter.mp hz i⟩

/-- The exact upper threshold is the total mass, even with rational
dependencies among the frequencies and without a zero-spacing bound. -/
theorem cap_transfer {ι : Type*} {z : ι → Circle} {w : ι → ℝ} {a : ℕ → ℝ}
    {M B : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : HasSum w M) (ha : Approx z w a) :
    (DilationCap a B → M ≤ B) ∧ (M ≤ B → Upper a B) := by
  classical
  have ht : Tendsto (fun S : Finset ι => ∑ i ∈ S, w i) atTop (𝓝 M) := hm
  constructor
  · intro h
    by_contra! hgap
    let δ := (M - B) / 5
    have hd : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨S, hS, hlow⟩ := ((ha δ hd).and
      (ht.eventually (lt_mem_nhds (show M - δ < M by linarith)))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 hS
    let C := ∑ i ∈ S, w i
    have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ => hw i)
    let η := δ / (C + 1)
    have hp : 0 < η := div_pos hd (by linarith)
    obtain ⟨H, hu⟩ := uniform_return S η hp
    obtain ⟨k, hk, hkcap⟩ := h δ hd H N
    obtain ⟨r, hr, hrH, hpow⟩ := hu (fun i : S => z i ^ k)
    let n := k*r
    have hn : N < n := lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hr)
    have hphase (i : S) : dist (z i ^ n) 1 < η := by
      simpa only [n, pow_mul] using hpow i
    have hall : C * (1 - η) ≤ ∑ i ∈ S, w i * wave (z i) n := by
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (wave_close (z i) n η (hphase ⟨i,hi⟩)) (hw i)
    have hη : η * (C + 1) = δ := div_mul_cancel₀ _ (by linarith)
    have hAp := hN n hn.le
    have hUp : a n ≤ B + δ := hkcap r hr hrH
    have hsmall := (abs_lt.mp hAp).1
    change M - δ < C at hlow
    have he : M - B = 5 * δ := by dsimp [δ]; ring
    linarith
  · intro h ε hε
    obtain ⟨S, hS, hhigh⟩ := ((ha (ε/2) (half_pos hε)).and
      (ht.eventually (gt_mem_nhds (show M < M + ε/2 by linarith)))).exists
    change (∑ i ∈ S, w i) < M + ε/2 at hhigh
    filter_upwards [hS] with n hn
    have hle : (∑ i ∈ S, w i * wave (z i) n) ≤ ∑ i ∈ S, w i :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (wave_le (z i) n)
    linarith [(abs_lt.mp hn).2]

theorem upper_iff_mass {ι : Type*} {z : ι → Circle} {w : ι → ℝ} {a : ℕ → ℝ}
    {M B : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : HasSum w M) (ha : Approx z w a) :
    Upper a B ↔ M ≤ B :=
  ⟨fun h => (cap_transfer hw hm ha).1 h.dilation, (cap_transfer hw hm ha).2⟩

def phase (z : ZeroPoint) : Circle := Circle.exp (z.val.im * Real.log 4)
def defect (z : ZeroPoint) : ℝ := energy z - mass z

/-- This analytic input is justified on paper in the companion note. -/
def SelbergExpansion : Prop := Approx phase defect statistic

theorem sharp_transfer (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (he : SelbergExpansion) (B : ℝ) :
    Upper statistic B ↔ L ≤ baseline + B := by
  have hs : HasSum defect (L - baseline) := hc.1.sub hb
  rw [upper_iff_mass (z := phase) (w := defect) (excess_nonneg rh) hs he]
  constructor <;> intro h <;> linarith

/-- No estimate of the prime sum is assumed in this equivalence. -/
theorem simple_iff_selberg (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (he : SelbergExpansion) :
    Simple ↔ Upper statistic 0 := by
  rw [simple_iff_sharp rh hb hc, sharp_iff_limit hc, sharp_transfer rh hb hc he, add_zero]

/-- Ordered factorizations into two different primes. -/
def pairCoeff (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisors, if p.Prime ∧ (n / p).Prime ∧ p ≠ n / p then
    Real.log p * Real.log (n / p) else 0

def pairF (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, pairCoeff n * (1 / (n : ℝ) - 1 / (x : ℝ))

/-- Constant term removed from the negative logarithmic derivative of zeta
when passing to primes alone. -/
def higherPowers : ℝ :=
  ∑' p : ℕ, if p.Prime then Real.log p / ((p : ℝ) * (p - 1 : ℝ)) else 0

def pairStatistic (j : ℕ) : ℝ :=
  (2 : ℝ)^j / ell j *
    (pairF (4^(2*j)) - pairF (4^j) - 3 / 2 * ell j ^ 2 +
      (1 + 2 * (Real.eulerMascheroniConstant + higherPowers)) * ell j)

/-- The diagonal is absent in the finite sum. This expansion is analytic input. -/
def PairExpansion : Prop := Approx phase energy pairStatistic

theorem pair_threshold {L : ℝ} (hc : CramerIdentity L) (he : PairExpansion) (B : ℝ) :
    Upper pairStatistic B ↔ L ≤ B :=
  upper_iff_mass (z := phase) (w := energy) (fun z => by unfold energy; positivity) hc.1 he

theorem sharp_iff_pairs {L : ℝ} (hc : CramerIdentity L) (he : PairExpansion) :
    SharpUpper ↔ Upper pairStatistic baseline := by
  rw [sharp_iff_limit hc, pair_threshold hc he]

theorem simple_iff_pairs (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (he : PairExpansion) :
    Simple ↔ Upper pairStatistic baseline :=
  (simple_iff_sharp rh hb hc).trans (sharp_iff_pairs hc he)

/-- The arithmetic condition can be restricted to arbitrarily long
finite rows of multiples, with a new large stride for each row. -/
theorem simple_iff_dilations (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (he : SelbergExpansion) :
    Simple ↔ DilationCap statistic 0 := by
  rw [simple_iff_selberg rh hb hc he]
  refine ⟨fun h => h.dilation, fun h => ?_⟩
  have hs : HasSum defect (L - baseline) := hc.1.sub hb
  have ht := cap_transfer (B := 0) (z := phase) (w := defect) (excess_nonneg rh) hs he
  exact ht.2 (ht.1 h)

theorem sharp_iff_pair_dilations {L : ℝ} (hc : CramerIdentity L) (he : PairExpansion) :
    SharpUpper ↔ DilationCap pairStatistic baseline := by
  rw [sharp_iff_pairs hc he]
  refine ⟨fun h => h.dilation, fun h => ?_⟩
  have ht := cap_transfer (B := baseline) (z := phase) (w := energy)
    (fun z => by unfold energy; positivity) hc.1 he
  exact ht.2 (ht.1 h)


/-- Index counts include j = 0, harmless for an asymptotic condition. -/
def bad (a : ℕ → ℝ) (B : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun j => B < a j)

/-- An integer form of zero lower density at each positive tolerance. -/
def Rare (a : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ X : ℕ, A * ((bad a (B+ε) X).card + 1) < X

/-- A union bound over dilations. An index j can forbid at most H
strides k via j = k*r with 1 ≤ r ≤ H. -/
theorem Rare.dilation {a : ℕ → ℝ} {B : ℝ} (h : Rare a B) : DilationCap a B := by
  intro ε hε H N
  obtain ⟨X, hX⟩ := h ε hε (H * (N+1) + H*H)
  let S := bad a (B+ε) X
  let K := N+1 + H*S.card
  have hX' : K * H ≤ X := by
    change (H * (N+1) + H*H) * (S.card + 1) < X at hX
    unfold K
    nlinarith [Nat.zero_le (H * (N+1) * S.card), Nat.zero_le (H*H)]
  let lost := ((Finset.range H) ×ˢ S).image (fun p => p.2 / (p.1+1))
  have hcard : lost.card ≤ H*S.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  have hn : ¬ Finset.Ioc N K ⊆ lost := by
    intro hsub
    have hc := (Finset.card_le_card hsub).trans hcard
    rw [Nat.card_Ioc] at hc
    unfold K at hc
    omega
  obtain ⟨k, hk, hkl⟩ := Finset.not_subset.mp hn
  obtain ⟨hNk, hkK⟩ := Finset.mem_Ioc.mp hk
  refine ⟨k, hNk, ?_⟩
  rintro (_ | r) hr hrH
  · omega
  by_contra! hbad
  have hmem : k * (r+1) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul hkK hrH).trans hX')), hbad⟩
  exact hkl (Finset.mem_image.mpr ⟨(r, k*(r+1)),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩,
    Nat.mul_div_cancel k (Nat.succ_pos r)⟩)


theorem simple_of_rare (rh : RiemannHypothesis) (hb : ProductIdentity)
    {L : ℝ} (hc : CramerIdentity L) (he : SelbergExpansion)
    (h : Rare statistic 0) : Simple :=
  (simple_iff_dilations rh hb hc he).mpr h.dilation

theorem sharp_of_rare_pairs {L : ℝ} (hc : CramerIdentity L) (he : PairExpansion)
    (h : Rare pairStatistic baseline) : SharpUpper :=
  (sharp_iff_pair_dilations hc he).mpr h.dilation

end RiemannResearch.Analysis.SelbergSharp
end
